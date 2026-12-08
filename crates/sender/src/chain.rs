//! One JSON-RPC node: views, simulations, gas estimates, logs and signed
//! transactions.
//!
//! The node's URL is given by its caller; there is no default. The URL can
//! hold an access key, so it is never shown in full: an error shows its origin
//! (the scheme, the host name and the port, which tell which node it is), and
//! no other part of it that can hold a key. A key in the host name is shown.

use alloy::consensus::{SignableTransaction, TxEip1559, TxEnvelope};
use alloy::eips::BlockId;
use alloy::eips::eip2718::Encodable2718;
use alloy::eips::eip2930::AccessList;
use alloy::network::{TransactionBuilder, TxSignerSync};
use alloy::primitives::{Address, B256, Bytes, TxKind, U256, hex};
use alloy::providers::{Provider, ProviderBuilder, RootProvider};
use alloy::rpc::types::{Filter, Log, TransactionReceipt, TransactionRequest};
use alloy::signers::local::PrivateKeySigner;
use alloy::sol_types::SolCall;
use alloy::transports::http::reqwest::{self, Url};
use alloy::transports::{RpcError, TransportErrorKind};
use anyhow::{Context, Result, anyhow};
use serde_json::Value;
use std::time::Duration;

use crate::abi::{ARB_GAS_INFO, IArbGasInfo};

/// A call that the node ran and saw fail.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CallFailure {
    /// The revert data, empty when the failure has none.
    pub revert: Bytes,
    /// The node's message, with the URL shown only as its origin.
    pub message: String,
}

/// What a simulated call did: its return data, or its failure.
pub type Called = std::result::Result<Bytes, CallFailure>;

/// The node's answer to the gas estimate of one size of a transaction, in a
/// search for a size that the node estimates within the gas cap
/// ([`Chain::estimate_size_at`], and [`Chain::estimate_smallest_at`] for a
/// call that has no smaller size).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Estimated {
    /// The node's estimate.
    Gas(u64),
    /// The node ran the call and saw it fail, or the call uses more gas than
    /// the node or the chain gives one call ([`Chain::estimate_smallest_at`]).
    Failed(CallFailure),
    /// The node answered with an error that is not a failed call and is not
    /// "no such method" (-32601): the node's message, with the URL shown
    /// only as its origin. A node can give such an error for a transaction
    /// that is too large, and give an estimate for a smaller one.
    Refused(String),
}

/// The node's answer to the gas estimate of one transaction, with each kind
/// of answer kept apart ([`Chain::estimate_answer_at`]). No answer of the
/// node is an error of the call that asks for it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EstimateAnswer {
    /// The node's estimate.
    Gas(u64),
    /// The node reports that the call runs out of gas: the node's message.
    OutOfGas(String),
    /// The node ran the call and saw it revert or fail in another way: the
    /// revert data (empty when it has none) and the node's message.
    Failed { revert: Bytes, message: String },
    /// Another error answer of the node, "no such method" (-32601)
    /// included: the node's message.
    Error(String),
    /// No JSON-RPC answer (the connection, the time limit, an HTTP status):
    /// the error, with the URL shown only as its origin.
    NoAnswer(String),
}

/// Whether the node reports that a call runs out of gas: an error answer
/// that is not a revert (code 3, or a message with "revert") and whose
/// message has "out of gas" or "gas required exceeds".
fn out_of_gas(e: &RpcError<TransportErrorKind>) -> bool {
    e.as_error_resp().is_some_and(|payload| {
        let message = payload.message.to_ascii_lowercase();
        payload.code != 3
            && !message.contains("revert")
            && (message.contains("out of gas") || message.contains("gas required exceeds"))
    })
}

/// A block, as [`Chain::head`] reads the latest block: its number, its time
/// and its gas limit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Head {
    pub number: u64,
    pub timestamp: u64,
    pub gas_limit: u64,
}

/// A node, read through `provider`, and the chain id that it gives.
#[derive(Clone)]
pub struct Chain {
    pub provider: RootProvider,
    pub chain_id: u64,
    url: Url,
    limits: Option<Limits>,
}

/// The limits of the requests to a node ([`connect_within`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    /// The time limit of each HTTP request, from its start to the end of the
    /// answer.
    pub request: Duration,
    /// The most blocks that a request for logs asks for after one that
    /// reached the time limit.
    pub log_window: u64,
    /// The number of requests for logs in a row that reach the time limit
    /// and end the search for logs.
    pub log_timeouts: u32,
}

impl std::fmt::Debug for Chain {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Chain").field("rpc", &shown(&self.url)).field("chain_id", &self.chain_id).finish()
    }
}

/// Runs `work` on a runtime of its own, one for each command.
pub fn block_on<T>(work: impl std::future::Future<Output = Result<T>>) -> Result<T> {
    tokio::runtime::Builder::new_current_thread().enable_all().build().context("starting the runtime")?.block_on(work)
}

/// `url` as it may be shown: its scheme, host and port, then `/...`. A key in
/// the host name is shown.
pub fn shown(url: &Url) -> String {
    format!("{}/...", url.origin().ascii_serialization())
}

/// Connects to the node at `rpc` and reads its chain id. A request to the
/// node has no time limit.
pub async fn connect(rpc: &str) -> Result<Chain> {
    connect_within(rpc, None).await
}

/// Connects to the node at `rpc` and reads its chain id, as [`connect`]
/// does, with `limits` as the limits of the requests to the node (no limit
/// when `None`). A request that reaches the time limit is a request with no
/// answer of the node; [`Chain::logs`] then asks for a smaller range.
pub async fn connect_within(rpc: &str, limits: Option<Limits>) -> Result<Chain> {
    let url: Url = rpc.parse().map_err(|_| anyhow!("the value of --rpc is not a URL"))?;
    let mut client = reqwest::Client::builder();
    if let Some(limits) = limits {
        client = client.timeout(limits.request);
    }
    let client = client.build().context("making the HTTP client")?;
    let provider = ProviderBuilder::new().disable_recommended_fillers().connect_reqwest(client, url.clone());
    let mut chain = Chain { provider, chain_id: 0, url, limits };
    let id = chain
        .provider
        .get_chain_id()
        .await
        .map_err(|e| chain.redacted(&e))
        .context("asking the node for its chain id")?;
    chain.chain_id = id;
    Ok(chain)
}

/// The names of node answers for a call that ran and failed: a revert, or a
/// failure with no data such as running out of gas.
const FAILED: [&str; 9] = [
    "revert",
    "out of gas",
    "gas required exceeds",
    "invalid opcode",
    "invalid jump",
    "stack underflow",
    "stack overflow",
    "write protection",
    "return data out of bounds",
];

/// The revert data of a call that the node ran and saw fail: the code 3, or
/// a message with a word of [`FAILED`]. `None` for any other error: the node
/// did not run the call. The data is that of [`answer_data`], whatever the
/// message, else the data that alloy finds in an answer whose message has the
/// word "revert", else empty.
fn revert_data(e: &RpcError<TransportErrorKind>) -> Option<Bytes> {
    let payload = e.as_error_resp()?;
    let message = payload.message.to_ascii_lowercase();
    let failed = payload.code == 3 || FAILED.iter().any(|w| message.contains(w));
    failed.then(|| answer_data(e).or_else(|| payload.as_revert_data()).unwrap_or_default())
}

/// The words of an error answer for a call that uses more gas than the node
/// or the chain gives one call, in addition to those of [`FAILED`]
/// ([`call_failure`]).
const TOO_MUCH_GAS: [&str; 7] = [
    "exceeds gas",
    "exceeds the gas",
    "exceeds block gas",
    "exceeds the block gas",
    "gas limit",
    "gas cap",
    "gas too low",
];

/// The revert data of an error answer, whatever its code and its message: a
/// hex string of one or more bytes with the prefix `0x`, in the member
/// `data` of the error, or in the member `data` of an object there.
fn answer_data(e: &RpcError<TransportErrorKind>) -> Option<Bytes> {
    let data: Value = serde_json::from_str(e.as_error_resp()?.data.as_ref()?.get()).ok()?;
    let text = data.as_str().or_else(|| data.get("data")?.as_str())?;
    let bytes = text.starts_with("0x").then(|| form::unhex(text))??;
    (!bytes.is_empty()).then(|| bytes.into())
}

/// The revert data (empty when it has none) of an error answer that shows
/// that the call failed: the code 3, revert data with any code, or a message
/// with a word of [`FAILED`]. `None` for "no such method" (-32601), for any
/// other error answer, and for no answer.
fn failed_call(e: &RpcError<TransportErrorKind>) -> Option<Bytes> {
    if !refused(e) {
        return None;
    }
    answer_data(e).or_else(|| revert_data(e))
}

/// Whether `e` is the answer of an anvil node to a call that its EVM stopped:
/// a message of "EVM error " and one word, the name of the cause
/// (`EVM error InvalidFEOpcode` for a call that runs the byte `0xfe`). The
/// cause `FatalExternalError` is an error of the source of the state, for
/// example of the node that a fork reads, and not a failure of the call.
fn stopped_by_anvil(e: &RpcError<TransportErrorKind>) -> bool {
    let cause = e.as_error_resp().and_then(|payload| payload.message.strip_prefix("EVM error "));
    refused(e)
        && cause
            .is_some_and(|c| !c.is_empty() && c.bytes().all(|b| b.is_ascii_alphanumeric()) && c != "FatalExternalError")
}

/// The revert data (empty when it has none) of an error answer that is a
/// call failure for the estimate of a call that has no smaller size
/// (`STEPS.md`, section 13.12, the route `settle`): the code 3, revert data,
/// or a message with a word of [`FAILED`] or of [`TOO_MUCH_GAS`]. `None` for
/// "no such method" (-32601), for any other error answer, and for no answer.
fn call_failure(e: &RpcError<TransportErrorKind>) -> Option<Bytes> {
    if !refused(e) {
        return None;
    }
    let message = e.as_error_resp()?.message.to_ascii_lowercase();
    let too_much_gas = TOO_MUCH_GAS.iter().any(|w| message.contains(w));
    failed_call(e).or_else(|| too_much_gas.then(Bytes::new))
}

/// Whether the node refused a request that it may take when it is smaller:
/// an error answer other than "no such method" (-32601).
fn refused(e: &RpcError<TransportErrorKind>) -> bool {
    e.as_error_resp().is_some_and(|payload| payload.code != -32601)
}

/// The words of an error answer to `eth_sendRawTransaction` of a node that
/// already holds this same transaction (`already known` in geth, `known
/// transaction` in its earlier versions, `already imported` in other nodes).
const HELD: [&str; 3] = ["already known", "known transaction", "already imported"];

/// The first words, in small letters, of each error answer to
/// `eth_sendRawTransaction` that shows that the transaction was not taken
/// from this send. Each is in the source of go-ethereum or of Nitro (the
/// software of an Arbitrum node and of its sequencer), at a point where the
/// transaction is discarded and can't be mined later from this send:
///
/// - Nitro, `PreCheckTx` and the block production of the sequencer: the funds
///   of the sender (with the address, which the pool of go-ethereum does not
///   give), the base fee, the gas of the block.
/// - Nitro, the sequencer before its queue: the list of permitted senders, the
///   expected surplus. A node that forwards nothing: `publishing transactions
///   not supported`. The filter of transactions: `rejected by chain policy`
///   (`core/state/statedb_arbitrum.go` of the go-ethereum of Nitro 3.12.4).
/// - go-ethereum, before the pool: the limit of the fee of one transaction,
///   and a method that the node does not have.
/// - Both, a property of the transaction that does not change: the intrinsic
///   gas, the gas for the data, the gas of one transaction, the size, the
///   type, the chain id; and the least price of the pool.
///
/// These messages are not in the list, because the source does not show it:
///
/// - `nonce too low`: the nonce is used, by another transaction or by this
///   same one, when a server between the client and the chain sent it two
///   times.
/// - `nonce too high`: a sequencer keeps such a transaction for a time, and
///   gives this answer to a second copy while it keeps the first.
/// - The other answers of the pool of go-ethereum, which depend on its state
///   (`insufficient funds for gas * price + value: balance ...`,
///   `replacement transaction underpriced`, `txpool is full`): the versions
///   1.15.0 to 1.15.3 give the answer and also keep the transaction, to add
///   it to the pool later.
/// - `sequencer temporarily not available`: a sequencer that stops gives it
///   also to a transaction that it was writing.
/// - The end of a wait, an error of the connection from a node to its
///   sequencer, and an internal error.
const REFUSED: [&str; 16] = [
    "insufficient funds for gas * price + value: address ",
    "max fee per gas less than block base fee",
    "gas limit reached",
    "transaction sender is not on the whitelist",
    "currently not accepting transactions due to expected surplus",
    "publishing transactions not supported by this endpoint",
    "transaction rejected by chain policy",
    "tx fee (",
    "the method eth_sendrawtransaction does not exist",
    "intrinsic gas too low",
    "insufficient gas for floor data gas cost",
    "transaction gas limit too high",
    "oversized data",
    "transaction type not supported",
    "invalid chain id for signer",
    "transaction gas price below minimum",
];

/// The code of an internal error (JSON-RPC 2.0, section 5.1). The node of
/// go-ethereum gives it also when a method stops after the transaction was
/// taken.
const INTERNAL_ERROR: i64 = -32603;

/// The words for a send whose answer, if one came, is not a transaction hash
/// and not a JSON-RPC error with an HTTP status of success.
const NO_HASH: &str = "no transaction hash or HTTP 2xx JSON-RPC error was returned";

/// What an error answer to `eth_sendRawTransaction` shows.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SendError {
    /// The node already holds this same transaction ([`HELD`]).
    Held,
    /// Not whether the transaction was taken: each answer that is not one of
    /// the other two, and each answer with the code [`INTERNAL_ERROR`].
    NotShown,
    /// The node did not take the transaction from this send ([`REFUSED`]).
    Refused,
}

/// What an error answer to `eth_sendRawTransaction` with the code `code` and
/// the message `message` shows.
fn send_error(code: i64, message: &str) -> SendError {
    let message = message.to_ascii_lowercase();
    // "unknown transaction type" does not name a transaction that is known.
    let known = message.replace("unknown transaction", "");
    if code == INTERNAL_ERROR {
        SendError::NotShown
    } else if HELD.iter().any(|w| known.contains(w)) {
        SendError::Held
    } else if REFUSED.iter().any(|w| message.starts_with(w)) {
        SendError::Refused
    } else {
        SendError::NotShown
    }
}

/// Whether a request reached its time limit ([`Limits::request`]).
fn timed_out(e: &RpcError<TransportErrorKind>) -> bool {
    e.as_transport_err()
        .and_then(TransportErrorKind::as_custom)
        .and_then(|e| e.downcast_ref::<reqwest::Error>())
        .is_some_and(reqwest::Error::is_timeout)
}

/// Whether `text` ends with a character that is written as a code: `%2F` in a
/// URL, `\u0026` in JSON.
fn ends_with_code(text: &str) -> bool {
    [("%", 2), ("\\u", 4)].iter().any(|(mark, digits)| {
        let start = text.len().checked_sub(*digits).filter(|start| text.is_char_boundary(*start));
        start.is_some_and(|at| text[..at].ends_with(mark) && text[at..].bytes().all(|b| b.is_ascii_hexdigit()))
    })
}

/// `text` with `new` in place of each `part`. A part that is short, or that can
/// be an ordinary word ([`can_be_key`]), is replaced only where it is not in a
/// longer word: no letter or digit at an end of `part` is next to another one.
/// The end of a character that is written as a code ([`ends_with_code`]) is not
/// a letter or a digit.
fn replace_part(text: &str, part: &str, new: &str) -> String {
    if part.len() >= 8 && can_be_key(part) {
        return text.replace(part, new);
    }
    let joined = |a: Option<char>, b: Option<char>| {
        a.is_some_and(|c| c.is_ascii_alphanumeric()) && b.is_some_and(|c| c.is_ascii_alphanumeric())
    };
    let (first, last) = (part.chars().next(), part.chars().next_back());
    let mut out = String::new();
    let mut done = 0;
    for (at, _) in text.match_indices(part) {
        let end = at + part.len();
        let before = text[..at].chars().next_back().filter(|_| !ends_with_code(&text[..at]));
        if !joined(before, first) && !joined(last, text[end..].chars().next()) {
            out.push_str(&text[done..at]);
            out.push_str(new);
            done = end;
        }
    }
    out + &text[done..]
}

/// Whether the part `s` of a URL can hold an access key: not a
/// number, not a version (`v2`), and not a name in small letters (`rpc`,
/// `arb-mainnet`).
fn can_be_key(s: &str) -> bool {
    let number = s.strip_prefix('v').unwrap_or(s).bytes().all(|b| b.is_ascii_digit());
    !number && !s.bytes().all(|b| b.is_ascii_lowercase() || b"-_.".contains(&b))
}

/// The part `part` of `url` as it is written there, as it is decoded, and as
/// the decoded part is written in the query of another URL.
fn forms(part: &str, url: &Url) -> [String; 3] {
    let mut other = url.clone();
    other.set_query(Some(&format!("={}", part.replace('+', "%2B").replace('&', "%26"))));
    let decoded = other.query_pairs().next().map(|(_, value)| value.into_owned()).unwrap_or_default();
    other.query_pairs_mut().clear().append_pair("", &decoded);
    let encoded = other.query().and_then(|q| q.strip_prefix('=')).unwrap_or_default().to_string();
    [part.to_string(), decoded, encoded]
}

/// `text` with no part of `url` that can hold an access key, except the host
/// name: the URL is shown as its origin ([`shown`]), so that the error tells
/// which node it is of. These parts are left out, each in its three [`forms`],
/// where [`replace_part`] finds them: the path and the query, the user name,
/// the password, each segment of the path that can hold a key ([`can_be_key`]),
/// and each value of the query that is not a number. A part in another form,
/// for example in base64 or cut in two, is not found.
fn without_keys(text: &str, url: &Url) -> String {
    let mut bare = url.clone();
    let _ = bare.set_username("");
    let _ = bare.set_password(None);
    let origin = shown(url);
    let mut text = text.replace(bare.as_str(), &origin);
    if bare != *url {
        text = text.replace(url.as_str(), &origin);
    }
    let (path, query) = (url.path(), url.query().unwrap_or_default());
    let number = |s: &str| s.bytes().all(|b| b.is_ascii_digit());
    let written = query.split('&').map(|pair| pair.split_once('=').map_or(pair, |(_, value)| value).to_string());
    let decoded = url.query_pairs().map(|(name, value)| if value.is_empty() { name } else { value }.into_owned());
    let segments = path.split('/').filter(|s| can_be_key(s)).map(str::to_string);
    let wholes = [(format!("{path}?{query}"), "/..."), (path.to_string(), "/..."), (query.to_string(), "...")];
    let mut parts: Vec<(String, &str)> = wholes
        .into_iter()
        .filter(|(whole, _)| whole != "/" && whole != "/?")
        .chain(written.chain(decoded).chain(segments).map(|part| (part, "...")))
        .flat_map(|(part, new)| forms(&part, url).map(|form| (form, new)))
        .filter(|(form, _)| !number(form))
        .collect();
    for part in [url.username(), url.password().unwrap_or_default()] {
        parts.extend(forms(part, url).map(|form| (form, "...")));
    }
    // A part that holds another one goes first.
    parts.sort_by_key(|(part, _)| std::cmp::Reverse(part.len()));
    for (part, new) in parts.iter().filter(|(part, _)| !part.is_empty()) {
        text = replace_part(&text, part, new);
    }
    text
}

/// A JSON-RPC quantity (`0x2a`) as a number.
fn quantity(value: &Value) -> Option<u64> {
    u64::from_str_radix(value.as_str()?.strip_prefix("0x")?, 16).ok()
}

impl Chain {
    /// An error of this node, with its causes, and no part of the URL after its
    /// origin that can hold an access key ([`without_keys`]).
    fn redacted(&self, e: &dyn std::error::Error) -> anyhow::Error {
        let mut text = e.to_string();
        let mut cause = e.source();
        while let Some(c) = cause {
            text = format!("{text}: {c}");
            cause = c.source();
        }
        anyhow!(without_keys(&text, &self.url))
    }

    /// The failure of a call with the revert data `revert`, from the error
    /// answer `e` of this node.
    fn failure(&self, revert: Bytes, e: &RpcError<TransportErrorKind>) -> CallFailure {
        CallFailure { revert, message: format!("{:#}", self.redacted(e)) }
    }

    /// Calls the view `call` of the contract at `to`, at the latest block.
    pub async fn view<C: SolCall>(&self, to: Address, call: C) -> Result<C::Return> {
        self.view_at(to, call, BlockId::latest()).await
    }

    /// Calls the view `call` of the contract at `to`, at the block `block`.
    pub async fn view_at<C: SolCall>(&self, to: Address, call: C, block: BlockId) -> Result<C::Return> {
        let request = TransactionRequest::default().with_to(to).with_input(call.abi_encode());
        let out = self
            .provider
            .call(request)
            .block(block)
            .await
            .map_err(|e| self.redacted(&e))
            .with_context(|| format!("calling {} on {to}", C::SIGNATURE))?;
        C::abi_decode_returns(&out).with_context(|| {
            format!("{to} answered {} with 0x{}, which is not what the call returns", C::SIGNATURE, hex::encode(&out))
        })
    }

    /// Calls `data` on `to` as a view and gives the return data.
    pub async fn view_raw(&self, to: Address, data: Vec<u8>) -> Result<Bytes> {
        self.view_raw_at(to, data, BlockId::latest()).await
    }

    /// Calls `data` on `to` as a view at the block `block`, and gives the
    /// return data.
    pub async fn view_raw_at(&self, to: Address, data: Vec<u8>, block: BlockId) -> Result<Bytes> {
        let request = TransactionRequest::default().with_to(to).with_input(Bytes::from(data));
        self.provider
            .call(request)
            .block(block)
            .await
            .map_err(|e| self.redacted(&e))
            .with_context(|| format!("calling a view on {to}"))
    }

    /// `eth_call` of `data` to `to` at the block `block`: what it returns,
    /// or its failure when the node ran the call and saw it fail. Any
    /// other error of the node or of the connection is an error.
    pub async fn call_at(&self, to: Address, data: Vec<u8>, block: BlockId) -> Result<Called> {
        let request = TransactionRequest::default().with_to(to).with_input(Bytes::from(data));
        match self.provider.call(request).block(block).await {
            Ok(out) => Ok(Ok(out)),
            Err(e) => match revert_data(&e) {
                Some(revert) => Ok(Err(self.failure(revert, &e))),
                None => Err(self.redacted(&e)).with_context(|| format!("calling a view on {to}")),
            },
        }
    }

    /// `eth_call` of `data` to `to`, from `from` when it is given, at the
    /// latest block: what it returns, or its failure.
    pub async fn simulate(&self, from: Option<Address>, to: Address, data: &Bytes) -> Result<Called> {
        let mut request = TransactionRequest::default().with_to(to).with_input(data.clone());
        if let Some(from) = from {
            request = request.with_from(from);
        }
        match self.provider.call(request).block(BlockId::latest()).await {
            Ok(out) => Ok(Ok(out)),
            Err(e) => match revert_data(&e) {
                Some(revert) => Ok(Err(self.failure(revert, &e))),
                None => Err(self.redacted(&e)).with_context(|| format!("simulating a call to {to}")),
            },
        }
    }

    /// `eth_estimateGas` of `data` to `to`, from `from` when it is given, at
    /// the latest block: the gas, or the failure when the node saw the call
    /// fail.
    pub async fn estimate(
        &self,
        from: Option<Address>,
        to: Address,
        data: &Bytes,
    ) -> Result<std::result::Result<u64, CallFailure>> {
        self.estimate_at(from, to, data, BlockId::latest()).await
    }

    /// `eth_estimateGas` of `data` to `to`, from `from` when it is given, on
    /// the state of the block `block`: the gas, or the failure when the node
    /// saw the call fail.
    pub async fn estimate_at(
        &self,
        from: Option<Address>,
        to: Address,
        data: &Bytes,
        block: BlockId,
    ) -> Result<std::result::Result<u64, CallFailure>> {
        match self.estimate_raw(from, to, data, block).await {
            Ok(gas) => Ok(Ok(gas)),
            Err(e) => match revert_data(&e) {
                Some(revert) => Ok(Err(self.failure(revert, &e))),
                None => Err(self.redacted(&e)).with_context(|| format!("estimating the gas of a call to {to}")),
            },
        }
    }

    /// `eth_estimateGas` as [`Chain::estimate_at`] does it, for a search of
    /// a size of a transaction that the node estimates within the gas cap. An error
    /// answer of the node that is not a failed call and is not "no such
    /// method" (-32601) is [`Estimated::Refused`], because the node can
    /// estimate a smaller transaction. "No such method", and an error with
    /// no answer of the node (the connection, the time limit, an HTTP
    /// status), are errors.
    pub async fn estimate_size_at(
        &self,
        from: Option<Address>,
        to: Address,
        data: &Bytes,
        block: BlockId,
    ) -> Result<Estimated> {
        match self.estimate_raw(from, to, data, block).await {
            Ok(gas) => Ok(Estimated::Gas(gas)),
            Err(e) => match revert_data(&e) {
                Some(revert) => Ok(Estimated::Failed(self.failure(revert, &e))),
                None if refused(&e) => Ok(Estimated::Refused(format!("{:#}", self.redacted(&e)))),
                None => Err(self.redacted(&e)).with_context(|| format!("estimating the gas of a call to {to}")),
            },
        }
    }

    /// `eth_estimateGas` as [`Chain::estimate_size_at`] does it, for a call
    /// that has no smaller size, where [`Estimated::Refused`] does not show
    /// that the call does not fit. So each error answer that shows that the
    /// call fails or uses too much gas is [`Estimated::Failed`]
    /// ([`call_failure`]), also an answer with revert data and another code
    /// and message. "No such method" (-32601), and no answer of the node,
    /// are errors.
    pub async fn estimate_smallest_at(
        &self,
        from: Option<Address>,
        to: Address,
        data: &Bytes,
        block: BlockId,
    ) -> Result<Estimated> {
        match self.estimate_raw(from, to, data, block).await {
            Ok(gas) => Ok(Estimated::Gas(gas)),
            Err(e) => match call_failure(&e) {
                Some(revert) => Ok(Estimated::Failed(self.failure(revert, &e))),
                None if refused(&e) => Ok(Estimated::Refused(format!("{:#}", self.redacted(&e)))),
                None => Err(self.redacted(&e)).with_context(|| format!("estimating the gas of a call to {to}")),
            },
        }
    }

    /// `eth_estimateGas` of `data` to `to`, from `from` when it is given, on
    /// the state of the block `block`, with each kind of answer kept apart
    /// ([`EstimateAnswer`]): the estimate, a report that the call runs out
    /// of gas, a revert or another failure of the call, another error
    /// answer, or no JSON-RPC answer.
    pub async fn estimate_answer_at(
        &self,
        from: Option<Address>,
        to: Address,
        data: &Bytes,
        block: BlockId,
    ) -> EstimateAnswer {
        match self.estimate_raw(from, to, data, block).await {
            Ok(gas) => EstimateAnswer::Gas(gas),
            Err(e) => {
                let message = format!("{:#}", self.redacted(&e));
                if e.as_error_resp().is_none() {
                    EstimateAnswer::NoAnswer(message)
                } else if out_of_gas(&e) {
                    EstimateAnswer::OutOfGas(message)
                } else {
                    match revert_data(&e) {
                        Some(revert) => EstimateAnswer::Failed { revert, message },
                        None => EstimateAnswer::Error(message),
                    }
                }
            }
        }
    }

    /// The node's answer to `eth_estimateGas` of `data` to `to`, from `from`
    /// when it is given, on the state of the block `block`.
    async fn estimate_raw(
        &self,
        from: Option<Address>,
        to: Address,
        data: &Bytes,
        block: BlockId,
    ) -> std::result::Result<u64, RpcError<TransportErrorKind>> {
        let mut request = TransactionRequest::default().with_to(to).with_input(data.clone());
        if let Some(from) = from {
            request = request.with_from(from);
        }
        self.provider.estimate_gas(request).block(block).await
    }

    /// The latest block's number, time and gas limit.
    pub async fn head(&self) -> Result<Head> {
        let block: Value = self
            .provider
            .raw_request("eth_getBlockByNumber".into(), ("latest", false))
            .await
            .map_err(|e| self.redacted(&e))
            .context("reading the latest block")?;
        let field = |name: &str| quantity(&block[name]).ok_or_else(|| anyhow!("the node's latest block has no {name}"));
        Ok(Head { number: field("number")?, timestamp: field("timestamp")?, gas_limit: field("gasLimit")? })
    }

    /// The most gas that one transaction may use on this chain at the block
    /// `head`: the gas limit in its header, or less where the chain gives a
    /// smaller limit. On an Arbitrum chain the gas limit in the header is
    /// not the gas that a transaction may use. The chain's gas information
    /// contract ([`ARB_GAS_INFO`]) gives the most gas of one transaction
    /// (`getMaxTxGasLimit`) and of one block (the third value of
    /// `getGasAccountingParams`). The result is the least of the header's
    /// gas limit and those values that the chain gives and that are not 0.
    /// A chain without that contract answers each view with no data, and a
    /// chain without one of the views answers it with a revert or another
    /// call failure: that value is then not given. (The gas information
    /// contract has the code `0xfe`, so a fork node that does not implement
    /// it answers with the failure of an invalid opcode.) Another error answer (for example "header not found")
    /// does not show that the chain does not give the value, so it is an
    /// error, as is no answer of the node (the connection, the time limit, an
    /// HTTP status).
    pub async fn transaction_gas(&self, head: &Head) -> Result<u64> {
        let block = BlockId::number(head.number);
        let per_transaction = self.optional_view(ARB_GAS_INFO, IArbGasInfo::getMaxTxGasLimitCall {}, block).await?;
        let per_block =
            self.optional_view(ARB_GAS_INFO, IArbGasInfo::getGasAccountingParamsCall {}, block).await?.map(|r| r._2);
        Ok(least_gas(head.gas_limit, [per_transaction, per_block]))
    }

    /// Calls the view `call` of the contract at `to` at the block `block`:
    /// what it returns, or `None` when the answer does not decode as what
    /// it returns (no contract answers with no data) or when the call fails
    /// ([`failed_call`], [`stopped_by_anvil`]). Another error answer, and no
    /// answer of the node, are errors.
    async fn optional_view<C: SolCall>(&self, to: Address, call: C, block: BlockId) -> Result<Option<C::Return>> {
        let request = TransactionRequest::default().with_to(to).with_input(call.abi_encode());
        match self.provider.call(request).block(block).await {
            Ok(out) => Ok(C::abi_decode_returns(&out).ok()),
            Err(e) if failed_call(&e).is_some() || stopped_by_anvil(&e) => Ok(None),
            Err(e) => Err(self.redacted(&e)).with_context(|| format!("calling {} on {to}", C::SIGNATURE)),
        }
    }

    /// The code at `address`: empty where no contract is.
    pub async fn code(&self, address: Address) -> Result<Bytes> {
        self.code_at(address, BlockId::latest()).await
    }

    /// The code at `address` at the block `block`.
    pub async fn code_at(&self, address: Address, block: BlockId) -> Result<Bytes> {
        self.provider
            .get_code_at(address)
            .block_id(block)
            .await
            .map_err(|e| self.redacted(&e))
            .with_context(|| format!("reading the code at {address}"))
    }

    /// The logs of `address` with the topic `topic0`, and `topic1` when it
    /// is given, in the blocks `from` to `to`. The first request asks for
    /// `window` blocks, or for the whole range when `window` is `None`. A
    /// range that the node refuses is halved, down to one block. So is a
    /// range whose request reaches the time limit ([`Limits`]), to at most
    /// [`Limits::log_window`] blocks, until [`Limits::log_timeouts`] requests
    /// in a row reach it.
    pub async fn logs(
        &self,
        address: Address,
        topic0: B256,
        topic1: Option<B256>,
        from: u64,
        to: u64,
        window: Option<u64>,
    ) -> Result<Vec<Log>> {
        let mut logs = Vec::new();
        if from > to {
            return Ok(logs);
        }
        let mut start = from;
        let mut size = window.unwrap_or_else(|| (to - from).saturating_add(1)).max(1);
        let mut timeouts = 0;
        while start <= to {
            let end = to.min(start.saturating_add(size - 1));
            let mut filter = Filter::new().address(address).event_signature(topic0).from_block(start).to_block(end);
            if let Some(topic1) = topic1 {
                filter = filter.topic1(topic1);
            }
            match self.provider.get_logs(&filter).await {
                Ok(found) => {
                    logs.extend(found);
                    if end == u64::MAX {
                        break;
                    }
                    start = end + 1;
                    timeouts = 0;
                }
                Err(e) if refused(&e) && end > start => {
                    size = (end - start).div_ceil(2);
                    timeouts = 0;
                }
                Err(e) => {
                    if let Some(limits) = self.limits
                        && timed_out(&e)
                        && end > start
                        && timeouts + 1 < limits.log_timeouts
                    {
                        size = (end - start).div_ceil(2).min(limits.log_window).max(1);
                        timeouts += 1;
                        continue;
                    }
                    return Err(self.redacted(&e))
                        .with_context(|| format!("reading the logs of blocks {start} to {end}"));
                }
            }
        }
        Ok(logs)
    }

    /// Signs a transaction of `data` to `to` with `key`, sends it, and waits
    /// for its receipt with no time limit. The nonce is the node's pending
    /// nonce of the key's address. The fee is `max_fee` when it is given,
    /// else the node's gas price, with the node's priority fee when it gives
    /// one and it is not more than the fee. When the node refuses the
    /// transaction, the error gives the node's message. When the transaction
    /// was sent, or may have been sent, and its receipt is not known, the
    /// error is [`Unconfirmed`], with the transaction's hash.
    pub async fn send(
        &self,
        key: &PrivateKeySigner,
        to: Address,
        data: &Bytes,
        gas_limit: u64,
        max_fee: Option<u128>,
    ) -> Result<TransactionReceipt> {
        match self.send_waiting(key, to, data, gas_limit, max_fee, None).await? {
            Sent::Mined(receipt) => Ok(*receipt),
            Sent::Pending { hash, taken, why, .. } => Err(Unconfirmed { hash, taken, why }.into()),
            Sent::Refused { message } => {
                Err(anyhow!("the node refused the transaction, so it was not sent; the node's message: {message}"))
            }
        }
    }

    /// Signs a transaction as [`Chain::sign`] does, then sends it and waits
    /// for its receipt for at most `wait` as [`Chain::send_signed`] does. An
    /// error is an error of [`Chain::sign`], and then nothing was sent.
    pub async fn send_waiting(
        &self,
        key: &PrivateKeySigner,
        to: Address,
        data: &Bytes,
        gas_limit: u64,
        max_fee: Option<u128>,
        wait: Option<Duration>,
    ) -> Result<Sent> {
        let signed = self.sign(key, to, data, gas_limit, max_fee).await?;
        Ok(self.send_signed(&signed, wait).await)
    }

    /// Signs a transaction of `data` to `to` with `key`, with the nonce and
    /// the fee of [`Chain::send`], and sends nothing. A caller that writes the
    /// result to a file before [`Chain::send_signed`] has the hash and the
    /// bytes of the transaction after a stop at any point.
    pub async fn sign(
        &self,
        key: &PrivateKeySigner,
        to: Address,
        data: &Bytes,
        gas_limit: u64,
        max_fee: Option<u128>,
    ) -> Result<Signed> {
        let me = key.address();
        let nonce = self
            .provider
            .get_transaction_count(me)
            .block_id(BlockId::pending())
            .await
            .map_err(|e| self.redacted(&e))
            .context("reading the nonce")?;
        let fee = match max_fee {
            Some(f) => f,
            None => {
                self.provider.get_gas_price().await.map_err(|e| self.redacted(&e)).context("reading the gas price")?
            }
        };
        let tip = self.provider.get_max_priority_fee_per_gas().await.unwrap_or(0).min(fee);
        let mut tx = TxEip1559 {
            chain_id: self.chain_id,
            nonce,
            gas_limit,
            max_fee_per_gas: fee,
            max_priority_fee_per_gas: tip,
            to: TxKind::Call(to),
            value: U256::ZERO,
            access_list: AccessList::default(),
            input: data.clone(),
        };
        let signature = key.sign_transaction_sync(&mut tx).map_err(|e| anyhow!("signing the transaction: {e}"))?;
        let envelope = TxEnvelope::from(tx.into_signed(signature));
        Ok(Signed { hash: *envelope.tx_hash(), nonce, raw: envelope.encoded_2718().into() })
    }

    /// Sends the signed transaction `signed`, and waits for its receipt for
    /// at most `wait` (no limit when `None`). The same bytes can be sent more
    /// than once: they have one hash and one nonce, so the chain mines them
    /// one time at most. The result is one of three:
    ///
    /// - [`Sent::Mined`], with the receipt.
    /// - [`Sent::Refused`], with the node's message, when the node answered
    ///   the send with an error that shows that the transaction was not taken
    ///   from this send. It shows nothing about an earlier send of the same
    ///   bytes. After an earlier result [`Sent::Pending`] for them, the caller
    ///   looks for the receipt, and signs no transaction with another nonce
    ///   for the same work while these bytes can be mined.
    /// - [`Sent::Pending`], with the hash of the signed transaction, in each
    ///   other case: no receipt came in the time, or the wait failed; the send
    ///   got no transaction hash and no JSON-RPC error with an HTTP status
    ///   from 200 to 299 (the connection, the time limit, another HTTP status,
    ///   an answer that does not parse); or the node's error answer shows that
    ///   the node already holds this transaction, or does not show whether the
    ///   transaction was taken. The result does not show that the transaction
    ///   can't be mined, so the caller keeps the hash and looks for its receipt
    ///   later.
    pub async fn send_signed(&self, signed: &Signed, wait: Option<Duration>) -> Sent {
        let (hash, nonce) = (signed.hash, signed.nonce);
        let pending = match self.provider.send_raw_transaction(&signed.raw).await {
            Ok(pending) => pending.with_tx_hash(hash),
            Err(e) => {
                let message = format!("{:#}", self.redacted(&e));
                let (taken, what) = match e.as_error_resp().map(|payload| send_error(payload.code, &payload.message)) {
                    Some(SendError::Refused) => return Sent::Refused { message },
                    Some(SendError::Held) => (true, "the node already holds the transaction"),
                    Some(SendError::NotShown) => {
                        (false, "the node's error answer does not show whether the transaction was taken")
                    }
                    None => (false, NO_HASH),
                };
                return Sent::Pending { hash, nonce, taken, why: format!("{what}: {message}") };
            }
        };
        let receipt = match wait {
            Some(d) => match tokio::time::timeout(d, pending.get_receipt()).await {
                Ok(r) => r,
                Err(_) => {
                    let why = format!("no receipt in {}", crate::counted(d.as_secs(), "second", "seconds"));
                    return Sent::Pending { hash, nonce, taken: true, why };
                }
            },
            None => pending.get_receipt().await,
        };
        match receipt {
            Ok(r) => Sent::Mined(Box::new(r)),
            Err(e) => Sent::Pending { hash, nonce, taken: true, why: format!("{:#}", self.redacted(&e)) },
        }
    }
}

/// A signed transaction ([`Chain::sign`]): its hash, its nonce and its
/// EIP-2718 bytes. Anyone who has the bytes can send them, so the debug form
/// does not show them.
#[derive(Clone, PartialEq, Eq)]
pub struct Signed {
    pub hash: B256,
    pub nonce: u64,
    pub raw: Bytes,
}

impl std::fmt::Debug for Signed {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Signed").field("hash", &self.hash).field("nonce", &self.nonce).finish_non_exhaustive()
    }
}

/// The result of the send of a signed transaction ([`Chain::send_signed`]).
#[derive(Debug)]
pub enum Sent {
    /// It was mined, with this receipt.
    Mined(Box<TransactionReceipt>),
    /// Its receipt is not known: its hash and its nonce, whether the node took
    /// it, and why the receipt is not known. It can be on the chain already,
    /// and unless its nonce is used it can still be mined. `taken` is false
    /// when no answer of the node shows whether the node took it. The node's
    /// pending nonce can then be the nonce of this transaction, so a
    /// transaction that is sent next can have the same one.
    Pending { hash: B256, nonce: u64, taken: bool, why: String },
    /// The node did not take it from this send: the node's message, with no
    /// part of the URL that can hold an access key, except its origin. A transaction whose same
    /// bytes were sent before can be on the chain, or can still be mined, from
    /// that earlier send.
    Refused { message: String },
}

/// The error of a transaction that was sent (`taken`), or that may have been
/// sent, and whose receipt is not known. A caller finds it in an error with
/// `downcast_ref`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Unconfirmed {
    pub hash: B256,
    pub taken: bool,
    pub why: String,
}

impl std::fmt::Display for Unconfirmed {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let what = if self.taken { "was sent, and its receipt is not known" } else { "may have been sent" };
        write!(
            f,
            "transaction {:#x} {what}: {}. Look for the receipt of this transaction before you run the command again",
            self.hash, self.why
        )
    }
}

impl std::error::Error for Unconfirmed {}

/// The least of `header` (the gas limit in a block's header) and each of
/// `given` that the chain gave and that is not 0. A value above 64 bits
/// does not lower the result.
pub fn least_gas(header: u64, given: [Option<U256>; 2]) -> u64 {
    given
        .into_iter()
        .flatten()
        .filter(|v| !v.is_zero())
        .map(|v| u64::try_from(v).unwrap_or(u64::MAX))
        .fold(header, u64::min)
}

/// A payment from a fund: `rate × units`, or the whole balance when that
/// is more, or when the product does not fit in 256 bits (`STEPS.md`,
/// section 9). `balance` is `fundBalance()` or `forwardBalance(pools, id)`:
/// all the tokens of the fund, from which the instance pays senders.
pub fn payment(rate: U256, units: U256, balance: U256) -> U256 {
    match rate.checked_mul(units) {
        Some(due) if due <= balance => due,
        _ => balance,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn payments() {
        let u = U256::from;
        assert_eq!(payment(u(3u8), u(4u8), u(100u8)), u(12u8));
        assert_eq!(payment(u(3u8), u(4u8), u(10u8)), u(10u8));
        assert_eq!(payment(U256::MAX, u(2u8), u(5u8)), u(5u8));
        assert_eq!(payment(u(0u8), u(9u8), u(5u8)), u(0u8));
        assert_eq!(payment(u(7u8), u(9u8), u(0u8)), u(0u8));
    }

    #[test]
    fn the_url_is_shown_as_its_origin() {
        let url: Url = "https://node.example:8545/v1/secret?key=abcdef".parse().unwrap();
        let s = shown(&url);
        assert_eq!(s, "https://node.example:8545/...");
        assert!(!s.contains("secret") && !s.contains("abcdef"));
    }

    #[test]
    fn the_transaction_gas_is_the_least_limit_that_the_chain_gives() {
        let u = |n: u64| Some(U256::from(n));
        // An Arbitrum header holds a large gas limit; the gas information
        // contract gives the gas of a transaction and of a block.
        let header = 1u64 << 50;
        assert_eq!(least_gas(header, [u(32_000_000), u(32_000_000)]), 32_000_000);
        assert_eq!(least_gas(header, [u(20_000_000), u(32_000_000)]), 20_000_000);
        // A chain without getMaxTxGasLimit: the gas of a block.
        assert_eq!(least_gas(header, [None, u(32_000_000)]), 32_000_000);
        // A chain without the contract: the header's gas limit.
        assert_eq!(least_gas(30_000_000, [None, None]), 30_000_000);
        // 0 is not a limit, a value above the header does not raise it, and
        // a value above 64 bits does not lower it.
        assert_eq!(least_gas(30_000_000, [u(0), u(0)]), 30_000_000);
        assert_eq!(least_gas(30_000_000, [u(40_000_000), None]), 30_000_000);
        assert_eq!(least_gas(30_000_000, [Some(U256::MAX), None]), 30_000_000);
    }

    /// The revert data of a failed call is the data of the answer, whatever
    /// the message. The data does not change whether the call failed.
    #[test]
    fn the_revert_data_of_a_failed_call_does_not_depend_on_the_message() {
        let data_of = |code: i64, message: &str, data: Value| {
            let answer = serde_json::json!({ "code": code, "message": message, "data": data }).to_string();
            revert_data(&RpcError::ErrorResp(serde_json::from_str(&answer).unwrap()))
        };
        for (code, message) in [(3, "execution error"), (3, "execution reverted"), (-32000, "invalid opcode: INVALID")]
        {
            for data in [Value::from("0x1234"), serde_json::json!({ "data": "0x1234" })] {
                assert_eq!(data_of(code, message, data), Some(Bytes::from(vec![0x12, 0x34])), "{code} {message}");
            }
            for data in [Value::Null, Value::from("0x")] {
                assert_eq!(data_of(code, message, data), Some(Bytes::new()), "{code} {message}");
            }
        }
        for data in [Value::from("0x1234"), Value::Null] {
            assert_eq!(data_of(-32015, "VM execution error", data), None);
        }
    }

    /// [`Chain::transaction_gas`] with the header's gas limit 1,000, when the
    /// node answers getMaxTxGasLimit with `per_transaction` and
    /// getGasAccountingParams with `per_block`.
    fn gas_with(per_transaction: crate::mock::Reply, per_block: crate::mock::Reply) -> Result<u64> {
        let node = crate::mock::Node::start(move |method, params| match method {
            "eth_chainId" => Ok(crate::mock::quantity(1)),
            "eth_call" => {
                let (to, input) = crate::mock::call_of(params);
                assert_eq!(to, Some(ARB_GAS_INFO));
                if input == IArbGasInfo::getMaxTxGasLimitCall::SELECTOR {
                    per_transaction.clone()
                } else {
                    per_block.clone()
                }
            }
            m => Err(crate::mock::no_method(m)),
        });
        block_on(async {
            let chain = connect(&node.url).await?;
            chain.transaction_gas(&Head { number: 7, timestamp: 1, gas_limit: 1_000 }).await
        })
    }

    /// A gas information value is left out only when its call fails or its
    /// answer does not decode. Another error answer, and no answer, stop the
    /// read with an error that gives the node's message.
    #[test]
    fn a_gas_information_value_is_left_out_only_when_its_call_fails_or_does_not_decode() {
        use crate::mock::{hex, no_answer, no_method};
        let word = |n: u64| U256::from(n).to_be_bytes::<32>();
        let per_transaction = || Ok(hex(&word(300)));
        let per_block = || Ok(hex(&[word(1), word(2), word(400)].concat()));
        assert_eq!(gas_with(per_transaction(), per_block()).unwrap(), 300);
        let error =
            |code: i64, message: &str, data: Option<&str>| Err((code, message.to_string(), data.map(str::to_string)));
        let left_out = [
            // No contract, and an answer that is not a word.
            Ok(hex(&[])),
            Ok(hex(&[1, 2, 3])),
            // A revert, with and without revert data, and with revert data
            // and another code; another failure of the call.
            error(3, "execution reverted", Some("0x")),
            error(-32000, "execution reverted", None),
            error(-32015, "VM execution error", Some("0x1234")),
            error(-32000, "invalid opcode: INVALID", None),
            // The answer of anvil 1.8.5 to each of the two views when the
            // code of the contract is 0xfe.
            error(-32003, "EVM error InvalidFEOpcode", None),
        ];
        for answer in left_out {
            assert_eq!(gas_with(answer.clone(), per_block()).unwrap(), 400, "{answer:?}");
            assert_eq!(gas_with(per_transaction(), answer.clone()).unwrap(), 300, "{answer:?}");
            assert_eq!(gas_with(answer.clone(), answer.clone()).unwrap(), 1_000, "{answer:?}");
        }
        let stops = [
            (error(-32000, "header not found", None), "error code -32000: header not found"),
            (error(-32005, "gas limit of this node", None), "error code -32005: gas limit of this node"),
            // The state of a fork is not read, and messages of another form.
            (error(-32003, "EVM error FatalExternalError", None), "error code -32003: EVM error FatalExternalError"),
            (error(-32003, "EVM error: no state", None), "error code -32003: EVM error: no state"),
            (error(-32003, "EVM error no state", None), "error code -32003: EVM error no state"),
            // "No such method" is no failure of the call, whatever its message.
            (error(-32601, "EVM error InvalidFEOpcode", None), "error code -32601: EVM error InvalidFEOpcode"),
            (Err(no_method("eth_call")), "error code -32601: the stand-in node has no method eth_call"),
        ];
        let calls = ["getMaxTxGasLimit()", "getGasAccountingParams()"];
        for (answer, message) in stops {
            let errors = [gas_with(answer.clone(), per_block()), gas_with(per_transaction(), answer)];
            for (got, call) in errors.into_iter().zip(calls) {
                assert_eq!(
                    format!("{:#}", got.unwrap_err()),
                    format!("calling {call} on {ARB_GAS_INFO}: server returned an error response: {message}")
                );
            }
        }
        assert!(gas_with(Err(no_answer()), per_block()).is_err());
        assert!(gas_with(per_transaction(), Err(no_answer())).is_err());
    }

    /// What each error answer to a send shows, with the messages of
    /// go-ethereum and of Nitro. A message that is not known does not show
    /// whether the transaction was taken.
    #[test]
    fn the_error_answers_to_a_send() {
        for message in [
            "already known",
            "ALREADY KNOWN",
            "known transaction: 2a0c",
            "Known transaction",
            "transaction already imported",
        ] {
            assert_eq!(send_error(-32000, message), SendError::Held, "{message}");
            assert_eq!(send_error(-32603, message), SendError::NotShown, "{message}");
        }
        for (code, message) in [
            (-32000, "nonce too low"),
            (-32000, "nonce too low: address 0x11, tx: 4 state: 5"),
            (-32000, "nonce too high: address 0x11, tx: 6 state: 5"),
            (-32002, "request timed out"),
            (-32000, "context deadline exceeded"),
            (-32000, "context canceled"),
            (-32000, "Post \"https://sequencer.example/\": EOF"),
            (-32000, "Post \"https://sequencer.example/\": read: connection reset by peer"),
            (-32000, "unexpected EOF"),
            (-32000, "502 Bad Gateway: <html>"),
            (-32000, "503 Service Unavailable"),
            (-32000, "524"),
            (-32000, "failed to publish transaction to any of the forwarding targets"),
            (-32000, "sequencer internal error"),
            (-32000, "Internal error"),
            (-32603, "method handler crashed"),
            (-32603, "Internal JSON-RPC error."),
            (-32000, "invalid character '<' looking for beginning of value"),
            (-32000, "JSON-RPC response has no result"),
            (-32000, "read tcp 10.0.0.1:1->10.0.0.2:2: read: connection reset by peer"),
            (-32000, "write tcp 10.0.0.1:1->10.0.0.2:2: write: broken pipe"),
            (-32000, "connection lost"),
            (-32000, "client is closed"),
            (-32000, "chosen sequencer failed to update redis: read tcp: connection reset by peer"),
            (-32000, "geth rejected block as non-canonical"),
            (-32000, "leveldb: closed"),
            (-32000, "sequencer temporarily not available"),
            // go-ethereum 1.15.0 to 1.15.3 keeps the transaction.
            (-32000, "insufficient funds for gas * price + value: balance 1, tx cost 2, overshot 1"),
            (-32000, "transaction underpriced"),
            (-32000, "replacement transaction underpriced"),
            (-32000, "txpool is full"),
            // The words of a refusal after other words.
            (-32000, "Post \"https://sequencer.example/\": oversized data"),
            (-32000, "unknown transaction type"),
            (-32000, "5000 is more than the limit"),
            (-32000, ""),
        ] {
            assert_eq!(send_error(code, message), SendError::NotShown, "{code} {message}");
        }
        for (code, message) in [
            (-32000, "insufficient funds for gas * price + value: address 0x11 have 1 want 2"),
            (-32000, "max fee per gas less than block base fee: address 0x11, maxFeePerGas: 1 baseFee: 2"),
            (-32000, "max fee per gas less than block base fee: maxFeePerGas: 1 baseFee: 2"),
            (-32000, "gas limit reached"),
            (-32000, "transaction sender is not on the whitelist"),
            (-32000, "currently not accepting transactions due to expected surplus being below threshold"),
            (-32000, "publishing transactions not supported by this endpoint"),
            (-32000, "Transaction rejected by chain policy"),
            (-32000, "tx fee (1.20 ether) exceeds the configured cap (1.00 ether)"),
            (-32601, "the method eth_sendRawTransaction does not exist/is not available"),
            (-32000, "intrinsic gas too low"),
            (-32000, "intrinsic gas too low: gas 1, minimum needed 2"),
            (-32000, "insufficient gas for floor data gas cost: gas 1, minimum needed 2"),
            (-32000, "transaction gas limit too high (cap: 1, tx: 2)"),
            (-32000, "oversized data: transaction size 2, limit 1"),
            (-32000, "oversized data"),
            (-32000, "transaction type not supported"),
            (-32000, "invalid chain id for signer: have 1 want 2"),
            (-32000, "transaction gas price below minimum: gas tip cap 1, minimum needed 2"),
        ] {
            assert_eq!(send_error(code, message), SendError::Refused, "{message}");
            assert_eq!(send_error(-32603, message), SendError::NotShown, "{message}");
        }
    }

    /// An error shows no part of the URL that can hold an access key, except the
    /// host name, also with another scheme, without the host, and alone. The words of the
    /// error that are also in the URL stay.
    #[test]
    fn an_error_shows_no_part_of_the_url_that_can_hold_a_key() {
        let shown = |url: &str, text: &str| without_keys(text, &url.parse().unwrap());
        let url = "http://host.example/v2/Ab3dEf";
        for (text, want) in [
            ("for url (http://host.example/v2/Ab3dEf)", "for url (http://host.example/...)"),
            ("for url (https://host.example/v2/Ab3dEf)", "for url (https://host.example/...)"),
            ("Cannot POST /v2/Ab3dEf", "Cannot POST /..."),
            ("no project Ab3dEf, v2", "no project ..., v2"),
            ("the word xAb3dEfx", "the word xAb3dEfx"),
        ] {
            assert_eq!(shown(url, text), want);
        }
        let url = "https://us%65r:pass@host.example/arb-mainnet/rpc?key=a%2Bb%3D&chain=1&Zz9";
        for (text, want) in [
            (
                "at https://us%65r:pass@host.example/arb-mainnet/rpc?key=a%2Bb%3D&chain=1&Zz9",
                "at https://host.example/...",
            ),
            ("at https://host.example/arb-mainnet/rpc?key=a%2Bb%3D&chain=1&Zz9", "at https://host.example/..."),
            ("POST /arb-mainnet/rpc?key=a%2Bb%3D&chain=1&Zz9", "POST /..."),
            ("POST /arb-mainnet/rpc", "POST /..."),
            ("query key=a%2Bb%3D&chain=1&Zz9", "query ..."),
            ("keys a%2Bb%3D, a+b= and Zz9", "keys ..., ... and ..."),
            ("name us%65r, pass", "name ..., ..."),
            ("rpc 1 of arb-mainnet", "rpc 1 of arb-mainnet"),
            ("pass1 of 2", "pass1 of 2"),
        ] {
            assert_eq!(shown(url, text), want);
        }
        for url in ["http://127.0.0.1:8545", "http://127.0.0.1:8545/", "http://me:pass@127.0.0.1:8545/"] {
            let text = "100 wei/gas, 1/2, v2 at /";
            assert_eq!(shown(url, text), text);
            assert_eq!(shown(url, "at http://127.0.0.1:8545/ now"), "at http://127.0.0.1:8545/... now");
            assert_eq!(shown(url, &format!("at {url}")).trim_end_matches("/..."), "at http://127.0.0.1:8545");
        }
        assert_eq!(shown("http://host.example/evm/1", "error 1 at /evm/1"), "error 1 at /...");
    }

    /// A key in text that is written with codes, as a server writes the URL of
    /// a request in a link or in JSON, and the decoded forms of each part of
    /// the URL. The host name is shown.
    #[test]
    fn an_error_shows_no_key_that_is_written_with_codes_or_decoded() {
        let shown = |url: &str, text: &str| without_keys(text, &url.parse().unwrap());
        let url = "https://host.example/v2/Ab3dEf9kQ2xYz7Lm";
        for (text, want) in [
            ("<a href=\"/login?next=%2Fv2%2FAb3dEf9kQ2xYz7Lm\">", "<a href=\"/login?next=/...\">"),
            ("next=%2fv2%2fAb3dEf9kQ2xYz7Lm", "next=%2fv2%2f..."),
            ("%252FAb3dEf9kQ2xYz7Lm", "%252F..."),
            ("xAb3dEf9kQ2xYz7Lmx", "x...x"),
        ] {
            assert_eq!(shown(url, text), want);
        }
        assert_eq!(shown("https://host.example/v2/Ab3dEf", "at %2fAb3dEf and xAb3dEf"), "at %2f... and xAb3dEf");
        let url = "https://host.example/?key=Zz9yXw8v&Qq7";
        assert_eq!(shown(url, "key%3DZz9yXw8v"), "key%3D...");
        assert_eq!(shown(url, "key=Zz9yXw8v\\u0026Qq7"), "key=...\\u0026...");
        let url = "https://us%65r:p%40ss@host.example/rpc/a%2Bb%3Dc/K+9";
        for (text, want) in [
            ("user, p@ss, p%40ss", "..., ..., ..."),
            ("no project a+b=c", "no project ..."),
            ("no project K%2B9", "no project ..."),
            ("Cannot POST /rpc/a+b=c/K+9", "Cannot POST /..."),
            ("users 1", "users 1"),
        ] {
            assert_eq!(shown(url, text), want);
        }
        assert_eq!(
            shown("https://Ab3dEf9k.example/x", "at https://ab3def9k.example/x"),
            "at https://ab3def9k.example/..."
        );
        assert_eq!(shown("https://host.example/%31", "error 1 of 11"), "error 1 of 11");
    }

    /// The time limit `request` of each request, and 3 requests for logs in a
    /// row that reach it end a search, with at most 100 blocks after the
    /// first of them.
    fn limits(request: Duration) -> Limits {
        Limits { request, log_window: 100, log_timeouts: 3 }
    }

    /// A stand-in node with the nonce 5 that answers the send with `on_send`,
    /// and has no receipt of any transaction.
    fn sending_node(on_send: impl Fn() -> crate::mock::Reply + Send + Sync + 'static) -> crate::mock::Node {
        use crate::mock::{no_method, quantity};
        crate::mock::Node::start(move |method, _| match method {
            "eth_chainId" | "eth_blockNumber" | "eth_gasPrice" | "eth_maxPriorityFeePerGas" => Ok(quantity(1)),
            "eth_getTransactionCount" => Ok(quantity(5)),
            "eth_sendRawTransaction" => on_send(),
            "eth_getTransactionReceipt" => Ok(Value::Null),
            m => Err(no_method(m)),
        })
    }

    /// The result of one send to `node`, with the time limit `limit` of each
    /// request and no wait for a receipt.
    fn sent_to(node: &crate::mock::Node, limit: Option<Duration>) -> Result<Sent> {
        let key = PrivateKeySigner::from_bytes(&B256::repeat_byte(0x42)).unwrap();
        block_on(async {
            let chain = connect_within(&node.url, limit.map(limits)).await?;
            let data = Bytes::from(vec![1, 2, 3, 4]);
            chain.send_waiting(&key, Address::repeat_byte(0x22), &data, 90_000, None, Some(Duration::ZERO)).await
        })
    }

    /// The hash of the one transaction that `node` received: the keccak256 of
    /// its bytes.
    fn received(node: &crate::mock::Node) -> B256 {
        let sends = node.params_of("eth_sendRawTransaction");
        assert_eq!(sends.len(), 1, "one send");
        alloy::primitives::keccak256(form::unhex(sends[0][0].as_str().unwrap()).unwrap())
    }

    /// A send that gets no transaction hash and no JSON-RPC error with an HTTP
    /// status of success gives the pending form with the hash of the signed
    /// transaction: an HTTP error status, a closed connection, an
    /// answer that does not parse, an answer that is not a hash, and the time
    /// limit of the request.
    #[test]
    fn a_send_with_no_answer_is_pending_with_the_hash_of_the_signed_transaction() {
        use crate::mock::{closed, no_answer, not_json};
        type Case = (&'static str, fn() -> crate::mock::Reply, Option<Duration>);
        let cases: [Case; 5] = [
            ("an HTTP status", || Err(no_answer()), None),
            ("a closed connection", || Err(closed()), None),
            ("not JSON", || Err(not_json()), None),
            ("not a hash", || Ok(Value::Null), None),
            (
                "the time limit",
                || {
                    std::thread::sleep(Duration::from_secs(20));
                    Ok(Value::Null)
                },
                Some(Duration::from_secs(2)),
            ),
        ];
        for (name, on_send, limit) in cases {
            let node = sending_node(on_send);
            let Sent::Pending { hash, nonce, taken, why } = sent_to(&node, limit).unwrap() else {
                panic!("{name}: not the pending form")
            };
            assert_eq!((hash, nonce, taken), (received(&node), 5, false), "{name}");
            assert!(why.starts_with(&format!("{NO_HASH}: ")), "{name}: {why}");
        }
    }

    /// An error answer to a send: refused with the node's message; or the
    /// pending form, when the node already holds the transaction and when the
    /// answer does not show whether it was taken.
    #[test]
    fn an_error_answer_to_a_send_is_refused_unless_the_transaction_can_be_taken() {
        let answer = |message: &'static str| sending_node(move || Err((-32000, message.to_string(), None)));
        let shown = |message: &str| format!("server returned an error response: error code -32000: {message}");
        let refused = "insufficient funds for gas * price + value: address 0x11 have 1 want 2";
        match sent_to(&answer(refused), None).unwrap() {
            Sent::Refused { message } => assert_eq!(message, shown(refused)),
            other => panic!("{other:?}"),
        }
        for (message, held, what) in [
            ("already known", true, "the node already holds the transaction"),
            ("nonce too low", false, "the node's error answer does not show whether the transaction was taken"),
        ] {
            let node = answer(message);
            let Sent::Pending { hash, nonce, taken, why } = sent_to(&node, None).unwrap() else {
                panic!("{message}: not the pending form")
            };
            assert_eq!((hash, nonce, taken), (received(&node), 5, held), "{message}");
            assert_eq!(why, format!("{what}: {}", shown(message)));
        }
    }

    /// The hash of a transaction that the node took is that of the signed
    /// transaction, whatever hash the node answers.
    #[test]
    fn a_taken_transaction_with_no_receipt_is_pending_with_its_hash() {
        let node = sending_node(|| Ok(crate::mock::hex(&[0xab; 32])));
        let Sent::Pending { hash, nonce, taken, why } = sent_to(&node, None).unwrap() else {
            panic!("not the pending form")
        };
        assert_eq!((hash, nonce, taken), (received(&node), 5, true));
        assert_eq!(why, "no receipt in 0 seconds");
    }

    /// An error before the send is an error, and nothing is sent.
    #[test]
    fn an_error_before_the_send_sends_nothing() {
        for (fails, what) in
            [("eth_getTransactionCount", "reading the nonce"), ("eth_gasPrice", "reading the gas price")]
        {
            let node = crate::mock::Node::start(move |method, _| match method {
                m if m == fails => Err(crate::mock::no_answer()),
                _ => Ok(crate::mock::quantity(1)),
            });
            let e = sent_to(&node, None).unwrap_err();
            assert!(format!("{e:#}").starts_with(what), "{e:#}");
            assert!(node.params_of("eth_sendRawTransaction").is_empty(), "{fails}");
        }
    }

    /// A request that the node takes and does not answer ends at the time
    /// limit, with an error.
    #[test]
    fn a_request_with_no_answer_ends_at_the_time_limit() {
        let node = crate::mock::Node::start(|method, _| {
            if method == "eth_getCode" {
                std::thread::sleep(Duration::from_secs(20));
            }
            Ok(crate::mock::quantity(1))
        });
        let start = std::time::Instant::now();
        let e = block_on(async {
            let chain = connect_within(&node.url, Some(limits(Duration::from_secs(2)))).await?;
            chain.code(Address::ZERO).await
        })
        .unwrap_err();
        assert!(format!("{e:#}").contains("timed out"), "{e:#}");
        assert!(start.elapsed() < Duration::from_secs(15), "{:?}", start.elapsed());
    }

    /// A signature sends nothing. The same signed bytes can be sent two times,
    /// with no request for a nonce and no new signature.
    #[test]
    fn a_signed_transaction_is_sent_as_the_same_bytes_each_time() {
        let node = sending_node(|| Ok(crate::mock::hex(&[0xab; 32])));
        let key = PrivateKeySigner::from_bytes(&B256::repeat_byte(0x42)).unwrap();
        block_on(async {
            let chain = connect(&node.url).await?;
            let data = Bytes::from(vec![1, 2, 3, 4]);
            let signed = chain.sign(&key, Address::repeat_byte(0x22), &data, 90_000, Some(7)).await?;
            assert!(node.params_of("eth_sendRawTransaction").is_empty(), "nothing is sent");
            assert_eq!((signed.nonce, signed.hash), (5, alloy::primitives::keccak256(&signed.raw)));
            assert!(!format!("{signed:?}").contains(&hex::encode(&signed.raw)), "the bytes are not shown");
            for _ in 0..2 {
                match chain.send_signed(&signed, Some(Duration::ZERO)).await {
                    Sent::Pending { hash, nonce: 5, taken: true, .. } => assert_eq!(hash, signed.hash),
                    other => panic!("{other:?}"),
                }
            }
            let sends = node.params_of("eth_sendRawTransaction");
            assert_eq!(sends, vec![vec![crate::mock::hex(&signed.raw)]; 2]);
            assert_eq!(node.params_of("eth_getTransactionCount").len(), 1);
            Ok(())
        })
        .unwrap();
    }

    /// The block ranges of the requests for logs of the blocks 1 to 1,000,
    /// and the result, when the node gives no answer in the time limit to a
    /// range of more than `most` blocks.
    fn slow_logs(most: u64) -> (Vec<(u64, u64)>, Result<Vec<Log>>) {
        let range = |p: &[Value]| (quantity(&p[0]["fromBlock"]).unwrap(), quantity(&p[0]["toBlock"]).unwrap());
        let node = crate::mock::Node::start(move |method, params| {
            if method != "eth_getLogs" {
                return Ok(crate::mock::quantity(1));
            }
            let (from, to) = range(params);
            if to - from + 1 > most {
                std::thread::sleep(Duration::from_secs(6));
            }
            Ok(serde_json::json!([]))
        });
        let result = block_on(async {
            let chain = connect_within(&node.url, Some(limits(Duration::from_secs(2)))).await?;
            chain.logs(Address::ZERO, B256::ZERO, None, 1, 1_000, None).await
        });
        (node.params_of("eth_getLogs").iter().map(|p| range(p)).collect(), result)
    }

    /// A request for logs that reaches the time limit is asked again for a
    /// smaller range, and the whole range is read. The search ends when the
    /// given number of requests in a row reach the limit.
    #[test]
    fn a_range_of_logs_that_reaches_the_time_limit_is_made_smaller() {
        let (asked, result) = slow_logs(50);
        assert!(result.unwrap().is_empty());
        assert_eq!(asked[..4], [(1, 1_000), (1, 100), (1, 50), (51, 100)]);
        assert_eq!((asked.len(), asked.last()), (22, Some(&(951, 1_000))));
        let (asked, result) = slow_logs(0);
        assert_eq!(asked, [(1, 1_000), (1, 100), (1, 50)]);
        let e = format!("{:#}", result.unwrap_err());
        assert!(e.starts_with("reading the logs of blocks 1 to 50") && e.contains("timed out"), "{e}");
    }

    #[test]
    fn quantities() {
        assert_eq!(quantity(&Value::String("0x2a".into())), Some(42));
        assert_eq!(quantity(&Value::String("42".into())), None);
    }

    /// The error answers that are a call failure for the estimate of a call
    /// that has no smaller size (STEPS.md section 13.12, the route settle),
    /// with the revert data of each, and the error answers that are not.
    #[test]
    fn the_call_failures_of_a_call_that_has_no_smaller_size() {
        let failure = |code: i64, message: &str, data: Value| {
            let answer = serde_json::json!({ "code": code, "message": message, "data": data }).to_string();
            call_failure(&RpcError::ErrorResp(serde_json::from_str(&answer).unwrap()))
        };
        let with_data = Some(Bytes::from(vec![0x12, 0x34]));
        // Revert data, with any code and message.
        assert_eq!(failure(3, "execution reverted", "0x1234".into()), with_data);
        assert_eq!(failure(3, "execution error", "0x1234".into()), with_data);
        assert_eq!(failure(-32015, "VM execution error", "0x1234".into()), with_data);
        assert_eq!(failure(-32015, "VM execution error", serde_json::json!({ "data": "0x1234" })), with_data);
        // The code 3, or a word of the list in capital or small letters, with
        // no revert data.
        assert_eq!(failure(3, "execution error", Value::Null), Some(Bytes::new()));
        for word in FAILED.iter().chain(&TOO_MUCH_GAS) {
            for word in [word.to_string(), word.to_ascii_uppercase()] {
                assert_eq!(failure(-32000, &format!("err: {word} (1)"), Value::Null), Some(Bytes::new()), "{word}");
            }
        }
        // No revert data: no byte, no hex, no prefix, half a byte, or another
        // member of an object.
        for data in ["0x", "header", "1234", "0x123"] {
            assert_eq!(failure(-32015, "VM execution error", data.into()), None, "{data}");
            assert_eq!(failure(-32015, "VM execution error", serde_json::json!({ "data": data })), None, "{data}");
        }
        assert_eq!(failure(-32015, "VM execution error", serde_json::json!({ "hash": "0x1234" })), None);
        assert_eq!(failure(-32000, "header not found", Value::Null), None);
        assert_eq!(failure(-32003, "EVM error InvalidFEOpcode", Value::Null), None);
        assert_eq!(failure(-32000, "execution aborted (timeout = 5s)", Value::Null), None);
        // "No such method" is not a call failure, whatever its message and
        // its data.
        assert_eq!(failure(-32601, "no method: gas limit, revert", "0x1234".into()), None);
    }

    /// Each kind of answer to an estimate is kept apart: the first byte of
    /// the calldata selects the stand-in node's answer.
    #[test]
    fn the_answers_to_an_estimate() {
        let node = crate::mock::Node::start(|method, params| match method {
            "eth_chainId" => Ok(crate::mock::quantity(1)),
            "eth_estimateGas" => match crate::mock::call_of(params).1.first() {
                Some(0) => Ok(crate::mock::quantity(21_000)),
                Some(1) => Err((-32000, "out of gas".to_string(), None)),
                Some(2) => Err((-32000, "gas required exceeds allowance (32000000)".to_string(), None)),
                Some(3) => Err((3, "execution reverted".to_string(), Some("0x1234".to_string()))),
                Some(4) => Err((-32000, "invalid opcode: INVALID".to_string(), None)),
                Some(5) => Err((-32000, "header not found".to_string(), None)),
                Some(6) => Err(crate::mock::no_method(method)),
                _ => Err(crate::mock::no_answer()),
            },
            m => Err(crate::mock::no_method(m)),
        });
        let answers = block_on(async {
            let chain = connect(&node.url).await?;
            let mut out = Vec::new();
            for b in 0u8..8 {
                let data = Bytes::from(vec![b]);
                out.push(chain.estimate_answer_at(None, Address::ZERO, &data, BlockId::number(7)).await);
            }
            Ok(out)
        })
        .unwrap();
        assert_eq!(answers[0], EstimateAnswer::Gas(21_000));
        assert!(matches!(&answers[1], EstimateAnswer::OutOfGas(m) if m.contains("out of gas")), "{:?}", answers[1]);
        assert!(matches!(&answers[2], EstimateAnswer::OutOfGas(m) if m.contains("gas required exceeds")));
        assert!(
            matches!(&answers[3], EstimateAnswer::Failed { revert, message } if revert[..] == [0x12, 0x34] && message.contains("reverted")),
            "{:?}",
            answers[3]
        );
        assert!(matches!(&answers[4], EstimateAnswer::Failed { revert, .. } if revert.is_empty()));
        assert!(matches!(&answers[5], EstimateAnswer::Error(m) if m.contains("header not found")));
        assert!(matches!(&answers[6], EstimateAnswer::Error(m) if m.contains("no method")));
        assert!(matches!(&answers[7], EstimateAnswer::NoAnswer(_)), "{:?}", answers[7]);
    }
}
