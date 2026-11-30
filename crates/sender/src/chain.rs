//! One JSON-RPC node: views, simulations, gas estimates, logs and signed
//! transactions.
//!
//! The node's URL is given by its caller; there is no default. The URL can
//! hold an access key, so it is never shown: an error shows only its
//! origin.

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

/// What a simulated call did: its return data, or, when it reverted, its
/// revert data (empty when it has none).
pub type Called = std::result::Result<Bytes, Bytes>;

/// The node's answer to the gas estimate of one size of a transaction, in a
/// search for a size that the node estimates within the gas cap
/// ([`Chain::estimate_size_at`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Estimated {
    /// The node's estimate.
    Gas(u64),
    /// The node ran the call and saw it fail: the revert data, empty when
    /// it has none.
    Failed(Bytes),
    /// The node answered with an error that is not a failed call and is not
    /// "no such method" (-32601): the node's message, with the URL shown
    /// only as its origin. A node can give such an error for a transaction
    /// that is too large, and give an estimate for a smaller one.
    Refused(String),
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

/// `url` as it may be shown: its scheme, host and port, then `/...`.
pub fn shown(url: &Url) -> String {
    format!("{}/...", url.origin().ascii_serialization())
}

/// Connects to the node at `rpc` and reads its chain id.
pub async fn connect(rpc: &str) -> Result<Chain> {
    let url: Url = rpc.parse().map_err(|_| anyhow!("the value of --rpc is not a URL"))?;
    let client = reqwest::Client::builder().build().context("making the HTTP client")?;
    let provider = ProviderBuilder::new().disable_recommended_fillers().connect_reqwest(client, url.clone());
    let mut chain = Chain { provider, chain_id: 0, url };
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

/// The revert data of a call that the node ran and saw fail. `None` for any
/// other error: the node did not run the call.
fn revert_data(e: &RpcError<TransportErrorKind>) -> Option<Bytes> {
    let payload = e.as_error_resp()?;
    let message = payload.message.to_ascii_lowercase();
    let failed = payload.code == 3 || FAILED.iter().any(|w| message.contains(w));
    failed.then(|| payload.as_revert_data().unwrap_or_default())
}

/// Whether the node refused a request that it may take when it is smaller:
/// an error answer other than "no such method" (-32601).
fn refused(e: &RpcError<TransportErrorKind>) -> bool {
    e.as_error_resp().is_some_and(|payload| payload.code != -32601)
}

/// A JSON-RPC quantity (`0x2a`) as a number.
fn quantity(value: &Value) -> Option<u64> {
    u64::from_str_radix(value.as_str()?.strip_prefix("0x")?, 16).ok()
}

impl Chain {
    /// An error of this node, with its causes, and the URL shown only as its
    /// origin wherever it appears.
    fn redacted(&self, e: &dyn std::error::Error) -> anyhow::Error {
        let mut text = e.to_string();
        let mut cause = e.source();
        while let Some(c) = cause {
            text = format!("{text}: {c}");
            cause = c.source();
        }
        let mut bare = self.url.clone();
        let _ = bare.set_username("");
        let _ = bare.set_password(None);
        let shown = shown(&self.url);
        anyhow!(text.replace(self.url.as_str(), &shown).replace(bare.as_str(), &shown))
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

    /// `eth_call` of `data` to `to`, from `from` when it is given, at the
    /// latest block: what it returns, or its revert data.
    pub async fn simulate(&self, from: Option<Address>, to: Address, data: &Bytes) -> Result<Called> {
        let mut request = TransactionRequest::default().with_to(to).with_input(data.clone());
        if let Some(from) = from {
            request = request.with_from(from);
        }
        match self.provider.call(request).block(BlockId::latest()).await {
            Ok(out) => Ok(Ok(out)),
            Err(e) => match revert_data(&e) {
                Some(data) => Ok(Err(data)),
                None => Err(self.redacted(&e)).with_context(|| format!("simulating a call to {to}")),
            },
        }
    }

    /// `eth_estimateGas` of `data` to `to`, from `from` when it is given, at
    /// the latest block: the gas, or the revert data when the node saw the
    /// call fail.
    pub async fn estimate(
        &self,
        from: Option<Address>,
        to: Address,
        data: &Bytes,
    ) -> Result<std::result::Result<u64, Bytes>> {
        self.estimate_at(from, to, data, BlockId::latest()).await
    }

    /// `eth_estimateGas` of `data` to `to`, from `from` when it is given, on
    /// the state of the block `block`: the gas, or the revert data when the
    /// node saw the call fail.
    pub async fn estimate_at(
        &self,
        from: Option<Address>,
        to: Address,
        data: &Bytes,
        block: BlockId,
    ) -> Result<std::result::Result<u64, Bytes>> {
        match self.estimate_raw(from, to, data, block).await {
            Ok(gas) => Ok(Ok(gas)),
            Err(e) => match revert_data(&e) {
                Some(data) => Ok(Err(data)),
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
                Some(data) => Ok(Estimated::Failed(data)),
                None if refused(&e) => Ok(Estimated::Refused(format!("{:#}", self.redacted(&e)))),
                None => Err(self.redacted(&e)).with_context(|| format!("estimating the gas of a call to {to}")),
            },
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
    /// chain without one of the views answers it with a revert or an error
    /// answer: that value is then not given. An error with no answer of the
    /// node (the connection, the time limit, an HTTP status) is an error.
    pub async fn transaction_gas(&self, head: &Head) -> Result<u64> {
        let block = BlockId::number(head.number);
        let per_transaction = self.optional_view(ARB_GAS_INFO, IArbGasInfo::getMaxTxGasLimitCall {}, block).await?;
        let per_block =
            self.optional_view(ARB_GAS_INFO, IArbGasInfo::getGasAccountingParamsCall {}, block).await?.map(|r| r._2);
        Ok(least_gas(head.gas_limit, [per_transaction, per_block]))
    }

    /// Calls the view `call` of the contract at `to` at the block `block`:
    /// what it returns, or `None` when the answer does not decode as what
    /// it returns (no contract answers with no data), when the call
    /// reverts, or when the node answers with an error. An error with no
    /// answer of the node is an error.
    async fn optional_view<C: SolCall>(&self, to: Address, call: C, block: BlockId) -> Result<Option<C::Return>> {
        let request = TransactionRequest::default().with_to(to).with_input(call.abi_encode());
        match self.provider.call(request).block(block).await {
            Ok(out) => Ok(C::abi_decode_returns(&out).ok()),
            Err(e) if e.as_error_resp().is_some() => Ok(None),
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
    /// range that the node refuses is halved, down to one block.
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
                }
                Err(e) if refused(&e) && end > start => {
                    size = (end - start).div_ceil(2);
                }
                Err(e) => {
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
    /// one and it is not more than the fee. When the wait for the receipt
    /// fails after the node took the transaction, the error gives the
    /// transaction's hash.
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
            Sent::Pending { hash, why } => {
                Err(anyhow!("transaction {hash:#x} was sent, and its receipt is not known: {why}"))
            }
        }
    }

    /// Signs and sends a transaction as [`Chain::send`] does, and waits for
    /// its receipt for at most `wait` (no limit when `None`). An error before
    /// the node takes the transaction is an error. After that, the answer is
    /// [`Sent::Mined`] with the receipt, or [`Sent::Pending`] with the hash
    /// when no receipt came in the time or the wait failed: the transaction
    /// can still be mined, so the caller keeps the hash and looks for its
    /// receipt later.
    pub async fn send_waiting(
        &self,
        key: &PrivateKeySigner,
        to: Address,
        data: &Bytes,
        gas_limit: u64,
        max_fee: Option<u128>,
        wait: Option<Duration>,
    ) -> Result<Sent> {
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
        let raw = envelope.encoded_2718();
        let pending = self
            .provider
            .send_raw_transaction(&raw)
            .await
            .map_err(|e| self.redacted(&e))
            .context("sending the transaction")?;
        let hash = *pending.tx_hash();
        let receipt = match wait {
            Some(d) => match tokio::time::timeout(d, pending.get_receipt()).await {
                Ok(r) => r,
                Err(_) => return Ok(Sent::Pending { hash, why: format!("no receipt in {} seconds", d.as_secs()) }),
            },
            None => pending.get_receipt().await,
        };
        match receipt {
            Ok(r) => Ok(Sent::Mined(Box::new(r))),
            Err(e) => Ok(Sent::Pending { hash, why: format!("{:#}", self.redacted(&e)) }),
        }
    }
}

/// What became of a transaction that the node took.
#[derive(Debug)]
pub enum Sent {
    /// It was mined, with this receipt.
    Mined(Box<TransactionReceipt>),
    /// No receipt came in the time to wait, or the wait failed. The
    /// transaction can still be mined.
    Pending { hash: B256, why: String },
}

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

    #[test]
    fn quantities() {
        assert_eq!(quantity(&Value::String("0x2a".into())), Some(42));
        assert_eq!(quantity(&Value::String("42".into())), None);
    }
}
