//! Simulate, then send: the one way the step sender sends a transaction,
//! and the names of the errors that a call reverts with.

use alloy::primitives::{Address, B256, Bytes};
use alloy::rpc::types::TransactionReceipt;
use alloy::signers::local::PrivateKeySigner;
use alloy::sol_types::{Panic, Revert, SolError, SolInterface};
use anyhow::{Result, anyhow, bail};

use crate::abi::{IBundleJudgeV3, IFormEvaluator, IFormStore, IPools, ITallyFactory, ITallyJudge, IVerdictMemo};
use crate::chain::{CallFailure, Called, Chain};

/// How a command may send. It has no `Debug`, so that no format of it can
/// show the key.
#[derive(Default)]
pub struct Sending {
    /// Send after the simulation (`--send`).
    pub send: bool,
    /// The key from `--key-file`, read one time.
    pub key: Option<PrivateKeySigner>,
    /// The address for the simulation without a key (`--from`).
    pub from: Option<Address>,
    /// `--gas-limit`, in place of the node's estimate.
    pub gas_limit: Option<u64>,
    /// `--gas-headroom`: gas added to the node's estimate. It has no
    /// default.
    pub gas_headroom: Option<u64>,
    /// `--max-fee-per-gas`, in place of the node's gas price.
    pub max_fee: Option<u128>,
}

impl Sending {
    /// The address that the simulation uses: the key's, else `--from`.
    pub fn sender(&self) -> Option<Address> {
        self.key.as_ref().map(PrivateKeySigner::address).or(self.from)
    }

    /// Checks the flags: `--send` requires a key file, `--from`, when it is
    /// given with a key file, must be the key's address, and `--gas-limit`
    /// and `--gas-headroom` do not go together.
    pub fn check(&self) -> Result<()> {
        if self.send && self.key.is_none() {
            bail!("--send requires --key-file");
        }
        if self.key.as_ref().zip(self.from).is_some_and(|(k, f)| k.address() != f) {
            bail!("--from is not the address of the key in --key-file");
        }
        if self.gas_limit.is_some() && self.gas_headroom.is_some() {
            bail!("give --gas-limit or --gas-headroom, not both");
        }
        Ok(())
    }

    /// The gas cap that sizes a transaction (the largest estimate that a
    /// size may have), from `transaction_gas`, the most gas that one
    /// transaction may use at the latest block, as read from the chain
    /// ([`crate::chain::Chain::transaction_gas`]): that gas; with
    /// `--gas-headroom h`, that gas less `h`, so that the estimate plus `h`
    /// is within it; with `--gas-limit l`, `l` when it is less, so that the
    /// estimate is within the limit that is sent. The whole of that gas is
    /// the target: the sender adds no share of its own.
    pub fn sizing_cap(&self, transaction_gas: u64) -> Result<u64> {
        match (self.gas_limit, self.gas_headroom) {
            (Some(l), _) => Ok(l.min(transaction_gas)),
            (None, Some(h)) => transaction_gas.checked_sub(h).filter(|c| *c > 0).ok_or_else(|| {
                anyhow!(
                    "--gas-headroom {h} is not less than {transaction_gas}, the most gas of one transaction at the latest block, as read from the chain"
                )
            }),
            (None, None) => Ok(transaction_gas),
        }
    }

    /// The gas limit of a transaction whose estimate is `estimate`:
    /// `--gas-limit` when it is given; else the estimate plus
    /// `--gas-headroom`; else the estimate.
    pub fn limit(&self, estimate: u64) -> Result<u64> {
        match (self.gas_limit, self.gas_headroom) {
            (Some(l), _) => Ok(l),
            (None, Some(h)) => estimate
                .checked_add(h)
                .ok_or_else(|| anyhow!("the gas estimate {estimate} plus --gas-headroom {h} is more than 64 bits")),
            (None, None) => Ok(estimate),
        }
    }
}

/// What happened to a transaction.
#[derive(Debug)]
pub enum Outcome {
    /// It was simulated with this gas, and not sent.
    Simulated { gas: u64, returned: Bytes },
    /// It was sent and mined.
    Sent { gas: u64, receipt: Box<TransactionReceipt> },
}

/// Simulates a call of `data` to `to` from the sender, and, with `--send`,
/// sends it. `gas` is an estimate made already (by sizing); without it the
/// node estimates the call. The gas limit is [`Sending::limit`] of the
/// estimate, or `--gas-limit`. A revert in the simulation or in the mined
/// transaction is an error that names the contract's error.
pub async fn run(chain: &Chain, sending: &Sending, to: Address, data: Bytes, gas: Option<u64>) -> Result<Outcome> {
    run_checked(chain, sending, to, data, gas, |_| Ok(())).await
}

/// [`run`], with `check` called on the data that the simulation returns,
/// before the gas estimate and before any send. When `check` gives an error,
/// nothing is sent, in a dry run and with `--send` alike.
pub async fn run_checked(
    chain: &Chain,
    sending: &Sending,
    to: Address,
    data: Bytes,
    gas: Option<u64>,
    check: impl FnOnce(&Bytes) -> Result<()>,
) -> Result<Outcome> {
    run_explained(chain, sending, to, data, gas, check, |_| None).await
}

/// [`run_checked`], with `explain` called on the revert data of a
/// simulation that reverts. The words that it gives, when it gives any,
/// follow the name of the error in the error's text. Nothing is sent after
/// a simulation that reverts.
pub async fn run_explained(
    chain: &Chain,
    sending: &Sending,
    to: Address,
    data: Bytes,
    gas: Option<u64>,
    check: impl FnOnce(&Bytes) -> Result<()>,
    explain: impl FnOnce(&Bytes) -> Option<String>,
) -> Result<Outcome> {
    let from = sending.sender();
    let returned = match chain.simulate(from, to, &data).await? {
        Ok(out) => out,
        Err(failure) => match explain(&failure.revert) {
            Some(more) => bail!("the simulation reverts: {}. {more}", describe_failure(&failure)),
            None => bail!("the simulation reverts: {}", describe_failure(&failure)),
        },
    };
    check(&returned)?;
    let gas = match (sending.gas_limit, gas) {
        (Some(l), _) => l,
        (None, Some(g)) => sending.limit(g)?,
        (None, None) => match chain.estimate(from, to, &data).await? {
            Ok(g) => sending.limit(g)?,
            Err(failure) => bail!("the gas estimate reverts: {}", describe_failure(&failure)),
        },
    };
    if !sending.send {
        return Ok(Outcome::Simulated { gas, returned });
    }
    let key = sending.key.as_ref().ok_or_else(|| anyhow!("--send requires --key-file"))?;
    let receipt = chain.send(key, to, &data, gas, sending.max_fee).await?;
    if !receipt.status() {
        let again = if receipt.gas_used >= gas { None } else { chain.simulate(from, to, &data).await.ok() };
        return Err(MinedRevert::new(receipt.transaction_hash, gas, receipt.gas_used, again.as_ref()).into());
    }
    Ok(Outcome::Sent { gas, receipt: Box::new(receipt) })
}

/// The error of a transaction that was mined and reverted: its hash, its
/// gas limit and the gas that it used. Its text is that of [`reverted`].
/// A caller finds it in an error with `downcast_ref`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MinedRevert {
    pub hash: B256,
    pub gas_limit: u64,
    pub gas_used: u64,
    text: String,
}

impl MinedRevert {
    /// The error of the mined transaction `hash` that reverted with
    /// `gas_used` of its `gas_limit`; `again` is as for [`reverted`].
    pub fn new(hash: B256, gas_limit: u64, gas_used: u64, again: Option<&Called>) -> MinedRevert {
        MinedRevert { hash, gas_limit, gas_used, text: reverted(hash, gas_limit, gas_used, again) }
    }

    /// Whether the transaction ran out of gas: it used all of its gas
    /// limit.
    pub fn out_of_gas(&self) -> bool {
        self.gas_used >= self.gas_limit
    }
}

impl std::fmt::Display for MinedRevert {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.text)
    }
}

impl std::error::Error for MinedRevert {}

/// What happened to a mined transaction that reverted: it ran out of gas at
/// its gas limit (it used all of it), or it reverted with gas left, and then
/// what the call gives when it is simulated again (`again`). A reverted
/// transaction changes no state, so the text states that sending again is
/// safe.
pub fn reverted(hash: B256, gas_limit: u64, gas_used: u64, again: Option<&Called>) -> String {
    let what = if gas_used >= gas_limit {
        format!("it ran out of gas at its gas limit {gas_limit} (gas used {gas_used})")
    } else {
        let now = match again {
            Some(Err(failure)) => {
                format!("simulated again at the latest block, the call reverts: {}", describe_failure(failure))
            }
            Some(Ok(_)) => "simulated again at the latest block, the call passes: the state that made it revert changed after the block".to_string(),
            None => "the revert data is not known".to_string(),
        };
        format!(
            "it reverted with gas used {gas_used} of its gas limit {gas_limit}, so it did not run out of gas; {now}"
        )
    };
    format!(
        "transaction {hash:#x} was mined and reverted: {what}. A reverted transaction changes nothing on the chain, so sending again is safe"
    )
}

/// The cause of a failed call: the error in its revert data ([`describe`]),
/// or, when it has no revert data, the node's message.
pub fn describe_failure(failure: &CallFailure) -> String {
    if failure.revert.is_empty() {
        return format!("no revert data; the node's message: {}", failure.message);
    }
    describe(&failure.revert)
}

/// The name and the values of the error in revert data, or its bytes in
/// hex when no known error has its selector.
pub fn describe(data: &[u8]) -> String {
    if data.is_empty() {
        return "no revert data (for example, out of gas)".to_string();
    }
    if let Ok(e) = IBundleJudgeV3::IBundleJudgeV3Errors::abi_decode(data) {
        if let IBundleJudgeV3::IBundleJudgeV3Errors::EvaluatorFailed(f) = &e {
            return format!("EvaluatorFailed, and the form evaluator's revert: {}", describe(&f.data));
        }
        return format!("{e:?}");
    }
    if let Ok(e) = IFormEvaluator::IFormEvaluatorErrors::abi_decode(data) {
        return format!("{e:?}");
    }
    if let Ok(e) = IFormStore::IFormStoreErrors::abi_decode(data) {
        if let IFormStore::IFormStoreErrors::Refused(r) = &e {
            let name = form::Code::from_number(r.code).map_or("an unknown code", form::Code::name);
            return format!("Refused: {name} (code {}) at {}", r.code, r.at);
        }
        return format!("{e:?}");
    }
    if let Ok(e) = IPools::IPoolsErrors::abi_decode(data) {
        return format!("{e:?}");
    }
    // The errors that only a tally copy, the tally factory or a verdict
    // memo give. An error with the selector of an error of `IBundleJudgeV3`
    // has its name above.
    if let Ok(e) = ITallyJudge::ITallyJudgeErrors::abi_decode(data) {
        return format!("{e:?}");
    }
    if let Ok(e) = ITallyFactory::ITallyFactoryErrors::abi_decode(data) {
        return format!("{e:?}");
    }
    if let Ok(e) = IVerdictMemo::IVerdictMemoErrors::abi_decode(data) {
        return format!("{e:?}");
    }
    if let Ok(r) = Revert::abi_decode(data) {
        return format!("Error({:?})", r.reason);
    }
    if let Ok(p) = Panic::abi_decode(data) {
        return format!("Panic({})", p.code);
    }
    format!("0x{}", form::hex(data))
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloy::primitives::U256;

    #[test]
    fn tally_errors_have_names() {
        let d = ITallyJudge::NotACopy {}.abi_encode();
        assert!(describe(&d).contains("NotACopy"));
        let d = ITallyJudge::NoSuchEntry { index: U256::from(7) }.abi_encode();
        assert!(describe(&d).contains("NoSuchEntry"));
        let d = ITallyFactory::BadArgs { code: 2 }.abi_encode();
        assert!(describe(&d).contains("BadArgs"));
        // A memo's KeyRunning, inside the copy's EvaluatorFailed, has its
        // name.
        let inner = IVerdictMemo::KeyRunning { key: alloy::primitives::B256::repeat_byte(2) }.abi_encode();
        let d = ITallyJudge::EvaluatorFailed { data: inner.into() }.abi_encode();
        let s = describe(&d);
        assert!(s.contains("EvaluatorFailed") && s.contains("KeyRunning"), "{s}");
    }

    #[test]
    fn known_errors_have_names() {
        let d = IBundleJudgeV3::ChunkMismatch { cursor: U256::from(3) }.abi_encode();
        assert!(describe(&d).contains("ChunkMismatch"));
        let inner = IFormEvaluator::UnknownKey { key: alloy::primitives::B256::repeat_byte(1) }.abi_encode();
        let d = IBundleJudgeV3::EvaluatorFailed { data: inner.into() }.abi_encode();
        let s = describe(&d);
        assert!(s.contains("EvaluatorFailed") && s.contains("UnknownKey"), "{s}");
        let d = IFormStore::Refused { code: 4, at: U256::from(1) }.abi_encode();
        assert_eq!(describe(&d), "Refused: not live (code 4) at 1");
        let d = IPools::TooLate { until: 9 }.abi_encode();
        assert!(describe(&d).contains("TooLate"));
        assert_eq!(describe(&[]), "no revert data (for example, out of gas)");
        assert_eq!(describe(&[1, 2]), "0x0102");
    }

    #[test]
    fn send_requires_a_key() {
        let s = Sending { send: true, ..Sending::default() };
        assert!(s.check().is_err());
        let s = Sending { from: Some(Address::repeat_byte(1)), ..Sending::default() };
        assert!(s.check().is_ok());
        assert_eq!(s.sender(), Some(Address::repeat_byte(1)));
        let s = Sending { gas_limit: Some(1), gas_headroom: Some(1), ..Sending::default() };
        assert!(s.check().is_err());
    }

    #[test]
    fn gas_limits_and_sizing_caps() {
        // No flag: the step is sized under the block's gas limit, and the
        // gas limit is the estimate.
        let s = Sending::default();
        assert_eq!(s.sizing_cap(32_000_000).unwrap(), 32_000_000);
        assert_eq!(s.limit(1_000_000).unwrap(), 1_000_000);
        // --gas-headroom: sized under the block's gas limit less the
        // headroom, and sent with the estimate plus the headroom, which is
        // then within the block's gas limit.
        let s = Sending { gas_headroom: Some(2_000_000), ..Sending::default() };
        let cap = s.sizing_cap(32_000_000).unwrap();
        assert_eq!(cap, 30_000_000);
        assert_eq!(s.limit(cap).unwrap(), 32_000_000);
        assert_eq!(s.limit(1_000_000).unwrap(), 3_000_000);
        assert!(s.sizing_cap(2_000_000).is_err());
        assert!(s.sizing_cap(1_000_000).is_err());
        assert!(s.limit(u64::MAX).is_err());
        // --gas-limit: sized under that limit when it is less than the
        // block's, and sent with that limit.
        let s = Sending { gas_limit: Some(5_000_000), ..Sending::default() };
        assert_eq!(s.sizing_cap(32_000_000).unwrap(), 5_000_000);
        assert_eq!(s.sizing_cap(4_000_000).unwrap(), 4_000_000);
        assert_eq!(s.limit(1_000_000).unwrap(), 5_000_000);
    }

    /// A stand-in node that takes a transaction and gives a receipt of a
    /// revert that used `gas_used` gas.
    fn reverting_node(gas_used: u64) -> crate::mock::Node {
        use crate::mock::{hex, no_method, quantity};
        crate::mock::Node::start(move |method, _| match method {
            "eth_chainId" => Ok(quantity(1)),
            "eth_call" => Ok(hex(&[])),
            "eth_getTransactionCount" | "eth_blockNumber" => Ok(quantity(1)),
            "eth_gasPrice" | "eth_maxPriorityFeePerGas" => Ok(quantity(1)),
            "eth_sendRawTransaction" => Ok(hex(&[0xab; 32])),
            "eth_getTransactionReceipt" => Ok(serde_json::json!({
                "type": "0x2",
                "status": "0x0",
                "cumulativeGasUsed": quantity(gas_used),
                "logs": [],
                "logsBloom": hex(&[0u8; 256]),
                "transactionHash": hex(&[0xab; 32]),
                "transactionIndex": "0x0",
                "blockHash": hex(&[0xcd; 32]),
                "blockNumber": "0x1",
                "gasUsed": quantity(gas_used),
                "effectiveGasPrice": "0x1",
                "from": hex(&[0x11; 20]),
                "to": hex(&[0x22; 20]),
                "contractAddress": null,
            })),
            m => Err(no_method(m)),
        })
    }

    #[test]
    fn a_mined_revert_is_an_error_that_gives_its_gas() {
        let key = PrivateKeySigner::from_bytes(&B256::repeat_byte(0x42)).unwrap();
        let s = Sending { send: true, key: Some(key), ..Sending::default() };
        for (used, out_of_gas) in [(90_000, true), (40_000, false)] {
            let node = reverting_node(used);
            let e = crate::chain::block_on(async {
                let chain = crate::chain::connect(&node.url).await?;
                run(&chain, &s, Address::repeat_byte(0x22), Bytes::from(vec![1, 2, 3, 4]), Some(90_000)).await
            })
            .unwrap_err();
            let m = e.downcast_ref::<MinedRevert>().expect("a mined revert");
            assert_eq!((m.gas_limit, m.gas_used, m.out_of_gas()), (90_000, used, out_of_gas));
            assert_eq!(m.hash, B256::repeat_byte(0xab));
            // Out of gas, the call is not simulated again; with gas left, it
            // is, and the stand-in node's simulation passes.
            let again: Called = Ok(Bytes::new());
            let want = reverted(m.hash, 90_000, used, (!out_of_gas).then_some(&again));
            assert_eq!(e.to_string(), want);
        }
    }

    /// A simulation or an estimate that fails with no revert data: the error
    /// gives the node's message.
    #[test]
    fn a_failure_with_no_revert_data_gives_the_message_of_the_node() {
        for (fails, what) in [("eth_call", "the simulation"), ("eth_estimateGas", "the gas estimate")] {
            let node = crate::mock::Node::start(move |method, _| match method {
                "eth_chainId" => Ok(crate::mock::quantity(1)),
                m if m == fails => Err((-32000, "invalid opcode: INVALID".to_string(), None)),
                "eth_call" => Ok(crate::mock::hex(&[])),
                m => Err(crate::mock::no_method(m)),
            });
            let e = crate::chain::block_on(async {
                let chain = crate::chain::connect(&node.url).await?;
                run(&chain, &Sending::default(), Address::repeat_byte(0x22), Bytes::from(vec![1, 2, 3, 4]), None).await
            })
            .unwrap_err();
            assert_eq!(
                e.to_string(),
                format!(
                    "{what} reverts: no revert data; the node's message: server returned an error response: error code -32000: invalid opcode: INVALID"
                )
            );
        }
    }

    /// A simulation or an estimate that fails with revert data and a message
    /// that does not name a revert: the error gives the revert data.
    #[test]
    fn a_failure_with_revert_data_gives_it_whatever_the_message_of_the_node() {
        for (fails, what) in [("eth_call", "the simulation"), ("eth_estimateGas", "the gas estimate")] {
            let node = crate::mock::Node::start(move |method, _| match method {
                "eth_chainId" => Ok(crate::mock::quantity(1)),
                m if m == fails => Err((3, "execution error".to_string(), Some("0x1234".to_string()))),
                "eth_call" => Ok(crate::mock::hex(&[])),
                m => Err(crate::mock::no_method(m)),
            });
            let e = crate::chain::block_on(async {
                let chain = crate::chain::connect(&node.url).await?;
                run(&chain, &Sending::default(), Address::repeat_byte(0x22), Bytes::from(vec![1, 2, 3, 4]), None).await
            })
            .unwrap_err();
            assert_eq!(e.to_string(), format!("{what} reverts: 0x1234"));
        }
    }

    #[test]
    fn a_mined_revert_says_what_happened() {
        let h = B256::repeat_byte(0xab);
        let s = reverted(h, 900_000, 900_000, None);
        assert!(s.contains("ran out of gas at its gas limit 900000"), "{s}");
        assert!(s.contains("sending again is safe"), "{s}");
        assert!(s.contains(&format!("{h:#x}")), "{s}");
        let failure =
            |revert: Vec<u8>| CallFailure { revert: revert.into(), message: "error code 3: failed".to_string() };
        let again: Called = Err(failure(IBundleJudgeV3::WrongPhase { now_: 3 }.abi_encode()));
        let s = reverted(h, 900_000, 40_000, Some(&again));
        assert!(s.contains("did not run out of gas") && s.contains("WrongPhase"), "{s}");
        assert!(!s.contains("failed"), "{s}");
        // With no revert data, the node's message.
        let s = reverted(h, 900_000, 40_000, Some(&Err(failure(vec![]))));
        assert!(
            s.contains("the call reverts: no revert data; the node's message: error code 3: failed. A reverted"),
            "{s}"
        );
        assert!(s.contains("sending again is safe"), "{s}");
        let s = reverted(h, 900_000, 40_000, None);
        assert!(s.contains("not known") && s.contains("sending again is safe"), "{s}");
    }
}
