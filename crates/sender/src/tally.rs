//! A copy of the tally judge (`STEPS.md`, section 13): how the step sender
//! finds a copy, checks it before every send, reads its parts, makes its
//! presented list, selects the route of its run, sizes its read calls,
//! names the parent pools of its settling call, and calculates the payments
//! of a call.
//!
//! The bytes (packed parts, argument bytes, rule sets, presented lists, memo
//! keys, the call plan) come from the crate `tally`. This module reads the
//! chain and decides; the binary `rules` prints and sends.

use std::collections::{BTreeMap, BTreeSet};

use alloy::eips::BlockId;
use alloy::primitives::{Address, B256, Bytes, U256, keccak256};
use alloy::sol_types::{SolCall, SolEvent};
use anyhow::{Result, anyhow, bail};
use form::{Key, Stored};

use ::tally::{GasTable, MeasuredCalls, Mode, RuleSet};

use crate::abi::{
    self, IBundleJudgeV3, IFormEvaluator, ITallyFactory, ITallyJudge, IVerdictMemo, Parent, Part, Record, TallyProgress,
};
use crate::chain::Chain;
use crate::config::FilePart;
use crate::instance::{Range, Reference, run_reference, to_usize};
use crate::pools::{ParentPool, is_parent, window_open};

/// The bytes of the minimal proxy at the start of a copy's code.
const PROXY_LEN: usize = ::tally::COPY_CODE_LEN - ::tally::ARGS_LEN;

/// `EndCause.Stuck`, `Unruled` and `Unmapped` (`abi::END_CAUSES`).
pub const CAUSE_STUCK: u8 = 5;
pub const CAUSE_UNRULED: u8 = 6;
pub const CAUSE_UNMAPPED: u8 = 7;

/// How the step sender found that an address is a copy of a tally factory
/// (`STEPS.md`, section 13.11). It never finds a copy from its code alone.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Found {
    /// The CREATE2 address of the argument bytes at that address, for the
    /// factory and its implementation, is that address.
    Address,
    /// A `Created` event of the factory in the block range names that
    /// address.
    Created,
}

/// A copy, read at one block with the checks of `STEPS.md` section 13.11.
#[derive(Clone, Debug)]
pub struct TallyCopy {
    pub address: Address,
    pub factory: Address,
    /// The factory's `implementation()`.
    pub implementation: Address,
    pub found: Found,
    /// The 285 argument bytes: the code after the proxy.
    pub args_bytes: Vec<u8>,
    pub args: ::tally::Args,
    /// `argsHash()`, which equals the keccak256 of `args_bytes`.
    pub args_hash: B256,
    /// The rule set of the arguments, read from its code.
    pub rule_set: RuleSet,
    /// Whether the code at the rule set's evaluator, read at the block of
    /// the copy, is an EIP-7702 delegation designator ([`is_delegated`]).
    /// A read of the copy does not fail on it: the delegation check
    /// ([`check_evaluator_not_delegated`]) is made only before a send of
    /// `settle` or `step` (`STEPS.md`, section 13.11, check 5).
    pub evaluator_delegated: bool,
    /// `memo()`, which equals the factory's `memoOf` of the rule set's
    /// evaluator and code hash.
    pub memo: Address,
    pub progress: TallyProgress,
    /// `firstStepFound()`, read at the block of `progress`: whether the
    /// first step call checked the memo and found a record of the key of
    /// the presented list (`STEPS.md`, section 13.8).
    pub first_step_found: bool,
    pub phase: u8,
    pub token: Address,
    /// `fundBalance()`: all the tokens of the step fund.
    pub fund_balance: U256,
    pub verdict: U256,
    pub reasons: B256,
    pub fee_to: Address,
    pub snapshot_hash: B256,
}

impl TallyCopy {
    /// The rule set's address.
    pub fn rule_set_address(&self) -> Address {
        Address::from(self.args.rule_set)
    }

    /// The rule set's evaluator.
    pub fn evaluator(&self) -> Address {
        Address::from(self.rule_set.evaluator)
    }

    /// The `content` of the arguments: the content of every parent pool.
    pub fn content(&self) -> B256 {
        B256::from(self.args.content)
    }

    /// The price of one gas, times 10^18.
    pub fn price(&self) -> U256 {
        U256::from_be_bytes(self.args.price_per_gas.0)
    }

    /// The gas table of the arguments.
    pub fn gas(&self) -> &GasTable {
        &self.args.gas
    }

    /// Whether `begin` has run: the route is `Steps`, or the run is `Begun`
    /// or `Running`.
    pub fn begun(&self) -> bool {
        self.progress.route == abi::TALLY_ROUTE_STEPS
            || self.progress.run == abi::RUN_BEGUN
            || self.progress.run == abi::RUN_RUNNING
    }

    /// Whether a run by `evaluate` pays `MemoHit` and `MemoCheck` when the
    /// memo has a record of the list's key (`recorded`): before `begin` has
    /// run, always; once it has run, only when the first step call found a
    /// record, which `firstStepFound()` gives (`STEPS.md`, section 13.10).
    pub fn evaluate_pays_memo_hit(&self, recorded: bool) -> bool {
        recorded && (!self.begun() || self.first_step_found)
    }
}

// ------------------------------------------------------------------ finding and checking

/// The factory's `implementation()` at the block `block`. An error when no
/// contract is at `factory`.
pub async fn implementation_of(chain: &Chain, factory: Address, block: BlockId) -> Result<Address> {
    if chain.code_at(factory, block).await?.is_empty() {
        bail!("no contract is at the tally factory {factory}");
    }
    chain.view_at(factory, ITallyFactory::implementationCall {}, block).await
}

/// Whether `code`, the code at `address`, has the length of a copy's code,
/// and the CREATE2 address of the argument bytes in it, for `factory` and
/// `implementation`, is `address` (`STEPS.md`, section 13.5). This finds a
/// copy by its address, not by its code: other code of 330 bytes gives
/// another address.
pub fn is_copy_address(factory: Address, implementation: Address, address: Address, code: &[u8]) -> bool {
    code.len() == ::tally::COPY_CODE_LEN
        && Address::from(::tally::copy_address(&factory.into_array(), &implementation.into_array(), &code[PROXY_LEN..]))
            == address
}

/// Why an address is not a copy of the address given as the tally factory.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NotFound {
    /// No contract is at the address of the factory.
    NoFactory,
    /// The call `implementation()` at the address of the factory reverts,
    /// or its return data is not an address.
    NoImplementation,
    /// The CREATE2 address of the argument bytes is another address, and no
    /// `Created` event of the factory in the block range names the address.
    NotACopy,
}

/// The factory's `implementation()` at the block `block`, or why the
/// address `factory` gives none: no contract is at it, or the call reverts
/// or does not return an address. An error of the node or of the
/// connection is an error, so a failed read never counts as "not a copy".
pub async fn implementation_if_factory(
    chain: &Chain,
    factory: Address,
    block: BlockId,
) -> Result<std::result::Result<Address, NotFound>> {
    if chain.code_at(factory, block).await?.is_empty() {
        return Ok(Err(NotFound::NoFactory));
    }
    let called = chain.call_at(factory, ITallyFactory::implementationCall {}.abi_encode(), block).await?;
    Ok(called
        .ok()
        .and_then(|out| ITallyFactory::implementationCall::abi_decode_returns(&out).ok())
        .ok_or(NotFound::NoImplementation))
}

/// Whether `address` is a copy of the tally factory at `factory`, at the
/// block `block`: by the CREATE2 address of its argument bytes
/// ([`is_copy_address`]), else by a `Created` event of the factory in
/// `range` whose `copy` is `address`. When it is neither, or when the
/// address `factory` holds no contract or gives no `implementation()`, the
/// address is not a copy of that factory ([`NotFound`]), and the command
/// reads it as a `BundleJudgeV3` (`STEPS.md`, section 13.12).
pub async fn find(
    chain: &Chain,
    factory: Address,
    address: Address,
    block: BlockId,
    range: Range,
) -> Result<std::result::Result<Found, NotFound>> {
    let implementation = match implementation_if_factory(chain, factory, block).await? {
        Ok(implementation) => implementation,
        Err(why) => return Ok(Err(why)),
    };
    let code = chain.code_at(address, block).await?;
    if is_copy_address(factory, implementation, address, &code) {
        return Ok(Ok(Found::Address));
    }
    let logs = chain
        .logs(
            factory,
            ITallyFactory::Created::SIGNATURE_HASH,
            Some(address.into_word()),
            range.from,
            range.to,
            range.window,
        )
        .await?;
    Ok(if logs.is_empty() { Err(NotFound::NotACopy) } else { Ok(Found::Created) })
}

/// Check 1 of `STEPS.md` section 13.11: `code`, the code at `address`, has
/// 330 bytes, and its first 45 bytes are the proxy to `implementation`.
pub fn check_code(address: Address, implementation: Address, code: &[u8]) -> Result<()> {
    if code.len() != ::tally::COPY_CODE_LEN {
        bail!(
            "the code at {address} has {}, not the {} bytes of the code of a copy; nothing is run or sent",
            crate::counted(code.len(), "byte", "bytes"),
            ::tally::COPY_CODE_LEN
        );
    }
    let want = ::tally::copy_code(&implementation.into_array(), &code[PROXY_LEN..]);
    if want[..PROXY_LEN] != code[..PROXY_LEN] {
        bail!(
            "the first {PROXY_LEN} bytes of the code at {address} are not the proxy to the implementation {implementation} of the factory; nothing is run or sent"
        );
    }
    Ok(())
}

/// Check 2: the keccak256 of the argument bytes `args` at `address` is
/// `given`, the copy's `argsHash()`.
pub fn check_args_hash(address: Address, args: &[u8], given: B256) -> Result<()> {
    let have = keccak256(args);
    if have != given {
        bail!(
            "the argument bytes at {address} have the keccak256 {have:#x}, and argsHash() at {address} gives {given:#x}; nothing is run or sent"
        );
    }
    Ok(())
}

/// Check 3: `at`, the factory's `addressOf` of the argument bytes, is
/// `address`.
pub fn check_address_of(address: Address, factory: Address, at: Address) -> Result<()> {
    if at != address {
        bail!(
            "the factory {factory} gives addressOf(args) = {at} for the argument bytes at {address}: {address} is not that factory's copy of its arguments; nothing is run or sent"
        );
    }
    Ok(())
}

/// Check 5, first half: the keccak256 of `code`, the code at the rule set's
/// evaluator, is the rule set's `evaluatorCodeHash`.
pub fn check_evaluator_code(address: Address, rs: &RuleSet, code: &[u8]) -> Result<()> {
    let have = keccak256(code);
    let want = B256::from(rs.evaluator_code_hash);
    if have != want {
        bail!(
            "the code at the evaluator {} ({}) has the keccak256 {have:#x}, and the rule set of the copy {address} gives the evaluatorCodeHash {want:#x}: each run of the copy reverts WrongEvaluatorCode; nothing is run or sent",
            Address::from(rs.evaluator),
            crate::counted(code.len(), "byte", "bytes")
        );
    }
    Ok(())
}

/// Whether `code` is an EIP-7702 delegation designator: 23 bytes whose
/// first 3 bytes are `0xef0100`, the test that the copy makes (`STEPS.md`,
/// section 13.7).
pub fn is_delegated(code: &[u8]) -> bool {
    code.len() == 23 && code[..3] == [0xef, 0x01, 0x00]
}

/// The delegation check of check 5 of `STEPS.md` section 13.11, made only
/// before a send of `settle` or `step`: the evaluator's code, read with the
/// copy, is not delegated ([`is_delegated`]). Each `settle` and each `step`
/// of a copy whose evaluator's code is delegated reverts
/// `EvaluatorDelegated`.
pub fn check_evaluator_not_delegated(copy: &TallyCopy) -> Result<()> {
    if copy.evaluator_delegated {
        bail!(
            "the evaluator {} of the copy {}: its code is an EIP-7702 delegation designator (23 bytes that start 0xef0100): each settle and each step of the copy reverts EvaluatorDelegated; nothing is run or sent",
            copy.evaluator(),
            copy.address
        );
    }
    Ok(())
}

/// Check 5, second half: `memo`, the copy's `memo()`, is `memo_of`, the
/// factory's `memoOf(evaluator, evaluatorCodeHash)`.
pub fn check_memo(address: Address, memo: Address, memo_of: Address) -> Result<()> {
    if memo != memo_of {
        bail!(
            "memo() at {address} gives {memo}, and the factory's memoOf of the evaluator and its code hash gives {memo_of}; nothing is run or sent"
        );
    }
    Ok(())
}

/// What checks 1 to 4 of `STEPS.md` section 13.11 read of a copy.
#[derive(Clone, Debug)]
pub struct CheckedCopy {
    /// The factory's `implementation()`.
    pub implementation: Address,
    /// The 285 argument bytes: the code after the proxy.
    pub args_bytes: Vec<u8>,
    pub args: ::tally::Args,
    /// `argsHash()`, which equals the keccak256 of `args_bytes`.
    pub args_hash: B256,
}

/// Checks 1 to 4 of `STEPS.md` section 13.11 of the copy at `address` of
/// the tally factory at `factory`, at the block `block`: the code of the
/// copy ([`check_code`]), its `argsHash()` ([`check_args_hash`]), the
/// factory's `addressOf` of its argument bytes ([`check_address_of`]), and
/// the factory's `isRuleSet` of its rule set. These are the only checks
/// before a send of `withdraw` or `withdrawForward`, which reads no rule
/// set and calls no evaluator and no memo. Any check that fails is an
/// error, and the caller runs and sends nothing.
pub async fn check_copy(chain: &Chain, factory: Address, address: Address, block: BlockId) -> Result<CheckedCopy> {
    let implementation = implementation_of(chain, factory, block).await?;
    let code = chain.code_at(address, block).await?;
    check_code(address, implementation, &code)?;
    let args_bytes = code[PROXY_LEN..].to_vec();
    let args_hash = chain.view_at(address, ITallyJudge::argsHashCall {}, block).await?;
    check_args_hash(address, &args_bytes, args_hash)?;
    let at =
        chain.view_at(factory, ITallyFactory::addressOfCall { args: Bytes::from(args_bytes.clone()) }, block).await?;
    check_address_of(address, factory, at)?;
    let args = ::tally::Args::decode(&args_bytes)
        .map_err(|e| anyhow!("the argument bytes at {address} do not decode: {e}; nothing is run or sent"))?;
    let rule_set_address = Address::from(args.rule_set);
    if !chain.view_at(factory, ITallyFactory::isRuleSetCall { ruleSet: rule_set_address }, block).await? {
        bail!(
            "the factory {factory} gives isRuleSet({rule_set_address}) = false for the rule set of the copy {address}; nothing is run or sent"
        );
    }
    Ok(CheckedCopy { implementation, args_bytes, args, args_hash })
}

/// Reads the copy at `address` of the tally factory at `factory` at the
/// block `block`, with the five checks of `STEPS.md` section 13.11 (checks
/// 1 to 4 by [`check_copy`]; the delegation check of check 5 is not made
/// here, see [`check_evaluator_not_delegated`]), the check of the rule
/// set's code, and its views. Any check that fails is an error, and the
/// caller runs and sends nothing. The command reads a copy with this
/// function before every send other than `withdraw` and `withdrawForward`.
pub async fn read_copy(
    chain: &Chain,
    factory: Address,
    address: Address,
    block: BlockId,
    found: Found,
) -> Result<TallyCopy> {
    let CheckedCopy { implementation, args_bytes, args, args_hash } =
        check_copy(chain, factory, address, block).await?;
    let rule_set_address = Address::from(args.rule_set);
    let rs_code = chain.code_at(rule_set_address, block).await?;
    let rule_set = RuleSet::from_code(&rs_code)
        .map_err(|e| anyhow!("the code at the rule set {rule_set_address} is not the code of a rule set: {e}"))?;
    let made_at = Address::from(::tally::rule_set_address(&factory.into_array(), &rs_code));
    if made_at != rule_set_address {
        bail!(
            "the code at the rule set {rule_set_address} gives the address {made_at} for the factory {factory}; nothing is run or sent"
        );
    }
    let evaluator = Address::from(rule_set.evaluator);
    let evaluator_code = chain.code_at(evaluator, block).await?;
    check_evaluator_code(address, &rule_set, &evaluator_code)?;
    let evaluator_delegated = is_delegated(&evaluator_code);
    let memo = chain.view_at(address, ITallyJudge::memoCall {}, block).await?;
    let code_hash = B256::from(rule_set.evaluator_code_hash);
    let memo_of = chain.view_at(factory, ITallyFactory::memoOfCall { evaluator, codeHash: code_hash }, block).await?;
    check_memo(address, memo, memo_of)?;
    Ok(TallyCopy {
        address,
        factory,
        implementation,
        found,
        args_hash,
        args,
        args_bytes,
        rule_set,
        evaluator_delegated,
        memo,
        progress: chain.view_at(address, ITallyJudge::progressCall {}, block).await?,
        first_step_found: chain.view_at(address, ITallyJudge::firstStepFoundCall {}, block).await?,
        phase: chain.view_at(address, IBundleJudgeV3::phaseCall {}, block).await?,
        token: chain.view_at(address, IBundleJudgeV3::tokenCall {}, block).await?,
        fund_balance: chain.view_at(address, IBundleJudgeV3::fundBalanceCall {}, block).await?,
        verdict: chain.view_at(address, IBundleJudgeV3::verdictCall {}, block).await?,
        reasons: chain.view_at(address, IBundleJudgeV3::reasonsCall {}, block).await?,
        fee_to: chain.view_at(address, IBundleJudgeV3::feeToCall {}, block).await?,
        snapshot_hash: chain.view_at(address, IBundleJudgeV3::snapshotHashCall {}, block).await?,
    })
}

/// Whether the run of the copy moved since `copy` was read: another step
/// count, run status or route in its `progress()` at the block `block`.
pub async fn progress_moved(chain: &Chain, copy: &TallyCopy, block: BlockId) -> Result<bool> {
    let now = chain.view_at(copy.address, ITallyJudge::progressCall {}, block).await?;
    let p = &copy.progress;
    Ok(now.steps != p.steps || now.run != p.run || now.route != p.route || now.frozen != p.frozen)
}

// ------------------------------------------------------------------ parts

/// The widths of a packed part of the copy: `idWidth`, then the widths of
/// the kind list and of the qualifier list (`STEPS.md`, section 13.6).
pub fn part_widths(copy: &TallyCopy) -> (u8, u8, u8) {
    let (k, q, _) = copy.rule_set.lengths();
    (copy.args.id_width, ::tally::width(k as u64), ::tally::width(q as u64))
}

/// `P`, the bytes of one packed part of the copy.
pub fn part_len_of(copy: &TallyCopy) -> usize {
    let (i, k, q) = part_widths(copy);
    ::tally::part_len(i, k, q)
}

/// `h_0` to `h_n` of the packed parts `bytes` of `part_len` bytes each,
/// with `h_n` equal to `after`: `h_i = keccak256(part_i ‖ h_(i+1))`
/// (`STEPS.md`, section 13.6). `after` is 0 for the whole list.
pub fn chain_hashes(bytes: &[u8], part_len: usize, after: B256) -> Result<Vec<B256>> {
    if part_len == 0 || !bytes.len().is_multiple_of(part_len) {
        bail!(
            "{} not a whole number of packed parts of {part_len} bytes",
            crate::counted(bytes.len(), "byte is", "bytes are")
        );
    }
    let n = bytes.len() / part_len;
    let mut h = vec![B256::ZERO; n + 1];
    h[n] = after;
    let mut buf = Vec::with_capacity(part_len + 32);
    for i in (0..n).rev() {
        buf.clear();
        buf.extend_from_slice(&bytes[i * part_len..(i + 1) * part_len]);
        buf.extend_from_slice(h[i + 1].as_slice());
        h[i] = keccak256(&buf);
    }
    Ok(h)
}

/// The packed parts that the tool has, from index 0, and their hash chain.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Packed {
    pub bytes: Vec<u8>,
    pub part_len: usize,
    /// `h_0` to `h_len`. `h_len` is 0 when the tool has the whole list,
    /// else the publish cursor's hash.
    pub hashes: Vec<B256>,
    /// Whether these are all the parts of the list.
    pub whole: bool,
}

impl Packed {
    /// The whole list: its head must be `parts_head`.
    pub fn whole(bytes: Vec<u8>, part_len: usize, parts_head: B256) -> Result<Packed> {
        let hashes = chain_hashes(&bytes, part_len, B256::ZERO)?;
        if hashes[0] != parts_head {
            bail!("the parts give the parts head {:#x}, and the copy's partsHead is {parts_head:#x}", hashes[0]);
        }
        Ok(Packed { bytes, part_len, hashes, whole: true })
    }

    /// The first parts of the list, followed by the hash `after`: the head
    /// of the chain must be `parts_head`.
    pub fn prefix(bytes: Vec<u8>, part_len: usize, after: B256, parts_head: B256) -> Result<Packed> {
        let hashes = chain_hashes(&bytes, part_len, after)?;
        if hashes[0] != parts_head {
            bail!(
                "the published parts and the publish cursor's hash give the parts head {:#x}, and the copy's partsHead is {parts_head:#x}",
                hashes[0]
            );
        }
        Ok(Packed { bytes, part_len, hashes, whole: false })
    }

    /// The number of parts.
    pub fn len(&self) -> usize {
        self.bytes.len() / self.part_len
    }

    /// Whether there is no part.
    pub fn is_empty(&self) -> bool {
        self.bytes.is_empty()
    }

    /// The packed parts from index `from` up to `to` (not included), and the
    /// tail `h_to`.
    pub fn chunk(&self, from: usize, to: usize) -> (Bytes, B256) {
        (Bytes::copy_from_slice(&self.bytes[from * self.part_len..to * self.part_len]), self.hashes[to])
    }
}

/// The packed bytes of the parts of a parts file (`STEPS.md`, section 4.2)
/// for the rule set `rs` and the widths `widths`: the places of each part's
/// words by the rule of section 13.6, with the place `K` or `Q` for a word
/// that has no place. A pool id that does not fit in `idWidth` bytes is
/// refused.
pub fn pack_parts(parts: &[Part], rs: &RuleSet, widths: (u8, u8, u8)) -> Result<Vec<u8>> {
    let (k, q, _) = rs.lengths();
    let k = u32::try_from(k).map_err(|_| anyhow!("the kind list of the rule set is too long"))?;
    let q = u32::try_from(q).map_err(|_| anyhow!("the qualifier list of the rule set is too long"))?;
    let packed: Vec<::tally::PackedPart> = parts
        .iter()
        .map(|p| ::tally::PackedPart {
            pools: p.pools.into_array(),
            id: eval::U256(p.id.to_be_bytes::<32>()),
            claim: p.claim.0,
            kind: ::tally::kind_place(&p.kind.0, &rs.maps.kind_words, k),
            qualifier: ::tally::qualifier_place(&p.qualifier.0, &rs.maps.qualifier_words, q),
        })
        .collect();
    ::tally::pack(&packed, widths.0, widths.1, widths.2).map_err(|e| anyhow!("the parts do not pack: {e}"))
}

/// The whole parts list of the copy from the parts of a parts file, and
/// `given`, the member `partsHead` of the file when it has one (`STEPS.md`,
/// section 13.12, the parts). A part that has the places `kindPlace` and
/// `qualifierPlace` is packed with those places; any other part is packed
/// with the places of its words by the rule of section 13.6. A place that
/// does not fit in its width, or a pool id that does not fit in `idWidth`
/// bytes, is refused. The packed list must give the copy's parts head.
/// `given` must be that head, or, when each part has the 32-byte words
/// `kind` and `qualifier`, the head of the hash chain of `BundleJudgeV3` of
/// the same parts with those words (section 4), which a parts file of
/// section 4.2 holds. When a part has the word `null`, `given` must be the
/// copy's parts head.
pub fn from_file(parts: &[FilePart], given: Option<B256>, copy: &TallyCopy) -> Result<Packed> {
    let rs = &copy.rule_set;
    let (k, q, _) = rs.lengths();
    let k = u32::try_from(k).map_err(|_| anyhow!("the kind list of the rule set is too long"))?;
    let q = u32::try_from(q).map_err(|_| anyhow!("the qualifier list of the rule set is too long"))?;
    let packed = parts
        .iter()
        .enumerate()
        .map(|(i, p)| {
            let (kind, qualifier) = match (p.places, p.kind, p.qualifier) {
                (Some(places), _, _) => places,
                (None, Some(kw), Some(qw)) => (
                    ::tally::kind_place(&kw.0, &rs.maps.kind_words, k),
                    ::tally::qualifier_place(&qw.0, &rs.maps.qualifier_words, q),
                ),
                (None, _, _) => bail!(
                    "parts[{i}] has the word null as its kind or qualifier and does not have both members kindPlace and qualifierPlace"
                ),
            };
            Ok(::tally::PackedPart {
                pools: p.pools.into_array(),
                id: eval::U256(p.id.to_be_bytes::<32>()),
                claim: p.claim.0,
                kind,
                qualifier,
            })
        })
        .collect::<Result<Vec<_>>>()?;
    let widths = part_widths(copy);
    let bytes =
        ::tally::pack(&packed, widths.0, widths.1, widths.2).map_err(|e| anyhow!("the parts do not pack: {e}"))?;
    let head = B256::from(copy.args.parts_head);
    let whole = Packed::whole(bytes, part_len_of(copy), head)
        .map_err(|e| anyhow!("the parts file does not give the parts of the copy {}: {e}", copy.address))?;
    if let Some(g) = given
        && g != head
    {
        match parts.iter().map(FilePart::words).collect::<Option<Vec<Part>>>() {
            Some(words) if g == crate::parts::head(&words) => {}
            Some(_) => bail!(
                "the partsHead {g:#x} of the parts file is not the parts head of the copy, and not the head of the hash chain of its parts of section 4"
            ),
            None => bail!(
                "the partsHead {g:#x} of the parts file is not the parts head {head:#x} of the copy: a part of the file has the word null as its kind or qualifier, so its partsHead must be the copy's"
            ),
        }
    }
    Ok(whole)
}

/// The parts file of the packed parts `packed` of the copy, as `rules
/// parts` writes it (`STEPS.md`, section 13.12): each part with the members
/// `pools`, `id` and `claim` of section 4.2, the words `kind` and
/// `qualifier`, and its places `kindPlace` and `qualifierPlace`. `kind` is
/// `kindWords[k]` when `k` is less than `min(KW, K)`, else `null`.
/// `qualifier` is 0 when `q` is 0, `qualifierWords[q]` when `q` is from 1
/// to `min(QW, Q) − 1`, else `null`. When `packed` is the whole list, the
/// file also has `partsHead`, the copy's parts head.
pub fn parts_file(copy: &TallyCopy, packed: &Packed) -> Result<serde_json::Value> {
    let (iw, kw, qw) = part_widths(copy);
    let unpacked =
        ::tally::unpack(&packed.bytes, iw, kw, qw).map_err(|e| anyhow!("the packed parts do not unpack: {e}"))?;
    let rs = &copy.rule_set;
    let (k_len, q_len, _) = rs.lengths();
    let kinds = rs.maps.kind_words.len().min(k_len);
    let qualifiers = rs.maps.qualifier_words.len().min(q_len);
    let word = |w: &Key| serde_json::Value::String(format!("{:#x}", B256::from(*w)));
    let parts: Vec<serde_json::Value> = unpacked
        .iter()
        .map(|p| {
            let (k, q) = (p.kind as usize, p.qualifier as usize);
            let kind = if k < kinds { word(&rs.maps.kind_words[k]) } else { serde_json::Value::Null };
            let qualifier = if q == 0 {
                word(&[0u8; 32])
            } else if q < qualifiers {
                word(&rs.maps.qualifier_words[q])
            } else {
                serde_json::Value::Null
            };
            serde_json::json!({
                "pools": format!("{:#x}", Address::from(p.pools)),
                "id": U256::from_be_bytes(p.id.0).to_string(),
                "claim": format!("{:#x}", B256::from(p.claim)),
                "kind": kind,
                "qualifier": qualifier,
                "kindPlace": p.kind,
                "qualifierPlace": p.qualifier,
            })
        })
        .collect();
    let mut file = serde_json::json!({ "parts": parts });
    if packed.whole {
        file["partsHead"] = serde_json::Value::String(format!("{:#x}", B256::from(copy.args.parts_head)));
    }
    Ok(file)
}

/// The pools, the ids and the claims of the packed parts `packed` of the
/// copy, in order.
pub fn unpacked_pools(copy: &TallyCopy, packed: &Packed) -> Result<Vec<(Address, U256, B256)>> {
    let (iw, kw, qw) = part_widths(copy);
    let unpacked =
        ::tally::unpack(&packed.bytes, iw, kw, qw).map_err(|e| anyhow!("the packed parts do not unpack: {e}"))?;
    Ok(unpacked.iter().map(|p| (Address::from(p.pools), U256::from_be_bytes(p.id.0), B256::from(p.claim))).collect())
}

/// The list of the parts counted so far of a copy whose tally is not
/// frozen, for `rules eval --instance` (`STEPS.md`, section 13.12). In each
/// mode other than `Listed`, the list that the crate `tally` makes from the
/// counters of `tally()` at the block `block` (`FORMAT.md`, sections 17 and
/// 18). In the mode `Listed`, one entry for each part counted, in the order
/// of the parts list, with the label triple of its class (`FORMAT.md`,
/// section 17.1): the kind place and the qualifier place of the part among
/// the packed parts of the copy's `PartsPublished` logs in `range`, and the
/// verdict place `readingOf[outcome] − 1` of its outcome in the copy's
/// `PartsRead` logs in `range` (section 13.9). Only the counted parts must
/// be among those packed parts: a published part that is not counted may be
/// outside the range. A counted part that is not among them, or a number of
/// entries other than the `read` of `progress()`, is an error. In the other
/// modes no `PartsPublished` log is read.
pub async fn list_so_far(chain: &Chain, copy: &TallyCopy, range: Range, block: BlockId) -> Result<Vec<[Key; 3]>> {
    let rs = &copy.rule_set;
    if rs.mode != Mode::Listed {
        let counts = chain.view_at(copy.address, ITallyJudge::tallyCall {}, block).await?;
        return ::tally::presented(rs, &copy.args.argument, &counts)
            .map_err(|e| anyhow!("the counters of the copy {} give no list: {e}", copy.address));
    }
    let logs = chain
        .logs(copy.address, ITallyJudge::PartsRead::SIGNATURE_HASH, None, range.from, range.to, range.window)
        .await?;
    let mut outcomes: BTreeMap<usize, u8> = BTreeMap::new();
    for l in &logs {
        let e = ITallyJudge::PartsRead::decode_log_data(l.data())
            .map_err(|e| anyhow!("a PartsRead log does not decode: {e}"))?;
        let start = to_usize(e.start, "the start of a PartsRead log")?;
        if U256::from(e.outcomes.len()) != e.count {
            bail!(
                "the PartsRead log from index {start} counts {} and gives {}",
                crate::counted(e.count, "part", "parts"),
                crate::counted(e.outcomes.len(), "outcome", "outcomes")
            );
        }
        for (i, outcome) in e.outcomes.iter().enumerate() {
            let index =
                start.checked_add(i).ok_or_else(|| anyhow!("a PartsRead log gives a part index that is too large"))?;
            match outcomes.insert(index, *outcome) {
                Some(old) if old != *outcome => bail!("two PartsRead logs give different outcomes for part {index}"),
                _ => {}
            }
        }
    }
    let read = to_usize(copy.progress.read, "the read cursor")?;
    if outcomes.len() != read {
        bail!(
            "the PartsRead logs in the block range count {}, and the read of progress() of the copy {} is {read}; give a block range that holds every read call",
            crate::counted(outcomes.len(), "part", "parts"),
            copy.address
        );
    }
    let (iw, kw, qw) = part_widths(copy);
    let chunks = published_chunks(chain, copy, range).await?;
    let published = to_usize(copy.progress.published, "the publish cursor")?;
    let by_index = published_by_index(&chunks, part_len_of(copy), published)?;
    let lists = &rs.lists;
    let mut list = Vec::with_capacity(outcomes.len());
    for (index, outcome) in outcomes {
        let bytes = by_index.get(&index).ok_or_else(|| {
            anyhow!(
                "part {index} was counted, and no PartsPublished log of the copy {} in the block range gives it: the part is not among the packed parts in the range",
                copy.address
            )
        })?;
        let unpacked =
            ::tally::unpack(bytes, iw, kw, qw).map_err(|e| anyhow!("the packed part {index} does not unpack: {e}"))?;
        let part = unpacked.first().ok_or_else(|| anyhow!("the packed part {index} gives no part"))?;
        let reading = rs.reading_of.get(usize::from(outcome)).copied().unwrap_or(0);
        if reading == 0 {
            bail!(
                "part {index} was counted with the outcome {outcome}, which readingOf of the rule set reads as no verdict"
            );
        }
        let (k, q, v) = (part.kind as usize, part.qualifier as usize, reading as usize - 1);
        let (Some(kind), Some(qualifier), Some(verdict)) =
            (lists.kinds.get(k), lists.qualifiers.get(q), lists.verdicts.get(v))
        else {
            bail!("part {index} has the class ({k}, {q}, {v}), which is not a class of the rule set");
        };
        list.push([*kind, *qualifier, *verdict]);
    }
    Ok(list)
}

/// The packed parts from index 0 up to `published` (not included), from the
/// `start` and the `chunk` of each `PartsPublished` log. A part at or after
/// `published` is ignored: it was published after the block of the state.
pub fn from_published(chunks: &[(U256, Vec<u8>)], part_len: usize, published: usize) -> Result<Vec<u8>> {
    let by_index = published_by_index(chunks, part_len, published)?;
    let mut out = Vec::with_capacity(published.saturating_mul(part_len));
    for k in 0..published {
        let part =
            by_index.get(&k).ok_or_else(|| anyhow!("no PartsPublished log in the block range gives part {k}"))?;
        out.extend_from_slice(part);
    }
    Ok(out)
}

/// The packed part at each index below `published` that the `start` and the
/// `chunk` of the `PartsPublished` logs give, with no part required. A chunk
/// that is not a whole number of parts, or two logs that give different
/// parts for one index, is an error.
pub fn published_by_index(
    chunks: &[(U256, Vec<u8>)],
    part_len: usize,
    published: usize,
) -> Result<BTreeMap<usize, &[u8]>> {
    let mut by_index: BTreeMap<usize, &[u8]> = BTreeMap::new();
    for (start, chunk) in chunks {
        if part_len == 0 || !chunk.len().is_multiple_of(part_len) {
            bail!(
                "the PartsPublished log from index {start} has {} not a whole number of parts of {part_len} bytes",
                crate::counted(chunk.len(), "byte, which is", "bytes, which are")
            );
        }
        let Ok(start) = usize::try_from(*start) else {
            continue;
        };
        for (i, part) in chunk.chunks(part_len).enumerate() {
            let Some(index) = start.checked_add(i) else { break };
            if index >= published {
                break;
            }
            match by_index.get(&index) {
                Some(old) if *old != part => bail!("two PartsPublished logs give different parts for index {index}"),
                Some(_) => {}
                None => {
                    by_index.insert(index, part);
                }
            }
        }
    }
    Ok(by_index)
}

/// The `start` and the `chunk` of each `PartsPublished` log of the copy in
/// `range`.
async fn published_chunks(chain: &Chain, copy: &TallyCopy, range: Range) -> Result<Vec<(U256, Vec<u8>)>> {
    let logs = chain
        .logs(copy.address, ITallyJudge::PartsPublished::SIGNATURE_HASH, None, range.from, range.to, range.window)
        .await?;
    let mut chunks = Vec::with_capacity(logs.len());
    for l in &logs {
        let e = ITallyJudge::PartsPublished::decode_log_data(l.data())
            .map_err(|e| anyhow!("a PartsPublished log does not decode: {e}"))?;
        chunks.push((e.start, e.chunk.to_vec()));
    }
    Ok(chunks)
}

/// The published parts of the copy, from its `PartsPublished` logs in
/// `range`, checked against its parts head with the publish cursor's hash.
pub async fn published(chain: &Chain, copy: &TallyCopy, range: Range) -> Result<Packed> {
    let chunks = published_chunks(chain, copy, range).await?;
    let n = to_usize(copy.progress.published, "the publish cursor")?;
    let p = part_len_of(copy);
    let bytes = from_published(&chunks, p, n)?;
    let head = B256::from(copy.args.parts_head);
    if copy.progress.publishCursor == B256::ZERO {
        Packed::whole(bytes, p, head)
    } else {
        Packed::prefix(bytes, p, copy.progress.publishCursor, head)
    }
}

// ------------------------------------------------------------------ what is due

/// The next call that is due on a copy.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Due {
    /// The copy ended `Undecided`, with this cause and index.
    Undecided { cause: u8, index: U256 },
    /// The copy is `Final`: `forward` is due on its parent pools.
    Final,
    /// `publishParts` from the part index `from` to the end of the list.
    Publish { from: usize },
    /// `readParts` from the part index `from`.
    Read { from: usize },
    /// Every published part is read, and the rest of the list is not
    /// published.
    Waiting { published: U256 },
    /// The tally is frozen: the run is due, by `settle` or by `step`.
    Run,
}

/// The next call that is due, from the copy's state and the parts that the
/// tool has. `file` tells whether the parts came from a parts file, which
/// allows a publish.
pub fn due(copy: &TallyCopy, known: &Packed, file: bool) -> Result<Due> {
    let p = &copy.progress;
    match copy.phase {
        abi::PHASE_UNDECIDED => return Ok(Due::Undecided { cause: p.cause, index: p.causeIndex }),
        abi::PHASE_FINAL => return Ok(Due::Final),
        0 => {}
        other => bail!("the phase is {}, which a tally copy does not have", abi::name_of(&abi::PHASES, other)),
    }
    if file && p.publishCursor != B256::ZERO {
        let from = to_usize(p.published, "the publish cursor")?;
        if from > known.len() || known.hashes[from] != p.publishCursor {
            bail!("the parts file does not give the publish cursor's hash at index {from}");
        }
        return Ok(Due::Publish { from });
    }
    if p.frozen {
        return Ok(Due::Run);
    }
    let read = to_usize(p.read, "the read cursor")?;
    if read > known.len() {
        if known.whole {
            bail!(
                "the read cursor {read} is past the end of the list of {}",
                crate::counted(known.len(), "part", "parts")
            );
        }
        return Ok(Due::Waiting { published: p.published });
    }
    if known.hashes[read] != p.readCursor {
        bail!("the parts do not give the read cursor's hash at index {read}");
    }
    if read < known.len() || known.whole {
        return Ok(Due::Read { from: read });
    }
    Ok(Due::Waiting { published: p.published })
}

// ------------------------------------------------------------------ read size

/// The storage words of counters of the rule set that the call plan counts:
/// `ceil(K × Q × V / 4)`, and 0 in the mode `Listed`, where a read call
/// changes no counter (`STEPS.md`, section 13.10). `None` when the number
/// does not fit in 64 bits.
pub fn class_words_of(rs: &RuleSet) -> Option<u64> {
    if rs.mode == Mode::Listed {
        return Some(0);
    }
    let (k, q, v) = rs.lengths();
    let w = ::tally::class_words(u32::try_from(k).ok()?, u32::try_from(q).ok()?, u32::try_from(v).ok()?);
    u64::try_from(w).ok()
}

/// The parts of the next read call when `remaining` parts are not read: the
/// largest call of the call plan of the remaining parts ([`::tally::FeePlan`]
/// under `gas_limit`, `ceil(remaining / c_r)`), and at least the copy's
/// `readCallMinParts` (but not more than `L`) when that call does not read
/// the last part, so that the call is paid `ReadCall`. 0 for no part (the
/// call with the tail 0 that freezes the tally). The sender has no measured
/// figures of the rule set, so `L` is the formula of `STEPS.md` section
/// 13.12. `None` when `readCall + class_words × (classWordTouched +
/// classWordFirst)` is more than `gas_limit`, or when `L` is 0 and
/// `remaining` is 1 or more: the command then writes one line to standard
/// error and starts the search from `remaining` (section 13.12).
pub fn read_size(remaining: u64, class_words: u64, gas: &GasTable, gas_limit: u64) -> Option<u64> {
    let most = ::tally::read_parts_max(class_words, gas, gas_limit, None);
    if ::tally::read_fixed_above_limit(class_words, gas, gas_limit) || (most == 0 && remaining > 0) {
        return None;
    }
    let plan = ::tally::FeePlan::new(remaining, class_words, gas, gas_limit, &MeasuredCalls::default());
    if plan.parts_per_call >= remaining {
        return Some(remaining);
    }
    Some(plan.parts_per_call.max(gas.read_call_min_parts.min(most)))
}

/// Whether a read call of `size` parts is paid `ReadCall`: it reads the
/// last part (`last`: its tail is 0), or it reads one or more parts and at
/// least `readCallMinParts` parts. (A call that ends the run while it reads
/// is paid too; the sender does not know that before the call.)
pub fn read_is_paid(size: u64, last: bool, gas: &GasTable) -> bool {
    last || (size > 0 && size >= gas.read_call_min_parts)
}

// ------------------------------------------------------------------ the run

/// The presented list of a frozen copy, with the counters that give it and
/// `w`, the words of its answer table (`STEPS.md`, section 13.10).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Presented {
    pub list: Vec<[Key; 3]>,
    /// The counters of `tally()`; empty in the mode `Listed`.
    pub counts: Vec<u64>,
    pub answer_words: u128,
}

/// The presented list of the frozen copy at the block `block`: in the mode
/// `Listed`, the copy's `presented()`; in every other mode, the list that
/// the crate `tally` makes from the counters of `tally()` and the rule set
/// (`FORMAT.md`, sections 17 and 18). Its length must be `progress().m`.
pub async fn presented(chain: &Chain, copy: &TallyCopy, block: BlockId) -> Result<Presented> {
    let rs = &copy.rule_set;
    let argument = &copy.args.argument;
    let out = if rs.mode == Mode::Listed {
        let list = chain.view_at(copy.address, ITallyJudge::presentedCall {}, block).await?;
        Presented {
            list: list.into_iter().map(|e| [e[0].0, e[1].0, e[2].0]).collect(),
            counts: vec![],
            answer_words: 0,
        }
    } else {
        let counts = chain.view_at(copy.address, ITallyJudge::tallyCall {}, block).await?;
        let list = ::tally::presented(rs, argument, &counts)
            .map_err(|e| anyhow!("the counters of the copy {} give no presented list: {e}", copy.address))?;
        let answer_words = ::tally::answer_words(rs, argument, &counts)
            .map_err(|e| anyhow!("the counters of the copy {} give no answer table: {e}", copy.address))?;
        Presented { list, counts, answer_words }
    };
    if U256::from(out.list.len()) != copy.progress.m {
        bail!(
            "the presented list made from the counters has {}, and progress().m of the copy {} is {}: the tools and the copy do not agree; nothing is run or sent",
            crate::counted(out.list.len(), "entry", "entries"),
            copy.address,
            copy.progress.m
        );
    }
    Ok(out)
}

/// The memo key of the presented list `list` of the copy (`STEPS.md`,
/// section 13.4), with the entry and the argument that its run uses.
pub fn memo_key_of(copy: &TallyCopy, list: &[[Key; 3]]) -> B256 {
    let rs = &copy.rule_set;
    let (entry, argument) = ::tally::run_inputs(rs, &copy.args.argument);
    B256::from(::tally::memo_key(&rs.evaluator, &rs.evaluator_code_hash, &entry, &argument, &rs.run_labels, list))
}

/// The memo's `recordOf(key)` at the block `block`. An error when no code
/// is at the memo: every call of the copy to its memo then reverts
/// `WrongEvaluatorCode`.
pub async fn memo_record(chain: &Chain, copy: &TallyCopy, key: B256, block: BlockId) -> Result<Record> {
    if chain.code_at(copy.memo, block).await?.is_empty() {
        bail!(
            "no contract is at the memo {} of the copy {}: each run by evaluate and each first step call reverts WrongEvaluatorCode",
            copy.memo,
            copy.address
        );
    }
    chain.view_at(copy.memo, IVerdictMemo::recordOfCall { key }, block).await
}

/// The inputs of the reference run of a copy: the stored definitions of its
/// evaluator's form store, the entry and the argument of its run, and its
/// run labels.
pub struct Run {
    pub stored: Stored,
    pub entry: Key,
    pub argument: eval::U256,
    pub labels: eval::RunLabels,
}

impl Run {
    /// Loads the stored definitions of the copy's run from the form store of
    /// its evaluator at the block `block`, with the store's checks
    /// ([`crate::forms::load_stored`]).
    pub async fn load(chain: &Chain, copy: &TallyCopy, block: BlockId) -> Result<Run> {
        let rs = &copy.rule_set;
        let store = chain.view_at(copy.evaluator(), IFormEvaluator::formStoreCall {}, block).await?;
        let (entry, argument) = ::tally::run_inputs(rs, &copy.args.argument);
        let stored = crate::forms::load_stored(chain, store, entry, block).await?;
        Ok(Run { stored, entry, argument, labels: rs.run_labels })
    }

    /// The reference run on the presented list `list`, from the start, for
    /// at most `bound` steps, or to its end when `bound` is `None`.
    pub fn reference(&self, list: &[[Key; 3]], bound: Option<u64>) -> Result<Reference> {
        run_reference(&self.stored, self.entry, self.argument, self.labels, list.to_vec(), bound)
    }
}

/// The route of the run.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Route {
    /// `settle(parents)`: the run by `evaluate` through the memo.
    Evaluate,
    /// `step(maxSteps)`.
    Steps,
}

/// `A = evaluateFixed + evaluateStep × s`: the gas that the run by
/// `evaluate` of `steps` steps is paid when the memo runs it, before the cap
/// of `STEPS.md` section 13.10. A value above `2^256 − 1` counts as
/// `2^256 − 1`.
pub fn evaluate_gas(gas: &GasTable, steps: u64) -> U256 {
    U256::from(gas.evaluate_fixed).saturating_add(U256::from(gas.evaluate_step).saturating_mul(U256::from(steps)))
}

/// `B = begin + answerWord × w + memoCheckEntry × m' + stepCall × ceil(s /
/// d) + step × s` (`STEPS.md`, section 13.10): the most that the run in
/// steps of `steps` steps can be paid, with `m'` equal to `m` when `m` is at
/// most `memoCheckMaxEntries` and 0 when it is not, and `d` equal to `2 ×
/// stepCallMinSteps`, or 1 when that is 0. A value above `2^256 − 1` counts
/// as `2^256 − 1`.
pub fn stepped_gas(gas: &GasTable, steps: u64, answer_words: u128, m: U256) -> U256 {
    let m_checked = if m <= U256::from(gas.memo_check_max_entries) { m } else { U256::ZERO };
    let d = if gas.step_call_min_steps == 0 { 1 } else { 2 * u128::from(gas.step_call_min_steps) };
    let calls = u128::from(steps).div_ceil(d);
    U256::from(gas.begin)
        .saturating_add(U256::from(gas.answer_word).saturating_mul(U256::from(answer_words)))
        .saturating_add(U256::from(gas.memo_check_entry).saturating_mul(m_checked))
        .saturating_add(U256::from(gas.step_call).saturating_mul(U256::from(calls)))
        .saturating_add(U256::from(gas.step).saturating_mul(U256::from(steps)))
}

/// The route that the step sender selects (`STEPS.md`, section 13.12, the
/// route of the run):
///
/// 1. `begin` has run (`begun`) and `firstStepFound()` is true
///    (`first_step_found`): `Evaluate`, whatever the number of steps. The
///    run by `evaluate` is then paid `MemoHit` and `MemoCheck`, and the run
///    in steps is paid nothing for the run.
/// 2. `begin` has run and `firstStepFound()` is false: `Steps`, also when
///    the memo holds a record of the presented list (`recorded`). The run by
///    `evaluate` is then paid nothing for the run.
/// 3. `begin` has not run and the memo holds a record: `Evaluate`, whatever
///    the number of steps.
/// 4. `begin` has not run and the memo holds no record: `Evaluate` when the
///    copy's `step` is 0 (the gas table of the copy pays no gas for a step,
///    so the steps of the route `step` are paid nothing; the command takes
///    `Steps` only when `settle` with no parent pool does not fit under the
///    gas cap). When the copy's `step` is above 0: `Evaluate` when `A`
///    ([`evaluate_gas`]) is at most `B` ([`stepped_gas`]) for the `steps` of
///    the reference run, the `w` and the `m` of the list, and `Steps` when
///    `A` is more than `B`.
pub fn select_route(
    gas: &GasTable,
    recorded: bool,
    begun: bool,
    first_step_found: bool,
    steps: u64,
    answer_words: u128,
    m: U256,
) -> Route {
    if begun {
        return if first_step_found { Route::Evaluate } else { Route::Steps };
    }
    if recorded || gas.step == 0 {
        return Route::Evaluate;
    }
    if evaluate_gas(gas, steps) <= stepped_gas(gas, steps, answer_words, m) { Route::Evaluate } else { Route::Steps }
}

/// How the run ends the copy (`STEPS.md`, section 6.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum End {
    /// `Final` with this verdict, whose outcome is not `None`.
    Final { verdict: usize, outcome: u8 },
    /// `Undecided` with this `EndCause`.
    Undecided { cause: u8 },
}

impl End {
    /// Whether the end is `Undecided`.
    pub fn undecided(&self) -> bool {
        matches!(self, End::Undecided { .. })
    }
}

/// The end of a run with the status Value (`value` true) or Stuck, and the
/// result label `result`, for the rule set `rs`: Stuck ends `Undecided`
/// (`Stuck`); the unruled label ends `Undecided` (`Unruled`); else the
/// lowest verdict `j` whose label is the result decides: `Final` with `j`
/// when its outcome is not `None`, and `Undecided` (`Unmapped`) when it is
/// `None` or when no verdict has that label. A higher verdict with the same
/// label does not decide.
pub fn end_of(rs: &RuleSet, value: bool, result: &Key) -> End {
    if !value {
        return End::Undecided { cause: CAUSE_STUCK };
    }
    let m = &rs.maps;
    if *result == m.unruled_label {
        return End::Undecided { cause: CAUSE_UNRULED };
    }
    match m.verdict_labels.iter().zip(&m.outcome_of).position(|(l, _)| l == result) {
        Some(j) if m.outcome_of[j] != 0 => End::Final { verdict: j, outcome: m.outcome_of[j] },
        _ => End::Undecided { cause: CAUSE_UNMAPPED },
    }
}

/// [`end_of`] of a reference run that finished.
pub fn end_of_reference(rs: &RuleSet, r: &Reference) -> End {
    end_of(rs, r.status == eval::Status::Value, &r.result)
}

/// [`end_of`] of a memo record.
pub fn end_of_record(rs: &RuleSet, r: &Record) -> End {
    end_of(rs, r.status == abi::RUN_VALUE, &r.result.0)
}

// ------------------------------------------------------------------ parents

/// The parent pools that a settling call names (`STEPS.md`, section 13.12,
/// the parent pools of settle):
///
/// - none when the run ends `Undecided` (`end`): each named parent is then
///   skipped, and no unit pays its gas;
/// - else the pools of `given` (`--parent`), in order, once each;
/// - else, with no `--parent`, every pool of `found` that is a parent of the
///   copy (its judge is `copy` and its content is `content`) and whose forward
///   window is open at the time `now`, in order, once each, and no other.
pub fn settle_parents(
    given: Option<&[(Address, U256)]>,
    found: &[ParentPool],
    copy: Address,
    content: B256,
    now: u64,
    end: End,
) -> Vec<(Address, U256)> {
    if end.undecided() {
        return vec![];
    }
    let list: Vec<(Address, U256)> = match given {
        Some(g) => g.to_vec(),
        None => found
            .iter()
            .filter(|p| is_parent(&p.pool, copy, content) && window_open(&p.pool, now))
            .map(|p| (p.pools, p.id))
            .collect(),
    };
    let mut seen = BTreeSet::new();
    list.into_iter().filter(|pair| seen.insert(*pair)).collect()
}

// ------------------------------------------------------------------ calldata

/// The calldata of `publishParts(chunk, tail)`.
pub fn publish_call(chunk: Bytes, tail: B256) -> Bytes {
    ITallyJudge::publishPartsCall { chunk, tail }.abi_encode().into()
}

/// The calldata of `readParts(chunk, tail, false, [])`. The step sender
/// does not set `settle` on a read call: it settles with `settle(parents)`
/// once the tally is frozen.
pub fn read_call(chunk: Bytes, tail: B256) -> Bytes {
    ITallyJudge::readPartsCall { chunk, tail, settle: false, parents: vec![] }.abi_encode().into()
}

/// The calldata of `settle(parents)`.
pub fn settle_call(parents: &[(Address, U256)]) -> Bytes {
    let parents = parents.iter().map(|(pools, id)| Parent { pools: *pools, id: *id }).collect();
    ITallyJudge::settleCall { parents }.abi_encode().into()
}

// ------------------------------------------------------------------ the settling call under the gas cap

/// The first number of parent pools that the search of `STEPS.md` section
/// 13.12 (the route of the run) estimates when `settle` with all `n` parent
/// pools does not fit: `n − 1` when `forwardInCall` of the gas table is 0,
/// and else the smaller of `n − 1` and `floor((cap − e) / forwardInCall)`,
/// where `e` is the estimate of `settle` with no parent pool (`cap − e` is
/// 0 when `e` is more than `cap`). 0 when `n` is 0.
pub fn settle_first_count(n: usize, e: u64, cap: u64, gas: &GasTable) -> usize {
    let most = n.saturating_sub(1);
    if gas.forward_in_call == 0 {
        return most;
    }
    let fit = cap.saturating_sub(e) / gas.forward_in_call;
    usize::try_from(fit).map_or(most, |fit| fit.min(most))
}

/// How many parent pools the settling call names (`STEPS.md`, section
/// 13.12, the route of the run).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SettleFit {
    /// `settle` with all the parent pools fits, with this estimate.
    All { gas: u64 },
    /// `settle` with all the parent pools does not fit, and `settle` with
    /// the first `k` of them fits, with this estimate (`e`, the estimate of
    /// `settle` with no parent pool, when `k` is 0). `refused` is the
    /// smallest number of parent pools whose estimate the node refused with
    /// an error answer ([`crate::chain::Estimated::Refused`]), and the node's
    /// message, when there is one.
    First { k: usize, gas: u64, refused: Option<(usize, String)> },
    /// `settle` with no parent pool does not fit, for this reason.
    NoneFits { why: String },
    /// The node answered the estimate of `settle` with no parent pool with
    /// an error that is not a call failure and is not "no such method"
    /// (-32601): the node's message. Whether `settle` with no parent pool
    /// fits is not known.
    NotKnown { message: String },
}

/// Why an estimate does not fit under `cap`, or `None` when it fits (`STEPS.md`
/// section 11: a gas number at most the cap fits; a failure, a refusal of
/// the node, or an estimate over the cap does not fit).
fn not_fit_why(estimated: &crate::chain::Estimated, cap: u64) -> Option<String> {
    use crate::chain::Estimated;
    match estimated {
        Estimated::Gas(gas) if *gas <= cap => None,
        Estimated::Gas(gas) => Some(format!("its estimate {gas} is more than the gas cap {cap}")),
        Estimated::Failed(failure) => Some(crate::tx::describe_failure(failure)),
        Estimated::Refused(message) => Some(format!("the node refused its estimate: {message}")),
    }
}

/// What the estimate of `settle` with no parent pool gives when it does not
/// fit under the gas cap (`why`): [`SettleFit::NotKnown`] when the node
/// refused it with an error that is not a call failure, and else
/// [`SettleFit::NoneFits`].
fn no_parent_not_fit(none: crate::chain::Estimated, why: String) -> SettleFit {
    match none {
        crate::chain::Estimated::Refused(message) => SettleFit::NotKnown { message },
        _ => SettleFit::NoneFits { why },
    }
}

/// The search of `STEPS.md` section 13.12 (the route of the run) for the
/// settling call of `n` parent pools under the gas cap `cap`, with
/// `estimate(k)` the node's estimate of `settle` with the first `k` parent
/// pools at the block of the state. It estimates `settle` with all `n`;
/// when that does not fit and `n` is 1 or more, it estimates `settle` with
/// no parent pool (`e`); when that fits, it starts at `k` of
/// [`settle_first_count`] and halves `k`, rounded down, while `settle` with
/// the first `k` does not fit and `k` is more than 0. At `k` equal to 0 it
/// makes no further estimate. An error answer to the estimate of `settle`
/// with no parent pool that is not a call failure gives
/// [`SettleFit::NotKnown`]; such an answer to another estimate is a size
/// that does not fit, and [`SettleFit::First`] gives the smallest such size
/// with the node's message. An error of `estimate` (no such method, no answer) is
/// an error.
pub async fn settle_search<F, Fut>(n: usize, cap: u64, gas: &GasTable, mut estimate: F) -> Result<SettleFit>
where
    F: FnMut(usize) -> Fut,
    Fut: std::future::Future<Output = Result<crate::chain::Estimated>>,
{
    use crate::chain::Estimated;
    let all = estimate(n).await?;
    let Some(why_all) = not_fit_why(&all, cap) else {
        let Estimated::Gas(gas) = all else { unreachable!("only a gas number fits") };
        return Ok(SettleFit::All { gas });
    };
    if n == 0 {
        // With n equal to 0, the first estimate is that of settle with no
        // parent pool.
        return Ok(no_parent_not_fit(all, why_all));
    }
    let none = estimate(0).await?;
    if let Some(why) = not_fit_why(&none, cap) {
        return Ok(no_parent_not_fit(none, why));
    }
    let Estimated::Gas(e) = none else { unreachable!("only a gas number fits") };
    let mut refused = match all {
        Estimated::Refused(message) => Some((n, message)),
        _ => None,
    };
    let mut k = settle_first_count(n, e, cap, gas);
    while k > 0 {
        match estimate(k).await? {
            Estimated::Gas(gas) if gas <= cap => return Ok(SettleFit::First { k, gas, refused }),
            // The counts go down, so this is the smallest count refused.
            Estimated::Refused(message) => refused = Some((k, message)),
            _ => {}
        }
        k /= 2;
    }
    Ok(SettleFit::First { k: 0, gas: e, refused })
}

/// [`settle_search`] on the chain: the estimates of `settle_call` of the
/// first `k` of `parents` to the copy, from `from`, at the block `block`.
/// The estimate with no parent pool has no smaller size, so its call
/// failures are those of [`Chain::estimate_smallest_at`].
pub async fn settle_fit(
    chain: &Chain,
    from: Option<Address>,
    copy: &TallyCopy,
    parents: &[(Address, U256)],
    cap: u64,
    block: BlockId,
) -> Result<SettleFit> {
    settle_search(parents.len(), cap, copy.gas(), |k| {
        let data = settle_call(&parents[..k]);
        async move {
            if k == 0 {
                chain.estimate_smallest_at(from, copy.address, &data, block).await
            } else {
                chain.estimate_size_at(from, copy.address, &data, block).await
            }
        }
    })
    .await
}

// ------------------------------------------------------------------ payments

/// `10^18`: the denominator of `pricePerGas`.
const PRICE_SCALE: u64 = 1_000_000_000_000_000_000;

/// The payment for `units` of a kind of work whose figure is `gas`, from a
/// fund of `balance`, at the price `price` (`STEPS.md`, section 13.10):
/// `ceil(price × gas × units / 10^18)`; 0 when `price`, `gas` or `units` is
/// 0; the whole balance when the product is more than `2^256 − 1` or the
/// amount is more than the balance.
pub fn amount(price: U256, gas: U256, units: U256, balance: U256) -> U256 {
    if price.is_zero() || gas.is_zero() || units.is_zero() {
        return U256::ZERO;
    }
    let Some(product) = price.checked_mul(gas).and_then(|x| x.checked_mul(units)) else {
        return balance;
    };
    let a = (product - U256::from(1u8)) / U256::from(PRICE_SCALE) + U256::from(1u8);
    a.min(balance)
}

/// The payments of one call from one fund of `balance`, in the order given
/// (the rising order of `what`), each from what the payments before it
/// leave: the total.
pub fn paid_in_order(price: U256, balance: U256, items: &[(U256, U256)]) -> U256 {
    let mut left = balance;
    let mut total = U256::ZERO;
    for (gas, units) in items {
        let a = amount(price, *gas, *units, left);
        left -= a;
        total += a;
    }
    total
}

/// The figures of `STEPS.md` section 13.10 measured on the rule set of a
/// copy, as a tool that prints the payment of a step call compares them
/// with the copy's gas table. `begin` is the measured figure before L1 data
/// gas, and `begin` and `step` are `None` when the measured figures give no
/// such figure ("The step figures").
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MeasuredStepFigures {
    pub begin: Option<u64>,
    pub answer_word: u64,
    pub memo_check_entry: u64,
    pub step: Option<u64>,
    pub memo_check_max_entries: u64,
}

/// A step call that a tool sends to a copy: whether it is the first step
/// call (`begin` has not run), whether it ends the run as the reference
/// evaluator gives, the steps that it runs, the `w` of the presented list
/// and `m`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StepCallShape {
    pub first: bool,
    pub ends: bool,
    pub steps: u64,
    pub answer_words: u128,
    pub m: U256,
}

/// A fee unit that a step call is paid (`STEPS.md`, section 13.10).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StepUnit {
    EvalSteps,
    Begin,
    AnswerWords,
    StepCall,
    MemoCheck,
}

impl StepUnit {
    pub fn name(self) -> &'static str {
        match self {
            StepUnit::EvalSteps => "EvalSteps",
            StepUnit::Begin => "Begin",
            StepUnit::AnswerWords => "AnswerWords",
            StepUnit::StepCall => "StepCall",
            StepUnit::MemoCheck => "MemoCheck",
        }
    }
}

/// A cause of `STEPS.md` section 13.12, "The payment of a step call", for
/// which the units of a step call pay for less gas than its estimate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ShortCause {
    /// The copy's `step` is 0 and the call runs a step.
    StepZero,
    /// A call after the first that does not end the run and runs no step
    /// (`ran_step` false) or fewer than `stepCallMinSteps` steps.
    NoStepCall { ran_step: bool },
    /// The first step call, and the copy's `begin` is 0.
    BeginZero,
    /// The first step call, and the measured figures give no `begin`.
    NoMeasuredBegin,
    /// The call runs a step, the copy's `step` is above 0, and the measured
    /// figures give no `step`.
    NoMeasuredStep,
    /// The tool has no measured figures for the copy's rule set.
    NoMeasuredFigures,
    /// Each figure that pays a unit of the call and is below the measured
    /// figure: its name, the copy's figure and the measured figure.
    BelowMeasured(Vec<(&'static str, u64, u64)>),
    /// The first step call with `m` at most the copy's
    /// `memoCheckMaxEntries` and above the measured `memoCheckMaxEntries`.
    MAboveMeasured { measured: u64 },
    /// No figure is below the measured figures, on a first step call that
    /// runs no step, with a measured `begin`.
    FirstNoStepOtherGas,
    /// No figure is below the measured figures, on any other call that runs
    /// a step, with the copy's `step` above 0 and a measured `step`.
    StepAverage,
}

/// What the step fund pays a step call (`STEPS.md`, section 13.12, "The
/// payment of a step call").
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StepCallPayment {
    /// No unit is paid: `begin` has run and `firstStepFound()` is true, or
    /// the first step call with `m` at most `memoCheckMaxEntries` when the
    /// memo's `recordOf` shows a record.
    Unpaid,
    /// The units (each with its figure and count, in the rising order of
    /// `what`), the gas that they pay at the copy's gas table, and, when
    /// that gas is less than the estimate, the causes that apply.
    Paid { units: Vec<(StepUnit, u64, U256)>, gas: U256, short: Option<Vec<ShortCause>> },
}

/// The payment of the step call `call` on a copy with the gas table `gas`
/// (`STEPS.md`, section 13.12, "The payment of a step call"):
/// `first_step_found` is `firstStepFound()` at the block of `progress()`,
/// `recorded` whether the memo's `recordOf` of the key of the presented
/// list shows a record at that block, `measured` the figures measured on
/// the rule set (`None` when the tool has none), and `estimate` the
/// estimate of the call's gas.
pub fn step_call_payment(
    gas: &GasTable,
    call: &StepCallShape,
    first_step_found: bool,
    recorded: bool,
    measured: Option<&MeasuredStepFigures>,
    estimate: u64,
) -> StepCallPayment {
    let checks_memo = call.first && call.m <= U256::from(gas.memo_check_max_entries);
    if (!call.first && first_step_found) || (checks_memo && recorded) {
        return StepCallPayment::Unpaid;
    }
    let ran_step = call.steps > 0;
    let step_call = call.first || call.ends || (ran_step && call.steps >= gas.step_call_min_steps);
    let mut units = vec![(StepUnit::EvalSteps, gas.step, U256::from(call.steps))];
    if call.first {
        units.push((StepUnit::Begin, gas.begin, U256::from(1u8)));
        units.push((StepUnit::AnswerWords, gas.answer_word, U256::from(call.answer_words)));
    }
    if step_call {
        units.push((StepUnit::StepCall, gas.step_call, U256::from(1u8)));
    }
    if checks_memo {
        units.push((StepUnit::MemoCheck, gas.memo_check_entry, call.m));
    }
    let paid = units
        .iter()
        .fold(U256::ZERO, |sum, (_, figure, count)| sum.saturating_add(U256::from(*figure).saturating_mul(*count)));
    if paid >= U256::from(estimate) {
        return StepCallPayment::Paid { units, gas: paid, short: None };
    }
    let pays = |unit: StepUnit| units.iter().any(|(u, _, count)| *u == unit && !count.is_zero());
    let mut short = vec![];
    if gas.step == 0 && ran_step {
        short.push(ShortCause::StepZero);
    }
    if !call.first && !step_call {
        short.push(ShortCause::NoStepCall { ran_step });
    }
    if call.first && gas.begin == 0 {
        short.push(ShortCause::BeginZero);
    }
    match measured {
        None => short.push(ShortCause::NoMeasuredFigures),
        Some(f) => {
            if call.first && f.begin.is_none() {
                short.push(ShortCause::NoMeasuredBegin);
            }
            if ran_step && gas.step > 0 && f.step.is_none() {
                short.push(ShortCause::NoMeasuredStep);
            }
            let mut below = vec![];
            let mut compare = |unit: StepUnit, name: &'static str, copy: u64, measured: Option<u64>| {
                if let Some(measured) = measured
                    && pays(unit)
                    && copy < measured
                {
                    below.push((name, copy, measured));
                }
            };
            compare(StepUnit::Begin, "begin", gas.begin, f.begin);
            compare(StepUnit::AnswerWords, "answerWord", gas.answer_word, Some(f.answer_word));
            compare(StepUnit::MemoCheck, "memoCheckEntry", gas.memo_check_entry, Some(f.memo_check_entry));
            compare(StepUnit::EvalSteps, "step", gas.step, f.step);
            let none_below = below.is_empty();
            if !none_below {
                short.push(ShortCause::BelowMeasured(below));
            }
            if checks_memo && call.m > U256::from(f.memo_check_max_entries) {
                short.push(ShortCause::MAboveMeasured { measured: f.memo_check_max_entries });
            }
            if none_below {
                if call.first && !ran_step {
                    if f.begin.is_some() {
                        short.push(ShortCause::FirstNoStepOtherGas);
                    }
                } else if ran_step && gas.step > 0 && f.step.is_some() {
                    short.push(ShortCause::StepAverage);
                }
            }
        }
    }
    StepCallPayment::Paid { units, gas: paid, short: Some(short) }
}

/// The sentence of each cause of [`ShortCause`], as `STEPS.md` section
/// 13.12, "The payment of a step call", gives it.
pub fn short_cause_text(cause: &ShortCause) -> String {
    match cause {
        ShortCause::StepZero => "the copy's step is 0 and the call runs a step: the gas table pays no gas for a step".to_string(),
        ShortCause::NoStepCall { ran_step: true } => "the call is after the first, does not end the run and runs fewer than stepCallMinSteps steps: the call is paid no StepCall, so only step pays its fixed gas and the L1 data gas of its calldata".to_string(),
        ShortCause::NoStepCall { ran_step: false } => "the call is after the first, does not end the run and runs no step: the call is paid no StepCall, so nothing pays its fixed gas and the L1 data gas of its calldata".to_string(),
        ShortCause::BeginZero => "the first step call, and the copy's begin is 0: the gas table pays no gas for begin".to_string(),
        ShortCause::NoMeasuredBegin => "the first step call, and the measured figures give no figure begin (STEPS.md section 13.10, the step figures): the rule set has no measured begin (a gas table set from those figures holds L1 data gas only in begin, and the copy's begin has no measured figure to compare against)".to_string(),
        ShortCause::NoMeasuredStep => "the call runs a step, the copy's step is above 0, and the measured figures give no figure step (STEPS.md section 13.10, the step figures): the rule set has no measured step, and the copy's step has no measured figure to compare against".to_string(),
        ShortCause::NoMeasuredFigures => "the command has no measured figures for the copy's rule set: the copy's gas table cannot be checked against measured figures".to_string(),
        ShortCause::BelowMeasured(below) => format!(
            "the copy's gas table has a figure below the measured figures: {}",
            below
                .iter()
                .map(|(name, copy, measured)| format!("{name} {copy} (measured {measured})"))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        ShortCause::MAboveMeasured { measured } => format!(
            "the first step call checks the memo, and m is above the measured memoCheckMaxEntries {measured}, where memory gas grows faster than m (STEPS.md section 13.10)"
        ),
        ShortCause::FirstNoStepOtherGas => "the first step call runs no step: the estimate includes L1 data gas (which begin and stepCall can fail to cover at current L1 prices), and token-transfer gas changes with the balances of the sender and of the fund (STEPS.md section 13.7)".to_string(),
        ShortCause::StepAverage => "the measured figures pay every step at the same gas while step gas differs by place and list, and average the fixed gas of later step calls and the ending call's writes into step (STEPS.md section 13.10, the step figures); the call's gas can also differ in L1 data gas and token-transfer gas".to_string(),
    }
}

/// The figures of `STEPS.md` section 13.10 measured on the rule set of a
/// copy, as a tool that prints the payment of a settling call compares them
/// with the copy's gas table. `evaluate_fixed`, `memo_hit` and
/// `forward_in_call` are the measured figures before L1 data gas; the
/// figures of `B` (`begin`, `answerWord`, `memoCheckEntry` and `step`) are
/// those of [`MeasuredStepFigures`]. `evaluate_fixed_receipts` holds the
/// entries and the steps of each measured receipt of `evaluateFixed`, and
/// is `None` when the measured figures do not give them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MeasuredSettleFigures {
    pub evaluate_fixed: u64,
    pub evaluate_step: u64,
    pub memo_hit: u64,
    pub forward_in_call: u64,
    pub stepped: MeasuredStepFigures,
    pub evaluate_fixed_receipts: Option<Vec<(U256, u64)>>,
}

/// A settling call that a tool sends to a copy: whether `begin` has run,
/// `firstStepFound()` at the block of `progress()`, whether the memo's
/// `recordOf` of the key of the presented list shows a record at that
/// block, the steps `s` that the reference evaluator gives (used only when
/// `begin` has not run and the memo has no record), the `w` of the
/// presented list, `m`, and the number of parent pools that the call names.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SettleCallShape {
    pub begun: bool,
    pub first_step_found: bool,
    pub recorded: bool,
    pub steps: u64,
    pub answer_words: u128,
    pub m: U256,
    pub parents: usize,
}

/// A fee unit that a settling call is paid (`STEPS.md`, section 13.10).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SettleUnit {
    ForwardInCall,
    Evaluate,
    EvaluateSteps,
    MemoHit,
    MemoCheck,
}

impl SettleUnit {
    pub fn name(self) -> &'static str {
        match self {
            SettleUnit::ForwardInCall => "ForwardInCall",
            SettleUnit::Evaluate => "Evaluate",
            SettleUnit::EvaluateSteps => "EvaluateSteps",
            SettleUnit::MemoHit => "MemoHit",
            SettleUnit::MemoCheck => "MemoCheck",
        }
    }

    /// Whether the unit is paid from the step fund (each unit but
    /// `ForwardInCall`, which the forward fund of its pool pays).
    pub fn from_step_fund(self) -> bool {
        self != SettleUnit::ForwardInCall
    }
}

/// A cause of `STEPS.md` section 13.12, "The payment of a settling call",
/// for which the units of a settling call pay for less gas than its
/// estimate, in the order of the words.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SettleShortCause {
    /// `begin` has run and `firstStepFound()` is false.
    RunUnpaid,
    /// `begin` has not run, the memo has no record of the key, and `A` is
    /// more than `B`: the run is paid the gas `B`.
    PaidB { b: U256 },
    /// `begin` has not run, the memo has no record of the key, and `A` is
    /// at most `B`.
    NoEntriesTerm,
    /// With [`SettleShortCause::NoEntriesTerm`], when the measured figures
    /// give the receipts of `evaluateFixed` and none has at least the
    /// entries of the list and at most its steps.
    OutsideMeasuredReceipts,
    /// The call names one or more parent pools.
    ParentPools,
    /// The tool has no measured figures for the copy's rule set.
    NoMeasuredFigures,
    /// Each figure that is below the measured figure: its name, the copy's
    /// figure and the measured figure.
    BelowMeasured(Vec<(&'static str, u64, u64)>),
    /// In all cases.
    L1AndTransfers,
}

/// What a settling call is paid (`STEPS.md`, section 13.12, "The payment of
/// a settling call"): the units (each with its figure and count, in the
/// order of the call: `ForwardInCall` for the named parent pools, then the
/// run's units in the rising order of `what`), the gas that they pay at the
/// copy's gas table, and, when that gas is less than the estimate, the
/// causes that apply.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SettleCallPayment {
    pub units: Vec<(SettleUnit, U256, U256)>,
    pub gas: U256,
    pub short: Option<Vec<SettleShortCause>>,
}

/// The payment of the settling call `call` on a copy with the gas table
/// `gas` (`STEPS.md`, section 13.12, "The payment of a settling call"):
/// `measured` the figures measured on the rule set (`None` when the tool has
/// none), and `estimate` the estimate of the call's gas with the parent
/// pools that it names.
pub fn settle_call_payment(
    gas: &GasTable,
    call: &SettleCallShape,
    measured: Option<&MeasuredSettleFigures>,
    estimate: u64,
) -> SettleCallPayment {
    let one = U256::from(1u8);
    let fresh = !call.begun && !call.recorded;
    let a = evaluate_gas(gas, call.steps);
    let b = stepped_gas(gas, call.steps, call.answer_words, call.m);
    let at_b = fresh && a > b;
    let memo_hit = (!call.begun && call.recorded) || (call.begun && call.first_step_found);
    let mut units = vec![];
    if call.parents > 0 {
        units.push((SettleUnit::ForwardInCall, U256::from(gas.forward_in_call), U256::from(call.parents)));
    }
    if at_b {
        units.push((SettleUnit::Evaluate, b, one));
    } else if fresh {
        units.push((SettleUnit::Evaluate, U256::from(gas.evaluate_fixed), one));
        units.push((SettleUnit::EvaluateSteps, U256::from(gas.evaluate_step), U256::from(call.steps)));
    } else if memo_hit {
        units.push((SettleUnit::MemoHit, U256::from(gas.memo_hit), one));
        units.push((SettleUnit::MemoCheck, U256::from(gas.memo_check_entry), call.m));
    }
    let paid =
        units.iter().fold(U256::ZERO, |sum, (_, figure, count)| sum.saturating_add(figure.saturating_mul(*count)));
    if paid >= U256::from(estimate) {
        return SettleCallPayment { units, gas: paid, short: None };
    }
    let mut short = vec![];
    if call.begun && !call.first_step_found {
        short.push(SettleShortCause::RunUnpaid);
    }
    if at_b {
        short.push(SettleShortCause::PaidB { b });
    } else if fresh {
        short.push(SettleShortCause::NoEntriesTerm);
        if let Some(receipts) = measured.and_then(|f| f.evaluate_fixed_receipts.as_ref())
            && !receipts.iter().any(|(entries, steps)| *entries >= call.m && *steps <= call.steps)
        {
            short.push(SettleShortCause::OutsideMeasuredReceipts);
        }
    }
    if call.parents > 0 {
        short.push(SettleShortCause::ParentPools);
    }
    match measured {
        None => short.push(SettleShortCause::NoMeasuredFigures),
        Some(f) => {
            let pays = |unit: SettleUnit| units.iter().any(|(u, _, count)| *u == unit && !count.is_zero());
            let mut below = vec![];
            let mut compare = |applies: bool, name: &'static str, copy: u64, measured: Option<u64>| {
                if let Some(measured) = measured
                    && applies
                    && copy < measured
                    && !below.iter().any(|(n, _, _)| *n == name)
                {
                    below.push((name, copy, measured));
                }
            };
            // The figures that pay a unit of the call. At `A > B` the one
            // `Evaluate` unit is paid at the gas `B` in place of
            // `evaluateFixed`, so `evaluateFixed` pays no unit then.
            compare(fresh && !at_b, "evaluateFixed", gas.evaluate_fixed, Some(f.evaluate_fixed));
            compare(pays(SettleUnit::EvaluateSteps), "evaluateStep", gas.evaluate_step, Some(f.evaluate_step));
            compare(pays(SettleUnit::MemoHit), "memoHit", gas.memo_hit, Some(f.memo_hit));
            compare(
                pays(SettleUnit::MemoCheck),
                "memoCheckEntry",
                gas.memo_check_entry,
                Some(f.stepped.memo_check_entry),
            );
            compare(pays(SettleUnit::ForwardInCall), "forwardInCall", gas.forward_in_call, Some(f.forward_in_call));
            // At `A > B`, the figures that `B` multiplies by a number above
            // 0: `begin` by 1, `answerWord` by `w`, `memoCheckEntry` by `m'`
            // and `step` by `s`.
            let m_checked = call.m <= U256::from(gas.memo_check_max_entries) && !call.m.is_zero();
            compare(at_b, "begin", gas.begin, f.stepped.begin);
            compare(at_b && call.answer_words > 0, "answerWord", gas.answer_word, Some(f.stepped.answer_word));
            compare(at_b && m_checked, "memoCheckEntry", gas.memo_check_entry, Some(f.stepped.memo_check_entry));
            compare(at_b && call.steps > 0, "step", gas.step, f.stepped.step);
            if !below.is_empty() {
                short.push(SettleShortCause::BelowMeasured(below));
            }
        }
    }
    short.push(SettleShortCause::L1AndTransfers);
    SettleCallPayment { units, gas: paid, short: Some(short) }
}

/// The sentence of each cause of [`SettleShortCause`], as `STEPS.md`
/// section 13.12, "The payment of a settling call", gives it.
pub fn settle_short_cause_text(cause: &SettleShortCause) -> String {
    match cause {
        SettleShortCause::RunUnpaid => "begin has run and firstStepFound() is false: the run is paid nothing".to_string(),
        SettleShortCause::PaidB { b } => format!(
            "begin has not run, the memo has no record of the key, and A is more than B: the run is paid the gas B = {b}, which can be less than the gas of the run"
        ),
        SettleShortCause::NoEntriesTerm => "begin has not run, the memo has no record of the key, and A is at most B: A has no term for the entries of the list, so the run of a list that was not measured can be paid for less gas than it uses (STEPS.md section 13.10, the run is paid on one route only)".to_string(),
        SettleShortCause::OutsideMeasuredReceipts => "the list is outside the measured receipts of evaluateFixed".to_string(),
        SettleShortCause::ParentPools => "the call names one or more parent pools: each forward calls rule on the Pools contract of its pool, so the gas of that rule call is set by the code of that Pools contract, and the settling call is paid no ForwardInCall for a parent pool that it skips, also when the rule call of that pool uses gas before it fails".to_string(),
        SettleShortCause::NoMeasuredFigures => short_cause_text(&ShortCause::NoMeasuredFigures),
        SettleShortCause::BelowMeasured(below) => short_cause_text(&ShortCause::BelowMeasured(below.clone())),
        SettleShortCause::L1AndTransfers => "the estimate includes L1 data gas, which the figures can fail to cover at current L1 prices, and token-transfer gas changes with the balances of the sender and of the funds (STEPS.md section 13.7)".to_string(),
    }
}

/// The kind, qualifier and verdict places of the class index `c` for the
/// lengths `Q` and `V` (`FORMAT.md`, section 17.1: `c = (k × Q + q) × V +
/// v`).
pub fn class_places(c: usize, q: usize, v: usize) -> (usize, usize, usize) {
    let qv = q.saturating_mul(v).max(1);
    (c / qv, (c / v.max(1)) % q.max(1), c % v.max(1))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::abi::Pool;
    use ::tally::{LabelLists, Maps};
    use alloy::sol_types::SolValue;

    fn label(s: &str) -> Key {
        form::keccak256(s.as_bytes())
    }

    /// A rule set of the mode `Sorted`: kinds Red and Green, the qualifier
    /// Light, the verdicts Yes, No, Void and Open; the maps read Yes, No and
    /// Void as the outcomes 1, 2 and 3, and Open as the unruled label.
    fn rule_set() -> RuleSet {
        let verdicts = vec![label("Yes"), label("No"), label("Void"), label("Open")];
        let verdict_labels = vec![label("Yes"), label("No"), label("Void")];
        let outcome_of = vec![1, 2, 3];
        RuleSet {
            mode: Mode::Sorted,
            keep_kind: true,
            keep_qualifier: true,
            reading_of: ::tally::reading_of(&verdicts, &verdict_labels, &outcome_of, &label("Open")),
            lists: LabelLists { kinds: vec![label("Red"), label("Green")], qualifiers: vec![label("Light")], verdicts },
            maps: Maps {
                kind_words: vec![label("Red"), label("Green")],
                qualifier_words: vec![label("Light")],
                verdict_labels,
                outcome_of,
                unruled_label: label("Open"),
            },
            evaluator: [0xe0; 20],
            evaluator_code_hash: keccak256([0x60u8, 0x00]).0,
            declaration: label("declaration"),
            entry_key: label("entry"),
            counts_key: [0; 32],
            cap: eval::U256::ZERO,
            run_labels: eval::RunLabels {
                cell: label("Cell"),
                end: label("End"),
                record: label("Record"),
                zero: label("Zero"),
                succ: label("Succ"),
            },
        }
    }

    /// The figures of the example of `STEPS.md` section 13.10 for the run
    /// in steps, and figures chosen for the test for the run by
    /// `evaluate`.
    fn gas_table() -> GasTable {
        GasTable {
            read_part: 23_192,
            class_word_touched: 5_000,
            class_word_first: 20_000,
            read_call: 60_000,
            read_call_min_parts: 0,
            evaluate_fixed: 134_613,
            evaluate_step: 3_716,
            memo_hit: 100_000,
            begin: 361_000,
            answer_word: 22_100,
            step: 2_572,
            step_call: 192_695,
            step_call_min_steps: 0,
            forward: 138_996,
            forward_in_call: 88_481,
            memo_check_entry: 0,
            memo_check_max_entries: 0,
        }
    }

    #[test]
    fn the_stepped_amount_is_the_example_of_steps_13_10() {
        let g = gas_table();
        assert_eq!(stepped_gas(&g, 10, 3, U256::from(3u8)), U256::from(2_379_970u64));
        let g = GasTable { step_call_min_steps: 3, ..g };
        assert_eq!(stepped_gas(&g, 10, 3, U256::from(3u8)), U256::from(838_410u64));
    }

    #[test]
    fn the_memo_check_counts_only_up_to_its_most_entries() {
        let g = GasTable { memo_check_entry: 100, memo_check_max_entries: 5, ..gas_table() };
        let base = stepped_gas(&GasTable { memo_check_entry: 0, ..g }, 10, 3, U256::from(5u8));
        assert_eq!(stepped_gas(&g, 10, 3, U256::from(5u8)), base + U256::from(500u16));
        assert_eq!(stepped_gas(&g, 10, 3, U256::from(6u8)), base);
    }

    #[test]
    fn the_route_is_evaluate_when_the_memo_holds_a_record_above_the_crossover() {
        // stepCallMinSteps 6,000: d = 12,000. At 10,000 steps, A =
        // 134,613 + 3,716 × 10,000 = 37,294,613 and B = 361,000 + 22,100 ×
        // 8 + 192,695 + 2,572 × 10,000 = 26,450,495, so the list is above
        // the crossover.
        let g = GasTable { step_call_min_steps: 6_000, ..gas_table() };
        let (s, w, m) = (10_000, 8, U256::from(8u8));
        assert_eq!(evaluate_gas(&g, s), U256::from(37_294_613u64));
        assert_eq!(stepped_gas(&g, s, w, m), U256::from(26_450_495u64));
        assert_eq!(select_route(&g, false, false, false, s, w, m), Route::Steps);
        assert_eq!(select_route(&g, true, false, false, s, w, m), Route::Evaluate);
        // After begin, a record that the first step call found wins.
        assert_eq!(select_route(&g, true, true, true, s, w, m), Route::Evaluate);
        // After begin, a record that the first step call did not find (one
        // written after begin) does not win: the run goes on in steps.
        assert_eq!(select_route(&g, true, true, false, s, w, m), Route::Steps);
        // After begin, firstStepFound() decides alone, whatever the tool's
        // read of the record.
        assert_eq!(select_route(&g, false, true, true, s, w, m), Route::Evaluate);
        // Below the crossover: 100 steps give A = 506,213 and B = 987,695.
        assert_eq!(select_route(&g, false, false, false, 100, w, m), Route::Evaluate);
        // Once begin has run and the first step call found no record, the
        // run goes on in steps.
        assert_eq!(select_route(&g, false, true, false, 100, w, m), Route::Steps);
    }

    #[test]
    fn the_route_is_evaluate_before_begin_when_the_copy_step_is_0() {
        // step 0 and evaluateFixed above B: A > B, but the copy's step 0
        // pays no gas for a step, so the route is settle.
        let g = GasTable { step: 0, evaluate_fixed: 100_000_000, ..gas_table() };
        let (s, w, m) = (10, 3, U256::from(3u8));
        assert!(evaluate_gas(&g, s) > stepped_gas(&g, s, w, m));
        assert_eq!(select_route(&g, false, false, false, s, w, m), Route::Evaluate);
        // The other items of the route do not change with step 0.
        assert_eq!(select_route(&g, true, false, false, s, w, m), Route::Evaluate);
        assert_eq!(select_route(&g, false, true, false, s, w, m), Route::Steps);
        assert_eq!(select_route(&g, false, true, true, s, w, m), Route::Evaluate);
        // With step 1 and the same figures, A > B gives the route step.
        let g = GasTable { step: 1, ..g };
        assert!(evaluate_gas(&g, s) > stepped_gas(&g, s, w, m));
        assert_eq!(select_route(&g, false, false, false, s, w, m), Route::Steps);
    }

    fn later(steps: u64) -> StepCallShape {
        StepCallShape { first: false, ends: false, steps, answer_words: 3, m: U256::from(3u8) }
    }

    fn first(steps: u64, m: u64) -> StepCallShape {
        StepCallShape { first: true, ends: false, steps, answer_words: 3, m: U256::from(m) }
    }

    /// Measured figures at or below each figure of [`gas_table`].
    fn measured() -> MeasuredStepFigures {
        MeasuredStepFigures {
            begin: Some(1),
            answer_word: 1,
            memo_check_entry: 0,
            step: Some(1),
            memo_check_max_entries: 0,
        }
    }

    fn short_of(p: StepCallPayment) -> Vec<ShortCause> {
        match p {
            StepCallPayment::Paid { short: Some(short), .. } => short,
            other => panic!("not short: {other:?}"),
        }
    }

    #[test]
    fn the_units_of_a_step_call_are_those_of_steps_13_12() {
        let g = GasTable { memo_check_entry: 7, memo_check_max_entries: 5, step_call_min_steps: 4, ..gas_table() };
        let one = U256::from(1u8);
        // A first step call of 0 steps with m 3: EvalSteps 0, Begin,
        // AnswerWords 3, StepCall and MemoCheck 3. Gas: 361,000 + 22,100 × 3
        // + 192,695 + 7 × 3 = 620,016.
        let p = step_call_payment(&g, &first(0, 3), false, false, None, 1);
        assert_eq!(
            p,
            StepCallPayment::Paid {
                units: vec![
                    (StepUnit::EvalSteps, 2_572, U256::ZERO),
                    (StepUnit::Begin, 361_000, one),
                    (StepUnit::AnswerWords, 22_100, U256::from(3u8)),
                    (StepUnit::StepCall, 192_695, one),
                    (StepUnit::MemoCheck, 7, U256::from(3u8)),
                ],
                gas: U256::from(620_016u64),
                short: None,
            }
        );
        // m above the copy's memoCheckMaxEntries: no MemoCheck.
        let StepCallPayment::Paid { units, .. } = step_call_payment(&g, &first(0, 6), false, false, None, 1) else {
            panic!()
        };
        assert!(!units.iter().any(|(u, _, _)| *u == StepUnit::MemoCheck));
        // A later call of 4 steps: EvalSteps 4 and StepCall; of 3 steps:
        // EvalSteps 3 only; of 0 steps that ends the run: StepCall only.
        let StepCallPayment::Paid { units, gas, .. } = step_call_payment(&g, &later(4), false, false, None, 1) else {
            panic!()
        };
        assert_eq!(units, vec![(StepUnit::EvalSteps, 2_572, U256::from(4u8)), (StepUnit::StepCall, 192_695, one)]);
        assert_eq!(gas, U256::from(2_572u64 * 4 + 192_695));
        let StepCallPayment::Paid { units, .. } = step_call_payment(&g, &later(3), false, false, None, 1) else {
            panic!()
        };
        assert_eq!(units, vec![(StepUnit::EvalSteps, 2_572, U256::from(3u8))]);
        let ends = StepCallShape { ends: true, ..later(0) };
        let StepCallPayment::Paid { units, .. } = step_call_payment(&g, &ends, false, false, None, 1) else { panic!() };
        assert_eq!(units, vec![(StepUnit::EvalSteps, 2_572, U256::ZERO), (StepUnit::StepCall, 192_695, one)]);
        // stepCallMinSteps 0: a later call of 0 steps that does not end the
        // run is paid no StepCall.
        let g0 = GasTable { step_call_min_steps: 0, ..g };
        let StepCallPayment::Paid { units, gas, .. } = step_call_payment(&g0, &later(0), false, false, None, 0) else {
            panic!()
        };
        assert_eq!(units, vec![(StepUnit::EvalSteps, 2_572, U256::ZERO)]);
        assert_eq!(gas, U256::ZERO);
    }

    #[test]
    fn a_step_call_is_unpaid_only_in_the_two_cases_of_steps_13_12() {
        let g = GasTable { memo_check_max_entries: 5, ..gas_table() };
        // begin has run and firstStepFound() is true.
        assert_eq!(step_call_payment(&g, &later(3), true, false, None, u64::MAX), StepCallPayment::Unpaid);
        // A first step call with m at most memoCheckMaxEntries and a record.
        assert_eq!(step_call_payment(&g, &first(1, 5), false, true, None, u64::MAX), StepCallPayment::Unpaid);
        // A first step call above memoCheckMaxEntries does not check the
        // memo, so a record leaves it paid.
        assert!(matches!(step_call_payment(&g, &first(1, 6), false, true, None, 1), StepCallPayment::Paid { .. }));
        // A later call with a record and firstStepFound() false is paid.
        assert!(matches!(step_call_payment(&g, &later(3), false, true, None, 1), StepCallPayment::Paid { .. }));
    }

    #[test]
    fn no_cause_is_given_when_the_units_pay_at_least_the_estimate() {
        let g = gas_table();
        // 3 steps and StepCall: 2,572 × 3 + 192,695 = 200,411.
        let p = step_call_payment(&g, &later(3), false, false, None, 200_411);
        assert!(matches!(p, StepCallPayment::Paid { short: None, .. }), "{p:?}");
        let p = step_call_payment(&g, &later(3), false, false, None, 200_412);
        assert_eq!(short_of(p), vec![ShortCause::NoMeasuredFigures]);
    }

    #[test]
    fn each_cause_of_a_short_step_call_applies_under_its_condition() {
        let g = gas_table();
        let max = u64::MAX;
        // The copy's step is 0 and the call runs a step (alone, with a
        // measured step of 0).
        let g0 = GasTable { step: 0, ..g };
        let f = MeasuredStepFigures { step: Some(0), ..measured() };
        assert_eq!(
            short_of(step_call_payment(&g0, &later(3), false, false, Some(&f), max)),
            vec![ShortCause::StepZero]
        );
        // A later call of no step that does not end the run (alone).
        assert_eq!(
            short_of(step_call_payment(&g, &later(0), false, false, Some(&measured()), max)),
            vec![ShortCause::NoStepCall { ran_step: false }]
        );
        // Fewer than stepCallMinSteps steps: no StepCall, with the step
        // averaging of a call that runs a step.
        let g5 = GasTable { step_call_min_steps: 5, ..g };
        assert_eq!(
            short_of(step_call_payment(&g5, &later(3), false, false, Some(&measured()), max)),
            vec![ShortCause::NoStepCall { ran_step: true }, ShortCause::StepAverage]
        );
        // A call that ends the run is paid StepCall: no such cause.
        let ends = StepCallShape { ends: true, ..later(3) };
        assert_eq!(
            short_of(step_call_payment(&g5, &ends, false, false, Some(&measured()), max)),
            vec![ShortCause::StepAverage]
        );
        // The first step call and the copy's begin is 0.
        let gb = GasTable { begin: 0, ..g };
        let fb = MeasuredStepFigures { begin: Some(0), ..measured() };
        assert_eq!(
            short_of(step_call_payment(&gb, &first(0, 0), false, false, Some(&fb), max)),
            vec![ShortCause::BeginZero, ShortCause::FirstNoStepOtherGas]
        );
        assert_eq!(
            short_of(step_call_payment(&gb, &first(0, 0), false, false, None, max)),
            vec![ShortCause::BeginZero, ShortCause::NoMeasuredFigures]
        );
        // The measured figures give no begin (alone on a first step call of
        // no step).
        let nb = MeasuredStepFigures { begin: None, ..measured() };
        assert_eq!(
            short_of(step_call_payment(&g, &first(0, 0), false, false, Some(&nb), max)),
            vec![ShortCause::NoMeasuredBegin]
        );
        // The measured figures give no step (alone on a later call of 3
        // steps); not with the copy's step 0, and not on a call of no step.
        let ns = MeasuredStepFigures { step: None, ..measured() };
        assert_eq!(
            short_of(step_call_payment(&g, &later(3), false, false, Some(&ns), max)),
            vec![ShortCause::NoMeasuredStep]
        );
        assert_eq!(
            short_of(step_call_payment(&g0, &later(3), false, false, Some(&ns), max)),
            vec![ShortCause::StepZero]
        );
        assert_eq!(
            short_of(step_call_payment(&g, &later(0), false, false, Some(&ns), max)),
            vec![ShortCause::NoStepCall { ran_step: false }]
        );
        // No measured figures (alone).
        assert_eq!(
            short_of(step_call_payment(&g, &later(3), false, false, None, max)),
            vec![ShortCause::NoMeasuredFigures]
        );
        // A figure below the measured figure (alone).
        let fs = MeasuredStepFigures { step: Some(3_000), ..measured() };
        assert_eq!(
            short_of(step_call_payment(&g, &later(3), false, false, Some(&fs), max)),
            vec![ShortCause::BelowMeasured(vec![("step", 2_572, 3_000)])]
        );
        // A measured step above the copy's on a call of no step pays no
        // EvalSteps unit, so it is not listed.
        assert_eq!(
            short_of(step_call_payment(&g, &later(0), false, false, Some(&fs), max)),
            vec![ShortCause::NoStepCall { ran_step: false }]
        );
        // Each figure below on a first step call of 1 step with m 2: all
        // four, in the order of the words.
        let gm = GasTable { memo_check_entry: 10, memo_check_max_entries: 5, ..g };
        let all = MeasuredStepFigures {
            begin: Some(400_000),
            answer_word: 30_000,
            memo_check_entry: 11,
            step: Some(3_000),
            memo_check_max_entries: 5,
        };
        assert_eq!(
            short_of(step_call_payment(&gm, &first(1, 2), false, false, Some(&all), max)),
            vec![ShortCause::BelowMeasured(vec![
                ("begin", 361_000, 400_000),
                ("answerWord", 22_100, 30_000),
                ("memoCheckEntry", 10, 11),
                ("step", 2_572, 3_000),
            ])]
        );
        // m 0 pays no MemoCheck unit, so memoCheckEntry is not listed.
        assert_eq!(
            short_of(step_call_payment(&gm, &first(1, 0), false, false, Some(&all), max)),
            vec![ShortCause::BelowMeasured(vec![
                ("begin", 361_000, 400_000),
                ("answerWord", 22_100, 30_000),
                ("step", 2_572, 3_000),
            ])]
        );
        // m above the measured memoCheckMaxEntries, at most the copy's.
        let fm = MeasuredStepFigures { memo_check_max_entries: 2, ..measured() };
        assert_eq!(
            short_of(step_call_payment(&gm, &first(0, 4), false, false, Some(&fm), max)),
            vec![ShortCause::MAboveMeasured { measured: 2 }, ShortCause::FirstNoStepOtherGas]
        );
        // m above the copy's memoCheckMaxEntries: no memo check, no cause.
        assert_eq!(
            short_of(step_call_payment(&gm, &first(0, 6), false, false, Some(&fm), max)),
            vec![ShortCause::FirstNoStepOtherGas]
        );
        // No figure below: a first step call of 1 step gets the averaging of
        // step; a later call of steps too; with a figure below, neither.
        assert_eq!(
            short_of(step_call_payment(&g, &first(1, 0), false, false, Some(&measured()), max)),
            vec![ShortCause::StepAverage]
        );
        assert_eq!(
            short_of(step_call_payment(&g, &later(3), false, false, Some(&measured()), max)),
            vec![ShortCause::StepAverage]
        );
        assert_eq!(
            short_of(step_call_payment(&g, &first(0, 0), false, false, Some(&measured()), max)),
            vec![ShortCause::FirstNoStepOtherGas]
        );
        // The copy's step 0 with a measured step above 0 on a call of steps:
        // step 0 and the figure below, no averaging.
        assert_eq!(
            short_of(step_call_payment(&g0, &later(3), false, false, Some(&measured()), max)),
            vec![ShortCause::StepZero, ShortCause::BelowMeasured(vec![("step", 0, 1)])]
        );
        // With no measured figures, the copy's step 0, a first call of 2
        // steps and begin 0: three causes.
        let gz = GasTable { step: 0, begin: 0, ..g };
        assert_eq!(
            short_of(step_call_payment(&gz, &first(2, 0), false, false, None, max)),
            vec![ShortCause::StepZero, ShortCause::BeginZero, ShortCause::NoMeasuredFigures]
        );
        // Each cause has a sentence.
        for cause in [
            ShortCause::StepZero,
            ShortCause::NoStepCall { ran_step: true },
            ShortCause::NoStepCall { ran_step: false },
            ShortCause::BeginZero,
            ShortCause::NoMeasuredBegin,
            ShortCause::NoMeasuredStep,
            ShortCause::NoMeasuredFigures,
            ShortCause::BelowMeasured(vec![("step", 0, 1)]),
            ShortCause::MAboveMeasured { measured: 2 },
            ShortCause::FirstNoStepOtherGas,
            ShortCause::StepAverage,
        ] {
            assert!(!short_cause_text(&cause).is_empty());
        }
        assert!(short_cause_text(&ShortCause::BelowMeasured(vec![("step", 0, 1)])).ends_with("step 0 (measured 1)"));
    }

    #[test]
    fn the_first_count_of_the_settle_search() {
        let g = gas_table();
        // No parent pool: 0.
        assert_eq!(settle_first_count(0, 100, 1_000_000, &g), 0);
        // forwardInCall 0: n − 1.
        let free = GasTable { forward_in_call: 0, ..g };
        assert_eq!(settle_first_count(10, 100, 1_000_000, &free), 9);
        // (cap − e) / forwardInCall below n − 1: 1,000,000 − 100,000 is
        // 900,000, and 900,000 / 88,481 is 10.
        assert_eq!(settle_first_count(50, 100_000, 1_000_000, &g), 10);
        // (cap − e) / forwardInCall above n − 1: n − 1.
        assert_eq!(settle_first_count(4, 100_000, 1_000_000, &g), 3);
        // e above the cap: 0.
        assert_eq!(settle_first_count(4, 2_000_000, 1_000_000, &g), 0);
    }

    #[test]
    fn the_settle_search_halves_down_from_the_first_count() {
        use crate::chain::Estimated;
        use std::cell::RefCell;
        let g = gas_table();
        // settle with k parent pools: 100,000 + 100,000 × k gas; the cap
        // 1,000,000 fits k up to 9.
        let cap = 1_000_000;
        let run = |n: usize, cost: &dyn Fn(usize) -> Estimated| {
            let asked = RefCell::new(vec![]);
            let fit = crate::chain::block_on(settle_search(n, cap, &g, |k| {
                asked.borrow_mut().push(k);
                std::future::ready(Ok(cost(k)))
            }))
            .unwrap();
            (fit, asked.into_inner())
        };
        let linear = |k: usize| Estimated::Gas(100_000 + 100_000 * k as u64);
        // All fit.
        assert_eq!(run(5, &linear), (SettleFit::All { gas: 600_000 }, vec![5]));
        // 50 do not fit; e = 100,000; the first count is
        // floor(900,000 / 88,481) = 10, which does not fit; 5 fits.
        assert_eq!(run(50, &linear), (SettleFit::First { k: 5, gas: 600_000, refused: None }, vec![50, 0, 10, 5]));
        // Only settle with no parent pool fits: k goes 1 and then 0, and at
        // 0 there is no further estimate.
        let failure = crate::chain::CallFailure { revert: Bytes::new(), message: "out of gas".to_string() };
        let one = |k: usize| if k == 0 { Estimated::Gas(900_000) } else { Estimated::Failed(failure.clone()) };
        assert_eq!(run(3, &one), (SettleFit::First { k: 0, gas: 900_000, refused: None }, vec![3, 0, 1]));
        // settle with no parent pool does not fit.
        let none = |_: usize| Estimated::Gas(2_000_000);
        let (fit, asked) = run(3, &none);
        assert!(matches!(fit, SettleFit::NoneFits { .. }));
        assert_eq!(asked, vec![3, 0]);
        // With n equal to 0, the first estimate is that of no parent pool.
        let (fit, asked) = run(0, &none);
        assert!(matches!(fit, SettleFit::NoneFits { .. }));
        assert_eq!(asked, vec![0]);
    }

    /// The answers to the estimate of settle with no parent pool (STEPS.md
    /// section 13.12, the route settle): an estimate above the gas cap and a
    /// call failure (a revert, with or without revert data, or out of gas)
    /// do not fit; an error answer that is not a call failure gives "not
    /// known", with the node's message; "no such method" and no answer are
    /// errors. An error answer that is not a call failure to the estimate
    /// with parent pools is still a size that does not fit.
    #[test]
    fn an_error_answer_to_the_estimate_of_settle_with_no_parent_pool_is_not_known() {
        use crate::chain::{CallFailure, Estimated};
        use std::cell::RefCell;
        let g = gas_table();
        let cap = 1_000_000;
        let run = |n: usize, answer: &dyn Fn(usize) -> Result<Estimated>| {
            let asked = RefCell::new(vec![]);
            let fit = crate::chain::block_on(settle_search(n, cap, &g, |k| {
                asked.borrow_mut().push(k);
                std::future::ready(answer(k))
            }));
            (fit, asked.into_inner())
        };
        for n in [0, 3] {
            // An estimate above the gas cap, with all n parent pools and with
            // none.
            let (fit, asked) = run(n, &|_| Ok(Estimated::Gas(2_000_000)));
            assert_eq!(
                fit.unwrap(),
                SettleFit::NoneFits { why: "its estimate 2000000 is more than the gas cap 1000000".to_string() }
            );
            assert_eq!(asked, if n == 0 { vec![0] } else { vec![3, 0] });
            // A call failure: a revert with revert data, a revert or another
            // failure with none (out of gas comes as a failure with no data).
            // With no revert data, the node's message is the cause.
            let no_data = "no revert data; the node's message: gas limit too high";
            for (revert, why) in [(vec![0x12, 0x34], "0x1234"), (vec![], no_data)] {
                let failure = CallFailure { revert: revert.into(), message: "gas limit too high".to_string() };
                let (fit, _) = run(n, &|_| Ok(Estimated::Failed(failure.clone())));
                assert_eq!(fit.unwrap(), SettleFit::NoneFits { why: why.to_string() });
            }
            // An error answer that is not a call failure: not known, with the
            // node's message, and no further estimate.
            let message = "error code -32000: header not found";
            let (fit, asked) = run(n, &|_| Ok(Estimated::Refused(message.to_string())));
            assert_eq!(fit.unwrap(), SettleFit::NotKnown { message: message.to_string() });
            assert_eq!(asked, if n == 0 { vec![0] } else { vec![3, 0] });
            // No such method, or no answer: an error.
            let (fit, _) = run(n, &|_| Err(anyhow!("no such method")));
            assert!(fit.is_err());
        }
        // The node refuses settle with all three parent pools and estimates
        // settle with none within the cap: the refusal of the larger call is
        // a size that does not fit, and the search goes on. The result gives
        // the smallest count refused, and the node's message.
        let (fit, asked) =
            run(3, &|k| Ok(if k == 0 { Estimated::Gas(900_000) } else { Estimated::Refused("too large".to_string()) }));
        let refused = Some((1, "too large".to_string()));
        assert_eq!(fit.unwrap(), SettleFit::First { k: 0, gas: 900_000, refused });
        assert_eq!(asked, vec![3, 0, 1]);
    }

    #[test]
    fn the_route_at_the_crossover_is_evaluate() {
        // A = B: the run by evaluate is paid A, and it is one call.
        let g = GasTable {
            evaluate_fixed: 10,
            evaluate_step: 2,
            begin: 10,
            answer_word: 0,
            step: 1,
            step_call: 1,
            step_call_min_steps: 0,
            ..gas_table()
        };
        // A = 10 + 2s; B = 10 + s + s = 10 + 2s.
        assert_eq!(evaluate_gas(&g, 7), stepped_gas(&g, 7, 0, U256::ZERO));
        assert_eq!(select_route(&g, false, false, false, 7, 0, U256::ZERO), Route::Evaluate);
    }

    #[test]
    fn the_gas_amounts_of_the_largest_figures_do_not_panic() {
        let g = GasTable::from_fields([u64::MAX; 17]);
        let m = U256::from(u64::MAX);
        let a = evaluate_gas(&g, u64::MAX);
        let b = stepped_gas(&g, u64::MAX, u128::MAX, m);
        assert_eq!(a, U256::from(u64::MAX) + U256::from(u64::MAX) * U256::from(u64::MAX));
        assert!(b > a);
        assert_eq!(select_route(&g, false, false, false, u64::MAX, u128::MAX, m), Route::Evaluate);
        // A list longer than memoCheckMaxEntries adds no memo check.
        assert!(stepped_gas(&g, 1, 0, U256::MAX) < stepped_gas(&g, 1, 0, m));
    }

    fn pool(judge: Address, content: B256, outcome: u8, lock: u64, rule_by: u64) -> Pool {
        Pool {
            judge,
            lock,
            outcome,
            yesOnly: Address::ZERO,
            ruleBy: rule_by,
            noOnly: Address::ZERO,
            yes: 0,
            no: 0,
            judgeFee: 0,
            stakeMin: 0,
            remaining: 0,
            basis: 0,
            space: B256::ZERO,
            rules: B256::ZERO,
            content,
        }
    }

    #[test]
    fn settle_names_every_parent_whose_forward_window_is_open_and_no_other() {
        let copy = Address::with_last_byte(0xc0);
        let content = B256::repeat_byte(7);
        let pools = Address::with_last_byte(0x90);
        let other = Address::with_last_byte(0x91);
        let now = 100;
        let found = vec![
            // Open: the outcome is None and lock <= now < ruleBy.
            ParentPool {
                pools,
                id: U256::from(1u8),
                pool: pool(copy, content, 0, 50, 200),
                open: true,
                balance: U256::ZERO,
            },
            // Closed: not locked yet.
            ParentPool {
                pools,
                id: U256::from(2u8),
                pool: pool(copy, content, 0, 150, 200),
                open: false,
                balance: U256::ZERO,
            },
            // Closed: the forward window ended.
            ParentPool {
                pools,
                id: U256::from(3u8),
                pool: pool(copy, content, 0, 10, 100),
                open: false,
                balance: U256::ZERO,
            },
            // Closed: already ruled.
            ParentPool {
                pools,
                id: U256::from(4u8),
                pool: pool(copy, content, 1, 50, 200),
                open: false,
                balance: U256::ZERO,
            },
            // Not a parent: another judge.
            ParentPool {
                pools,
                id: U256::from(5u8),
                pool: pool(other, content, 0, 50, 200),
                open: true,
                balance: U256::ZERO,
            },
            // Not a parent: another content.
            ParentPool {
                pools,
                id: U256::from(6u8),
                pool: pool(copy, B256::repeat_byte(8), 0, 50, 200),
                open: true,
                balance: U256::ZERO,
            },
            // Open, on another Pools contract.
            ParentPool {
                pools: other,
                id: U256::from(1u8),
                pool: pool(copy, content, 0, 100, 101),
                open: true,
                balance: U256::ZERO,
            },
            // The first pool again: named once.
            ParentPool {
                pools,
                id: U256::from(1u8),
                pool: pool(copy, content, 0, 50, 200),
                open: true,
                balance: U256::ZERO,
            },
        ];
        let fin = End::Final { verdict: 0, outcome: 1 };
        assert_eq!(
            settle_parents(None, &found, copy, content, now, fin),
            vec![(pools, U256::from(1u8)), (other, U256::from(1u8))]
        );
        for cause in [CAUSE_STUCK, CAUSE_UNRULED, CAUSE_UNMAPPED] {
            assert!(settle_parents(None, &found, copy, content, now, End::Undecided { cause }).is_empty());
            let given = [(pools, U256::from(2u8))];
            assert!(settle_parents(Some(&given), &found, copy, content, now, End::Undecided { cause }).is_empty());
        }
        let given = [(pools, U256::from(2u8)), (pools, U256::from(9u8)), (pools, U256::from(2u8))];
        assert_eq!(
            settle_parents(Some(&given), &found, copy, content, now, fin),
            vec![(pools, U256::from(2u8)), (pools, U256::from(9u8))]
        );
        assert!(settle_parents(None, &[], copy, content, now, fin).is_empty());
    }

    #[test]
    fn the_end_is_that_of_section_6_1() {
        let rs = rule_set();
        assert_eq!(end_of(&rs, false, &[0; 32]), End::Undecided { cause: CAUSE_STUCK });
        assert_eq!(end_of(&rs, true, &label("Open")), End::Undecided { cause: CAUSE_UNRULED });
        assert_eq!(end_of(&rs, true, &label("Blue")), End::Undecided { cause: CAUSE_UNMAPPED });
        assert_eq!(end_of(&rs, true, &label("No")), End::Final { verdict: 1, outcome: 2 });
        // Labels [X, X] with the outcomes [None, Yes]: the lowest verdict
        // decides, and its outcome is None.
        let mut rs2 = rule_set();
        rs2.maps.verdict_labels = vec![label("Yes"), label("Yes")];
        rs2.maps.outcome_of = vec![0, 1];
        assert_eq!(end_of(&rs2, true, &label("Yes")), End::Undecided { cause: CAUSE_UNMAPPED });
        let record =
            Record { recorded: true, status: abi::RUN_VALUE, result: B256::from(label("Void")), steps: U256::ZERO };
        assert_eq!(end_of_record(&rs, &record), End::Final { verdict: 2, outcome: 3 });
        let stuck = Record { status: 4, ..record };
        assert_eq!(end_of_record(&rs, &stuck), End::Undecided { cause: CAUSE_STUCK });
    }

    /// A settling call with `w` 3: `begin` has run (`begun`),
    /// `firstStepFound()` (`found`), the memo's record (`recorded`), the
    /// steps `s` of the reference evaluator, `m` and the named parent pools.
    fn settling(begun: bool, found: bool, recorded: bool, steps: u64, m: u64, parents: usize) -> SettleCallShape {
        SettleCallShape { begun, first_step_found: found, recorded, steps, answer_words: 3, m: U256::from(m), parents }
    }

    /// Measured figures at or below each figure of [`gas_table`], with no
    /// receipts of `evaluateFixed`.
    fn measured_settle() -> MeasuredSettleFigures {
        MeasuredSettleFigures {
            evaluate_fixed: 1,
            evaluate_step: 1,
            memo_hit: 1,
            forward_in_call: 1,
            stepped: measured(),
            evaluate_fixed_receipts: None,
        }
    }

    fn settle_short(p: SettleCallPayment) -> Vec<SettleShortCause> {
        p.short.unwrap_or_else(|| panic!("not short: {:?}", p.units))
    }

    #[test]
    fn the_units_of_a_settling_call_are_those_of_steps_13_12() {
        let g = GasTable { memo_check_entry: 7, memo_check_max_entries: 2, ..gas_table() };
        let one = U256::from(1u8);
        let forwards = (SettleUnit::ForwardInCall, U256::from(88_481u64), U256::from(2u8));
        for parents in [0, 2] {
            let with = |run: Vec<(SettleUnit, U256, U256)>| {
                let mut units = if parents == 2 { vec![forwards] } else { vec![] };
                units.extend(run);
                units
            };
            // begin has not run, no record, A at most B: Evaluate and
            // EvaluateSteps for s. A = 134,613 + 3,716 × 10 = 171,773; B =
            // 361,000 + 22,100 × 3 + 0 + 192,695 × 10 + 2,572 × 10 =
            // 2,379,970 (m 3 is above memoCheckMaxEntries 2, so m' is 0).
            let p = settle_call_payment(&g, &settling(false, false, false, 10, 3, parents), None, 1);
            assert_eq!(
                p.units,
                with(vec![
                    (SettleUnit::Evaluate, U256::from(134_613u64), one),
                    (SettleUnit::EvaluateSteps, U256::from(3_716u64), U256::from(10u8)),
                ])
            );
            // A more than B: one Evaluate at the gas B, kept as a 256-bit
            // number above 2^64: with begin 0, answerWord 0, step 0 and
            // stepCall and evaluateStep 2^64 − 1, B = (2^64 − 1) × 10 and A
            // = 134,613 + B.
            let gb = GasTable { begin: 0, answer_word: 0, step: 0, step_call: u64::MAX, evaluate_step: u64::MAX, ..g };
            let b = U256::from(u64::MAX) * U256::from(10u8);
            assert!(b > U256::from(u64::MAX));
            let p = settle_call_payment(&gb, &settling(false, false, false, 10, 3, parents), None, 1);
            assert_eq!(p.units, with(vec![(SettleUnit::Evaluate, b, one)]));
            // begin has not run and the memo has a record: MemoHit and
            // MemoCheck for m, also with m above memoCheckMaxEntries.
            let memo = with(vec![
                (SettleUnit::MemoHit, U256::from(100_000u64), one),
                (SettleUnit::MemoCheck, U256::from(7u8), U256::from(5u8)),
            ]);
            assert_eq!(settle_call_payment(&g, &settling(false, false, true, 0, 5, parents), None, 1).units, memo);
            // begin has run and firstStepFound() is true: the same units.
            assert_eq!(settle_call_payment(&g, &settling(true, true, true, 0, 5, parents), None, 1).units, memo);
            // begin has run and firstStepFound() is false: no unit for the
            // run, also with a record.
            assert_eq!(
                settle_call_payment(&g, &settling(true, false, true, 10, 5, parents), None, 1).units,
                with(vec![])
            );
            assert_eq!(
                settle_call_payment(&g, &settling(true, false, false, 10, 5, parents), None, 1).units,
                with(vec![])
            );
        }
    }

    #[test]
    fn the_gas_of_the_units_of_a_settling_call() {
        let g = gas_table();
        // 171,773 for the run and 88,481 × 2 for the forwards.
        let p = settle_call_payment(&g, &settling(false, false, false, 10, 3, 2), None, 1);
        assert_eq!(p.gas, U256::from(171_773u64 + 2 * 88_481));
        // MemoHit and MemoCheck: 100,000 + 7 × 4.
        let gm = GasTable { memo_check_entry: 7, ..g };
        assert_eq!(
            settle_call_payment(&gm, &settling(false, false, true, 0, 4, 0), None, 1).gas,
            U256::from(100_028u64)
        );
        // No unit: 0.
        assert_eq!(settle_call_payment(&g, &settling(true, false, false, 0, 4, 0), None, 1).gas, U256::ZERO);
        // A count of m at 2^256 − 1 makes the gas 2^256 − 1, with no panic.
        let huge = SettleCallShape { m: U256::MAX, ..settling(false, false, true, 0, 0, 2) };
        let p = settle_call_payment(&gm, &huge, None, u64::MAX);
        assert_eq!(p.gas, U256::MAX);
        assert!(p.short.is_none());
        // The largest figures and steps do not overflow.
        let gx = GasTable { evaluate_fixed: u64::MAX, evaluate_step: u64::MAX, forward_in_call: u64::MAX, ..g };
        let p = settle_call_payment(&gx, &settling(false, false, false, u64::MAX, 3, usize::MAX), None, 1);
        assert!(p.gas > U256::from(u64::MAX));
    }

    #[test]
    fn no_cause_is_given_when_a_settling_call_is_paid_at_least_the_estimate() {
        let g = gas_table();
        let call = settling(false, false, false, 10, 3, 2);
        let paid = 171_773u64 + 2 * 88_481;
        assert!(settle_call_payment(&g, &call, None, paid).short.is_none());
        assert!(settle_call_payment(&g, &call, None, paid - 1).short.is_none());
        assert_eq!(
            settle_short(settle_call_payment(&g, &call, None, paid + 1)),
            vec![
                SettleShortCause::NoEntriesTerm,
                SettleShortCause::ParentPools,
                SettleShortCause::NoMeasuredFigures,
                SettleShortCause::L1AndTransfers,
            ]
        );
    }

    #[test]
    fn each_cause_of_a_short_settling_call_applies_under_its_condition() {
        let g = gas_table();
        let max = u64::MAX;
        let f = measured_settle();
        // begin has run and firstStepFound() is false.
        assert_eq!(
            settle_short(settle_call_payment(&g, &settling(true, false, false, 10, 3, 0), Some(&f), max)),
            vec![SettleShortCause::RunUnpaid, SettleShortCause::L1AndTransfers]
        );
        // A more than B: B = 2,379,970.
        let gb = GasTable { evaluate_step: 1_000_000, ..g };
        assert_eq!(
            settle_short(settle_call_payment(&gb, &settling(false, false, false, 10, 3, 0), Some(&f), max)),
            vec![SettleShortCause::PaidB { b: U256::from(2_379_970u64) }, SettleShortCause::L1AndTransfers]
        );
        // A at most B.
        assert_eq!(
            settle_short(settle_call_payment(&g, &settling(false, false, false, 10, 3, 0), Some(&f), max)),
            vec![SettleShortCause::NoEntriesTerm, SettleShortCause::L1AndTransfers]
        );
        // The copy's step 0 with A at most B: the same cause.
        let g0 = GasTable { step: 0, ..g };
        assert_eq!(
            settle_short(settle_call_payment(&g0, &settling(false, false, false, 10, 3, 0), Some(&f), max)),
            vec![SettleShortCause::NoEntriesTerm, SettleShortCause::L1AndTransfers]
        );
        // The memo's record, with and without named parent pools.
        assert_eq!(
            settle_short(settle_call_payment(&g, &settling(false, false, true, 0, 3, 1), Some(&f), max)),
            vec![SettleShortCause::ParentPools, SettleShortCause::L1AndTransfers]
        );
        assert_eq!(
            settle_short(settle_call_payment(&g, &settling(false, false, true, 0, 3, 0), Some(&f), max)),
            vec![SettleShortCause::L1AndTransfers]
        );
        assert_eq!(
            settle_short(settle_call_payment(&g, &settling(true, true, true, 0, 3, 0), Some(&f), max)),
            vec![SettleShortCause::L1AndTransfers]
        );
        // No measured figures.
        assert_eq!(
            settle_short(settle_call_payment(&g, &settling(false, false, true, 0, 3, 0), None, max)),
            vec![SettleShortCause::NoMeasuredFigures, SettleShortCause::L1AndTransfers]
        );
        // A figure below the measured figure.
        let fm = MeasuredSettleFigures { memo_hit: 200_000, ..measured_settle() };
        assert_eq!(
            settle_short(settle_call_payment(&g, &settling(false, false, true, 0, 3, 0), Some(&fm), max)),
            vec![
                SettleShortCause::BelowMeasured(vec![("memoHit", 100_000, 200_000)]),
                SettleShortCause::L1AndTransfers
            ]
        );
        // Causes together, in the order of the words.
        assert_eq!(
            settle_short(settle_call_payment(&gb, &settling(false, false, false, 10, 3, 2), None, max)),
            vec![
                SettleShortCause::PaidB { b: U256::from(2_379_970u64) },
                SettleShortCause::ParentPools,
                SettleShortCause::NoMeasuredFigures,
                SettleShortCause::L1AndTransfers,
            ]
        );
        assert_eq!(
            settle_short(settle_call_payment(&g, &settling(true, false, true, 10, 3, 2), Some(&fm), max)),
            vec![SettleShortCause::RunUnpaid, SettleShortCause::ParentPools, SettleShortCause::L1AndTransfers]
        );
    }

    #[test]
    fn the_figures_below_the_measured_figures_of_a_settling_call() {
        let max = u64::MAX;
        let g = GasTable { memo_check_entry: 10, memo_check_max_entries: 5, ..gas_table() };
        // Every measured figure above the copy's.
        let high = MeasuredSettleFigures {
            evaluate_fixed: 200_000,
            evaluate_step: 4_000,
            memo_hit: 200_000,
            forward_in_call: 90_000,
            stepped: MeasuredStepFigures {
                begin: Some(400_000),
                answer_word: 30_000,
                memo_check_entry: 11,
                step: Some(3_000),
                memo_check_max_entries: 5,
            },
            evaluate_fixed_receipts: None,
        };
        let below = |gas: &GasTable, call: SettleCallShape, f: &MeasuredSettleFigures| {
            settle_short(settle_call_payment(gas, &call, Some(f), max))
                .into_iter()
                .find_map(|c| match c {
                    SettleShortCause::BelowMeasured(b) => Some(b),
                    _ => None,
                })
                .unwrap_or_default()
        };
        // A at most B: evaluateFixed and evaluateStep, and forwardInCall
        // with named parent pools; no figure of B and no memo figure.
        assert_eq!(
            below(&g, settling(false, false, false, 10, 3, 2), &high),
            vec![
                ("evaluateFixed", 134_613, 200_000),
                ("evaluateStep", 3_716, 4_000),
                ("forwardInCall", 88_481, 90_000)
            ]
        );
        // s 0: no evaluateStep; no parent pool: no forwardInCall.
        assert_eq!(below(&g, settling(false, false, false, 0, 3, 0), &high), vec![("evaluateFixed", 134_613, 200_000)]);
        // The memo's record: memoHit and memoCheckEntry; at m 0, memoHit
        // only.
        assert_eq!(
            below(&g, settling(false, false, true, 0, 3, 0), &high),
            vec![("memoHit", 100_000, 200_000), ("memoCheckEntry", 10, 11)]
        );
        assert_eq!(below(&g, settling(true, true, true, 0, 0, 0), &high), vec![("memoHit", 100_000, 200_000)]);
        // begin has run and firstStepFound() is false: no run figure.
        assert_eq!(below(&g, settling(true, false, false, 10, 3, 0), &high), vec![]);
        // A more than B: the figures that B multiplies by a number above 0,
        // and not evaluateFixed or evaluateStep. B = 361,000 + 22,100 × 3 +
        // 10 × 3 + 192,695 × 10 + 2,572 × 10, below A with evaluateStep
        // 1,000,000.
        let gb = GasTable { evaluate_step: 1_000_000, ..g };
        assert_eq!(
            below(&gb, settling(false, false, false, 10, 3, 2), &high),
            vec![
                ("forwardInCall", 88_481, 90_000),
                ("begin", 361_000, 400_000),
                ("answerWord", 22_100, 30_000),
                ("memoCheckEntry", 10, 11),
                ("step", 2_572, 3_000),
            ]
        );
        // w 0, m above memoCheckMaxEntries (m' 0) and s 0: begin only. With
        // begin 1,000, B = 1,000 is below A = 134,613.
        let g1 = GasTable { begin: 1_000, ..g };
        let call = SettleCallShape { answer_words: 0, ..settling(false, false, false, 0, 6, 0) };
        assert_eq!(below(&g1, call, &high), vec![("begin", 1_000, 400_000)]);
        // begin and step are omitted when the measured figures give none.
        let none = MeasuredSettleFigures {
            stepped: MeasuredStepFigures { begin: None, step: None, ..high.stepped },
            ..high.clone()
        };
        assert_eq!(
            below(&gb, settling(false, false, false, 10, 3, 0), &none),
            vec![("answerWord", 22_100, 30_000), ("memoCheckEntry", 10, 11)]
        );
        // Equal figures are not listed.
        let equal = MeasuredSettleFigures { memo_hit: 100_000, ..high };
        assert_eq!(below(&g, settling(false, false, true, 0, 0, 0), &equal), vec![]);
    }

    #[test]
    fn the_list_outside_the_measured_receipts_of_evaluate_fixed() {
        let g = gas_table();
        let max = u64::MAX;
        let with = |receipts: Option<Vec<(u64, u64)>>| MeasuredSettleFigures {
            evaluate_fixed_receipts: receipts
                .map(|r| r.into_iter().map(|(entries, steps)| (U256::from(entries), steps)).collect()),
            ..measured_settle()
        };
        // A at most B with s 10 and m 3.
        let call = settling(false, false, false, 10, 3, 0);
        let causes = |f: &MeasuredSettleFigures| settle_short(settle_call_payment(&g, &call, Some(f), max));
        let inside = vec![SettleShortCause::NoEntriesTerm, SettleShortCause::L1AndTransfers];
        let outside = vec![
            SettleShortCause::NoEntriesTerm,
            SettleShortCause::OutsideMeasuredReceipts,
            SettleShortCause::L1AndTransfers,
        ];
        assert_eq!(causes(&with(None)), inside);
        assert_eq!(causes(&with(Some(vec![(3, 10)]))), inside);
        assert_eq!(causes(&with(Some(vec![(2, 10), (5, 4)]))), inside);
        assert_eq!(causes(&with(Some(vec![(2, 10)]))), outside);
        assert_eq!(causes(&with(Some(vec![(3, 11)]))), outside);
        assert_eq!(causes(&with(Some(vec![]))), outside);
        // Not at A more than B, and not on the memo's record.
        let gb = GasTable { evaluate_step: 1_000_000, ..g };
        assert_eq!(
            settle_short(settle_call_payment(&gb, &call, Some(&with(Some(vec![]))), max)),
            vec![SettleShortCause::PaidB { b: U256::from(2_379_970u64) }, SettleShortCause::L1AndTransfers]
        );
        assert_eq!(
            settle_short(settle_call_payment(
                &g,
                &settling(false, false, true, 10, 3, 0),
                Some(&with(Some(vec![]))),
                max
            )),
            vec![SettleShortCause::L1AndTransfers]
        );
    }

    #[test]
    fn the_sentences_of_the_causes_of_a_short_settling_call() {
        let text = |c: SettleShortCause| settle_short_cause_text(&c);
        assert_eq!(
            text(SettleShortCause::RunUnpaid),
            "begin has run and firstStepFound() is false: the run is paid nothing"
        );
        assert_eq!(
            text(SettleShortCause::PaidB { b: U256::from(7u8) }),
            "begin has not run, the memo has no record of the key, and A is more than B: the run is paid the gas B = 7, which can be less than the gas of the run"
        );
        assert_eq!(
            text(SettleShortCause::NoEntriesTerm),
            "begin has not run, the memo has no record of the key, and A is at most B: A has no term for the entries of the list, so the run of a list that was not measured can be paid for less gas than it uses (STEPS.md section 13.10, the run is paid on one route only)"
        );
        assert_eq!(
            text(SettleShortCause::OutsideMeasuredReceipts),
            "the list is outside the measured receipts of evaluateFixed"
        );
        assert_eq!(
            text(SettleShortCause::ParentPools),
            "the call names one or more parent pools: each forward calls rule on the Pools contract of its pool, so the gas of that rule call is set by the code of that Pools contract, and the settling call is paid no ForwardInCall for a parent pool that it skips, also when the rule call of that pool uses gas before it fails"
        );
        assert_eq!(text(SettleShortCause::NoMeasuredFigures), short_cause_text(&ShortCause::NoMeasuredFigures));
        assert_eq!(
            text(SettleShortCause::BelowMeasured(vec![("memoHit", 1, 2)])),
            "the copy's gas table has a figure below the measured figures: memoHit 1 (measured 2)"
        );
        assert_eq!(
            text(SettleShortCause::L1AndTransfers),
            "the estimate includes L1 data gas, which the figures can fail to cover at current L1 prices, and token-transfer gas changes with the balances of the sender and of the funds (STEPS.md section 13.7)"
        );
    }

    #[test]
    fn amounts_round_up_and_stop_at_the_balance() {
        let e18 = U256::from(PRICE_SCALE);
        let big = U256::from(1_000_000u64);
        assert_eq!(amount(U256::ZERO, U256::from(5u8), U256::from(5u8), big), U256::ZERO);
        assert_eq!(amount(e18, U256::ZERO, U256::from(5u8), big), U256::ZERO);
        assert_eq!(amount(e18, U256::from(5u8), U256::ZERO, big), U256::ZERO);
        // 1.5 × 10^18 × 3 × 1 / 10^18 = 4.5, rounded up to 5.
        let p = U256::from(1_500_000_000_000_000_000u64);
        assert_eq!(amount(p, U256::from(3u8), U256::from(1u8), big), U256::from(5u8));
        // The smallest product gives 1.
        assert_eq!(amount(U256::from(1u8), U256::from(1u8), U256::from(1u8), big), U256::from(1u8));
        // The balance caps the amount.
        assert_eq!(amount(e18, U256::from(1000u16), U256::from(2u8), U256::from(7u8)), U256::from(7u8));
        // A product above 2^256 - 1 pays the whole balance.
        assert_eq!(amount(U256::MAX, U256::from(2u8), U256::from(1u8), U256::from(9u8)), U256::from(9u8));
        // The product 2^256 - 1 does not overflow.
        assert_eq!(
            amount(U256::MAX, U256::from(1u8), U256::from(1u8), U256::MAX),
            (U256::MAX - U256::from(1u8)) / e18 + U256::from(1u8)
        );
        // In order: the second payment takes what the first leaves.
        let items = [(U256::from(6u8), U256::from(1u8)), (U256::from(6u8), U256::from(1u8))];
        assert_eq!(paid_in_order(e18, U256::from(10u8), &items), U256::from(10u8));
    }

    #[test]
    fn reads_are_sized_by_the_call_plan() {
        // L = floor((10,000 - 0 - 0) / 1,000) = 10 parts in a read call.
        let g = GasTable { read_part: 1_000, read_call: 0, class_word_touched: 0, class_word_first: 0, ..gas_table() };
        let limit = 10_000;
        // 25 parts: c_r = 3 calls of 9, 8 and 8.
        assert_eq!(read_size(25, 0, &g, limit).unwrap(), 9);
        assert_eq!(read_size(16, 0, &g, limit).unwrap(), 8);
        // The last call reads what is left.
        assert_eq!(read_size(10, 0, &g, limit).unwrap(), 10);
        assert_eq!(read_size(3, 0, &g, limit).unwrap(), 3);
        // The empty freezing call.
        assert_eq!(read_size(0, 0, &g, limit).unwrap(), 0);
        // With readCallMinParts 8, a call that does not read the last part
        // reads at least 8 parts: 11 parts give 2 calls of 6 and 5 in the
        // plan, so the first call reads 8.
        let g8 = GasTable { read_call_min_parts: 8, ..g };
        assert_eq!(read_size(11, 0, &g8, limit).unwrap(), 8);
        assert!(read_is_paid(8, false, &g8));
        assert!(!read_is_paid(6, false, &g8));
        assert!(read_is_paid(3, true, &g8));
        // The empty freezing call reads the last part; an empty call that
        // does not freeze does no work.
        assert!(read_is_paid(0, true, &g));
        assert!(!read_is_paid(0, false, &g));
        // But never more than L.
        let g20 = GasTable { read_call_min_parts: 20, ..g };
        assert_eq!(read_size(25, 0, &g20, limit).unwrap(), 10);
        // The class words take room: 2 words of 1,000 + 1,000 leave 6 parts.
        let gw = GasTable { class_word_touched: 1_000, class_word_first: 1_000, ..g };
        assert_eq!(read_size(25, 2, &gw, limit).unwrap(), 5);
        // L = floor(999 / 1,000) = 0 with 5 parts: no size from the plan.
        assert_eq!(read_size(5, 0, &g, 999), None);
        // With no part, L 0 gives the empty freezing call.
        assert_eq!(read_size(0, 0, &g, 999), Some(0));
        // readCall 1 + 2 × 2,000 = 4,001 is more than 4,000: no size from
        // the plan, also for the empty freezing call.
        let gf = GasTable { read_call: 1, ..gw };
        assert_eq!(read_size(5, 2, &gf, 4_000), None);
        assert_eq!(read_size(0, 2, &gf, 4_000), None);
    }

    #[test]
    fn the_class_words_are_0_in_the_listed_mode() {
        let rs = rule_set();
        // K × Q × V = 2 × 1 × 4 = 8 counters: 2 words.
        assert_eq!(class_words_of(&rs), Some(2));
        let listed = RuleSet { mode: Mode::Listed, ..rule_set() };
        assert_eq!(class_words_of(&listed), Some(0));
    }

    #[test]
    fn the_hash_chain_is_that_of_section_13_6() {
        let bytes: Vec<u8> = (0u8..6).collect();
        let h = chain_hashes(&bytes, 3, B256::ZERO).unwrap();
        let h1 = keccak256([&bytes[3..6], &[0u8; 32][..]].concat());
        let h0 = keccak256([&bytes[0..3], h1.as_slice()].concat());
        assert_eq!(h, vec![h0, h1, B256::ZERO]);
        assert_eq!(::tally::parts_head(&bytes, 3).unwrap(), h0.0);
        assert!(chain_hashes(&bytes[..5], 3, B256::ZERO).is_err());
        let p = Packed::whole(bytes.clone(), 3, h0).unwrap();
        assert_eq!(p.len(), 2);
        assert_eq!(p.chunk(1, 2), (Bytes::copy_from_slice(&bytes[3..6]), B256::ZERO));
        assert!(Packed::whole(bytes.clone(), 3, h1).is_err());
        // The first part, followed by the publish cursor's hash h1.
        let q = Packed::prefix(bytes[..3].to_vec(), 3, h1, h0).unwrap();
        assert_eq!(q.hashes, vec![h0, h1]);
        assert!(!q.whole);
    }

    #[test]
    fn published_parts_are_put_in_order() {
        let a = vec![1u8, 1, 2, 2];
        let b = vec![3u8, 3];
        // Parts 0 and 1, then part 2; part 3 is after the publish cursor.
        let logs = vec![(U256::from(2u8), vec![3u8, 3, 4, 4]), (U256::ZERO, a.clone())];
        assert_eq!(from_published(&logs, 2, 3).unwrap(), [a.clone(), b.clone()].concat());
        // A part that no log gives.
        assert!(from_published(&[(U256::ZERO, a.clone())], 2, 3).is_err());
        // Two logs that give different bytes for one part.
        let twice = vec![(U256::ZERO, a.clone()), (U256::from(1u8), vec![9u8, 9])];
        assert!(from_published(&twice, 2, 2).is_err());
        // A chunk that is not a whole number of parts.
        assert!(from_published(&[(U256::ZERO, vec![1u8, 2, 3])], 2, 1).is_err());
        // published_by_index requires no part: part 0 alone, of three.
        let some = vec![(U256::ZERO, vec![1u8, 1])];
        let by_index = published_by_index(&some, 2, 3).unwrap();
        assert_eq!(by_index.len(), 1);
        assert_eq!(by_index.get(&0).copied(), Some(&[1u8, 1][..]));
        assert!(published_by_index(&twice, 2, 2).is_err());
    }

    /// A copy of `rule_set()` whose parts are `parts`, with `idWidth` 1.
    fn copy_of(parts: &[Part]) -> TallyCopy {
        let rs = rule_set();
        let bytes = pack_parts(parts, &rs, (1, 1, 1)).unwrap();
        let head = ::tally::parts_head(&bytes, 55).unwrap();
        let args = ::tally::Args {
            rule_set: [0x55; 20],
            content: [7; 32],
            parts_head: head,
            argument: eval::U256::ZERO,
            id_width: 1,
            price_per_gas: eval::U256::ZERO,
            gas: gas_table(),
        };
        TallyCopy {
            address: Address::with_last_byte(0xc0),
            factory: Address::with_last_byte(0xfa),
            implementation: Address::with_last_byte(0x1a),
            found: Found::Address,
            args_bytes: ::tally::args_bytes(&args),
            args,
            args_hash: B256::ZERO,
            rule_set: rs,
            evaluator_delegated: false,
            memo: Address::ZERO,
            progress: TallyProgress {
                published: U256::ZERO,
                publishCursor: B256::from(head),
                read: U256::ZERO,
                readCursor: B256::from(head),
                frozen: false,
                m: U256::ZERO,
                route: 0,
                run: 0,
                steps: U256::ZERO,
                cause: 0,
                causeIndex: U256::ZERO,
            },
            first_step_found: false,
            phase: 0,
            token: Address::ZERO,
            fund_balance: U256::ZERO,
            verdict: U256::ZERO,
            reasons: B256::ZERO,
            fee_to: Address::ZERO,
            snapshot_hash: B256::ZERO,
        }
    }

    fn part(id: u8, kind: &str) -> Part {
        Part {
            pools: Address::with_last_byte(0x90),
            id: U256::from(id),
            claim: B256::repeat_byte(id),
            kind: B256::from(label(kind)),
            qualifier: B256::ZERO,
        }
    }

    /// The parts of a parts file with their words and no places.
    fn file(parts: &[Part]) -> Vec<FilePart> {
        parts.iter().cloned().map(FilePart::from).collect()
    }

    #[test]
    fn a_parts_file_packs_to_the_copy_parts_head() {
        let parts = vec![part(1, "Green"), part(2, "Blue")];
        let copy = copy_of(&parts);
        assert_eq!(part_len_of(&copy), 55);
        let known = from_file(&file(&parts), None, &copy).unwrap();
        assert_eq!(known.len(), 2);
        // Green has the place 1; Blue has no place, so it has the place K =
        // 2; the qualifier 0 has the place 0.
        assert_eq!(&known.bytes[53..55], &[1, 0]);
        assert_eq!(&known.bytes[108..110], &[2, 0]);
        // The file's partsHead may be the copy's head or the head of section 4.
        assert!(from_file(&file(&parts), Some(B256::from(copy.args.parts_head)), &copy).is_ok());
        assert!(from_file(&file(&parts), Some(crate::parts::head(&parts)), &copy).is_ok());
        assert!(from_file(&file(&parts), Some(B256::repeat_byte(3)), &copy).is_err());
        // Other parts give another head.
        assert!(from_file(&file(&parts[..1]), None, &copy).is_err());
        // A pool id that does not fit in idWidth 1 is refused.
        let mut wide = parts.clone();
        wide[0].id = U256::from(256u16);
        assert!(pack_parts(&wide, &copy.rule_set, (1, 1, 1)).is_err());
        assert!(from_file(&file(&wide), None, &copy).is_err());
    }

    #[test]
    fn the_parts_file_of_a_copy_round_trips_through_its_places() {
        // Blue is an unknown kind (the place K = 2), and the qualifier 0 has
        // the place 0.
        let parts = vec![part(1, "Green"), part(2, "Blue")];
        let copy = copy_of(&parts);
        let known = from_file(&file(&parts), None, &copy).unwrap();
        let written = parts_file(&copy, &known).unwrap();
        let list = written["parts"].as_array().unwrap();
        assert_eq!(list[0]["kind"], serde_json::json!(format!("{:#x}", B256::from(label("Green")))));
        assert_eq!(list[0]["kindPlace"], serde_json::json!(1));
        assert_eq!(list[1]["kind"], serde_json::Value::Null);
        assert_eq!(list[1]["kindPlace"], serde_json::json!(2));
        assert_eq!(list[1]["qualifier"], serde_json::json!(format!("{:#x}", B256::ZERO)));
        assert_eq!(list[1]["qualifierPlace"], serde_json::json!(0));
        assert_eq!(list[1]["id"], serde_json::json!("2"));
        // The whole list: the file has the copy's partsHead.
        assert_eq!(written["partsHead"], serde_json::json!(format!("{:#x}", B256::from(copy.args.parts_head))));
        // Read back as rules step --parts reads it: the same packed bytes
        // and the copy's partsHead.
        let read = written["parts"]
            .as_array()
            .unwrap()
            .iter()
            .enumerate()
            .map(|(i, p)| crate::config::file_part_from_json(p, &format!("parts[{i}]")))
            .collect::<Result<Vec<_>>>()
            .unwrap();
        let given = Some(crate::config::json_b256(&written["partsHead"], "partsHead").unwrap());
        let again = from_file(&read, given, &copy).unwrap();
        assert_eq!(again, known);
        // A file with the word null and a partsHead that is not the copy's
        // head is refused, also the head of section 4 of the words.
        assert!(from_file(&read, Some(B256::repeat_byte(3)), &copy).is_err());
        assert!(from_file(&read, Some(crate::parts::head(&parts)), &copy).is_err());
        // A place that does not fit in its width (1 byte) is refused.
        let mut wide = read.clone();
        wide[0].places = Some((256, 0));
        assert!(from_file(&wide, None, &copy).is_err());
        // A part with the word null and no places is refused.
        let mut bare = read.clone();
        bare[1].places = None;
        assert!(from_file(&bare, None, &copy).is_err());
        // Not every part published: no partsHead.
        let first = Packed::prefix(known.bytes[..55].to_vec(), 55, known.hashes[1], known.hashes[0]).unwrap();
        let some = parts_file(&copy, &first).unwrap();
        assert_eq!(some["parts"].as_array().unwrap().len(), 1);
        assert!(some.get("partsHead").is_none());
        // The pools, ids and claims of the parts, in order.
        let pools = unpacked_pools(&copy, &known).unwrap();
        assert_eq!(pools[1], (Address::with_last_byte(0x90), U256::from(2u8), B256::repeat_byte(2)));
    }

    #[test]
    fn a_begun_run_by_evaluate_pays_the_memo_hit_only_when_the_first_step_found_a_record() {
        let mut copy = copy_of(&[]);
        // Before begin: the memo hit is paid whenever the memo has a record.
        assert!(copy.evaluate_pays_memo_hit(true));
        assert!(!copy.evaluate_pays_memo_hit(false));
        // Once begin has run, with firstStepFound() false: nothing, also
        // when the memo has a record that another call wrote later.
        copy.progress.route = abi::TALLY_ROUTE_STEPS;
        assert!(copy.begun());
        assert!(!copy.evaluate_pays_memo_hit(true));
        // Once begin has run, with firstStepFound() true: the memo hit.
        copy.first_step_found = true;
        assert!(copy.evaluate_pays_memo_hit(true));
        copy.progress.route = 0;
        copy.progress.run = abi::RUN_BEGUN;
        assert!(copy.evaluate_pays_memo_hit(true));
    }

    #[test]
    fn what_is_due_follows_the_progress() {
        let parts = vec![part(1, "Green"), part(2, "Red")];
        let mut copy = copy_of(&parts);
        let known = from_file(&file(&parts), None, &copy).unwrap();
        assert_eq!(due(&copy, &known, true).unwrap(), Due::Publish { from: 0 });
        assert_eq!(due(&copy, &known, false).unwrap(), Due::Read { from: 0 });
        copy.progress.publishCursor = B256::ZERO;
        copy.progress.published = U256::from(2u8);
        copy.progress.read = U256::from(1u8);
        copy.progress.readCursor = known.hashes[1];
        assert_eq!(due(&copy, &known, true).unwrap(), Due::Read { from: 1 });
        copy.progress.readCursor = known.hashes[0];
        assert!(due(&copy, &known, true).is_err());
        copy.progress.read = U256::from(2u8);
        copy.progress.readCursor = B256::ZERO;
        copy.progress.frozen = true;
        assert_eq!(due(&copy, &known, false).unwrap(), Due::Run);
        copy.phase = abi::PHASE_FINAL;
        assert_eq!(due(&copy, &known, false).unwrap(), Due::Final);
        copy.phase = abi::PHASE_UNDECIDED;
        copy.progress.cause = 4;
        assert_eq!(due(&copy, &known, false).unwrap(), Due::Undecided { cause: 4, index: U256::ZERO });
        // Only the first part is published: the reads wait at index 1.
        let mut copy = copy_of(&parts);
        copy.progress.published = U256::from(1u8);
        copy.progress.publishCursor = known.hashes[1];
        copy.progress.read = U256::from(1u8);
        copy.progress.readCursor = known.hashes[1];
        let first = Packed::prefix(known.bytes[..55].to_vec(), 55, known.hashes[1], known.hashes[0]).unwrap();
        assert_eq!(due(&copy, &first, false).unwrap(), Due::Waiting { published: U256::from(1u8) });
    }

    #[test]
    fn class_places_invert_the_class_index() {
        // K = 2, Q = 3, V = 4: c = (k × 3 + q) × 4 + v.
        for k in 0..2 {
            for q in 0..3 {
                for v in 0..4 {
                    assert_eq!(class_places((k * 3 + q) * 4 + v, 3, 4), (k, q, v));
                }
            }
        }
    }

    #[test]
    fn the_copy_code_check_names_the_implementation() {
        let factory = Address::with_last_byte(0xfa);
        let implementation = Address::with_last_byte(0x1a);
        let args = vec![5u8; ::tally::ARGS_LEN];
        let code = ::tally::copy_code(&implementation.into_array(), &args);
        let address = Address::from(::tally::copy_address(&factory.into_array(), &implementation.into_array(), &args));
        assert!(check_code(address, implementation, &code).is_ok());
        assert!(check_code(address, Address::with_last_byte(0x1b), &code).is_err());
        assert!(check_code(address, implementation, &code[..329]).is_err());
        assert!(is_copy_address(factory, implementation, address, &code));
        // The same code at another address, or for another factory, is not
        // a copy: the address decides, not the code.
        assert!(!is_copy_address(factory, implementation, Address::with_last_byte(1), &code));
        assert!(!is_copy_address(Address::with_last_byte(0xfb), implementation, address, &code));
        assert!(check_args_hash(address, &args, keccak256(&args)).is_ok());
        assert!(check_args_hash(address, &args, B256::ZERO).is_err());
        assert!(check_address_of(address, factory, address).is_ok());
        assert!(check_address_of(address, factory, factory).is_err());
        assert!(check_memo(address, factory, factory).is_ok());
        assert!(check_memo(address, factory, implementation).is_err());
        let rs = rule_set();
        assert!(check_evaluator_code(address, &rs, &[0x60, 0x00]).is_ok());
        assert!(check_evaluator_code(address, &rs, &[0x60, 0x01]).is_err());
    }

    #[test]
    fn the_delegation_check_refuses_only_a_delegation_designator() {
        let designator = [&[0xef, 0x01, 0x00][..], &[0x11; 20][..]].concat();
        assert_eq!(designator.len(), 23);
        assert!(is_delegated(&designator));
        // 22 bytes that start 0xef0100 are not a designator.
        assert!(!is_delegated(&designator[..22]));
        // 23 bytes with another prefix are not a designator.
        let other = [&[0xef, 0x01, 0x01][..], &[0x11; 20][..]].concat();
        assert!(!is_delegated(&other));
        let other = [&[0x60, 0x01, 0x00][..], &[0x11; 20][..]].concat();
        assert!(!is_delegated(&other));
        assert!(!is_delegated(&[]));
        let mut copy = copy_of(&[]);
        assert!(check_evaluator_not_delegated(&copy).is_ok());
        copy.evaluator_delegated = true;
        let e = check_evaluator_not_delegated(&copy).unwrap_err().to_string();
        assert!(e.contains(&copy.evaluator().to_string()));
        assert!(e.contains(&copy.address.to_string()));
        assert!(e.ends_with(
            "its code is an EIP-7702 delegation designator (23 bytes that start 0xef0100): each settle and each step of the copy reverts EvaluatorDelegated; nothing is run or sent"
        ));
    }

    /// A stand-in node with a factory, its implementation, one copy, its
    /// rule set, the evaluator and the memo, and the URL to connect to it.
    fn world() -> (crate::mock::Node, Address, Address) {
        world_with(rule_set(), vec![0x60, 0x00])
    }

    /// [`world`] with the rule set `rs` and `evaluator_code` at the
    /// evaluator.
    fn world_with(rs: RuleSet, evaluator_code: Vec<u8>) -> (crate::mock::Node, Address, Address) {
        use crate::mock::{call_of, hex, quantity};
        let factory = Address::with_last_byte(0xfa);
        let implementation = Address::with_last_byte(0x1a);
        let evaluator = Address::from(rs.evaluator);
        let memo = Address::with_last_byte(0x3e);
        let rs_code = rs.code().unwrap();
        let rs_address = Address::from(::tally::rule_set_address(&factory.into_array(), &rs_code));
        let args = ::tally::Args { rule_set: rs_address.into_array(), ..copy_of(&[]).args };
        let args_bytes = ::tally::args_bytes(&args);
        let code = ::tally::copy_code(&implementation.into_array(), &args_bytes);
        let copy =
            Address::from(::tally::copy_address(&factory.into_array(), &implementation.into_array(), &args_bytes));
        let progress = copy_of(&[]).progress;
        let node = crate::mock::Node::start(move |method, params| match method {
            "eth_chainId" => Ok(quantity(1)),
            "eth_getCode" => {
                let at = params.first().and_then(crate::mock::address);
                Ok(hex(&match at {
                    Some(a) if a == copy => code.clone(),
                    Some(a) if a == rs_address => rs_code.clone(),
                    Some(a) if a == evaluator => evaluator_code.clone(),
                    Some(a) if a == factory || a == memo || a == implementation => vec![0x00],
                    _ => vec![],
                }))
            }
            "eth_getLogs" => Ok(serde_json::json!([])),
            "eth_call" => {
                let (to, input) = call_of(params);
                let selector: [u8; 4] = input[..4].try_into().expect("a selector");
                let out = match (to, selector) {
                    (Some(a), s) if a == factory && s == ITallyFactory::implementationCall::SELECTOR => {
                        implementation.abi_encode()
                    }
                    (Some(a), s) if a == factory && s == ITallyFactory::addressOfCall::SELECTOR => copy.abi_encode(),
                    (Some(a), s) if a == factory && s == ITallyFactory::isRuleSetCall::SELECTOR => true.abi_encode(),
                    (Some(a), s) if a == factory && s == ITallyFactory::memoOfCall::SELECTOR => memo.abi_encode(),
                    (Some(a), s) if a == copy && s == ITallyJudge::argsHashCall::SELECTOR => {
                        keccak256(&args_bytes).abi_encode()
                    }
                    (Some(a), s) if a == copy && s == ITallyJudge::memoCall::SELECTOR => memo.abi_encode(),
                    (Some(a), s) if a == copy && s == ITallyJudge::progressCall::SELECTOR => progress.abi_encode(),
                    (Some(a), s) if a == copy && s == ITallyJudge::firstStepFoundCall::SELECTOR => true.abi_encode(),
                    (Some(a), _) if a == copy => U256::ZERO.abi_encode(),
                    _ => return Err((3, "execution reverted".to_string(), Some("0x".to_string()))),
                };
                Ok(hex(&out))
            }
            m => Err(crate::mock::no_method(m)),
        });
        (node, factory, copy)
    }

    #[test]
    fn a_copy_is_found_by_its_address_and_read_with_the_checks() {
        let (node, factory, copy) = world();
        let range = Range { from: 0, to: 10, window: None };
        let block = BlockId::number(10);
        crate::chain::block_on(async {
            let chain = crate::chain::connect(&node.url).await?;
            assert_eq!(find(&chain, factory, copy, block, range).await?, Ok(Found::Address));
            // An address with no code and no Created event is not a copy.
            assert_eq!(
                find(&chain, factory, Address::with_last_byte(0x77), block, range).await?,
                Err(NotFound::NotACopy)
            );
            let read = read_copy(&chain, factory, copy, block, Found::Address).await?;
            assert_eq!(read.rule_set, rule_set());
            assert_eq!(read.memo, Address::with_last_byte(0x3e));
            // firstStepFound() is read with the views.
            assert!(read.first_step_found);
            // The evaluator's code is not a delegation designator.
            assert!(!read.evaluator_delegated);
            assert!(check_evaluator_not_delegated(&read).is_ok());
            // Checks 1 to 4 alone give the same arguments.
            let checked = check_copy(&chain, factory, copy, block).await?;
            assert_eq!(checked.args_bytes, read.args_bytes);
            assert_eq!(checked.args_hash, read.args_hash);
            // A contract whose implementation() reverts (here, the
            // implementation) is not a tally factory: the address is not a
            // copy of it, and is read as a BundleJudgeV3.
            assert_eq!(
                find(&chain, Address::with_last_byte(0x1a), copy, block, range).await?,
                Err(NotFound::NoImplementation)
            );
            // No contract at the address of --tally-factory: not a copy
            // either. read_copy keeps its error.
            let empty = Address::with_last_byte(0x99);
            assert_eq!(find(&chain, empty, copy, block, range).await?, Err(NotFound::NoFactory));
            assert!(read_copy(&chain, empty, copy, block, Found::Address).await.is_err());
            Ok(())
        })
        .unwrap();
        // No transaction was sent.
        assert!(!node.methods().iter().any(|m| m.starts_with("eth_send")));
    }

    /// A stand-in node for the copy `copy`: `PartsRead` logs with the
    /// outcomes `reads` (start, outcomes), `PartsPublished` logs with the
    /// chunks `chunks` (start, packed bytes), and the counters `counts` of
    /// `tally()`. Every `eth_getLogs` call is counted in `asked`, by event.
    fn read_world(
        copy: Address,
        reads: Vec<(u64, Vec<u8>)>,
        chunks: Vec<(u64, Vec<u8>)>,
        counts: Vec<u64>,
        asked: std::sync::Arc<std::sync::Mutex<Vec<&'static str>>>,
    ) -> crate::mock::Node {
        use crate::mock::{hex, quantity};
        crate::mock::Node::start(move |method, params| match method {
            "eth_chainId" => Ok(quantity(1)),
            "eth_getLogs" => {
                let topic = params.first().and_then(|f| f.get("topics")).and_then(|t| t.get(0)).cloned();
                let asks = |want: B256| {
                    let want = format!("{want:#x}");
                    match &topic {
                        Some(serde_json::Value::String(s)) => *s == want,
                        Some(serde_json::Value::Array(a)) => a.iter().any(|s| s.as_str() == Some(want.as_str())),
                        _ => false,
                    }
                };
                let datas: Vec<alloy::primitives::LogData> = if asks(ITallyJudge::PartsRead::SIGNATURE_HASH) {
                    asked.lock().unwrap().push("PartsRead");
                    reads
                        .iter()
                        .map(|(start, outcomes)| {
                            ITallyJudge::PartsRead {
                                start: U256::from(*start),
                                count: U256::from(outcomes.len()),
                                outcomes: Bytes::from(outcomes.clone()),
                            }
                            .encode_log_data()
                        })
                        .collect()
                } else if asks(ITallyJudge::PartsPublished::SIGNATURE_HASH) {
                    asked.lock().unwrap().push("PartsPublished");
                    chunks
                        .iter()
                        .map(|(start, chunk)| {
                            ITallyJudge::PartsPublished { start: U256::from(*start), chunk: Bytes::from(chunk.clone()) }
                                .encode_log_data()
                        })
                        .collect()
                } else {
                    return Ok(serde_json::json!([]));
                };
                let logs: Vec<serde_json::Value> = datas
                    .into_iter()
                    .enumerate()
                    .map(|(i, data)| {
                        let log = alloy::rpc::types::Log {
                            inner: alloy::primitives::Log { address: copy, data },
                            block_hash: Some(B256::repeat_byte(0xbb)),
                            block_number: Some(1),
                            block_timestamp: None,
                            transaction_hash: Some(B256::repeat_byte(0xee)),
                            transaction_index: Some(0),
                            log_index: Some(i as u64),
                            removed: false,
                        };
                        serde_json::to_value(&log).unwrap()
                    })
                    .collect();
                Ok(serde_json::Value::Array(logs))
            }
            "eth_call" => Ok(hex(&(counts.clone(),).abi_encode_params())),
            m => Err(crate::mock::no_method(m)),
        })
    }

    #[test]
    fn the_list_before_the_freeze_is_the_list_of_the_parts_counted_so_far() {
        use std::sync::{Arc, Mutex};
        let parts = vec![part(1, "Green"), part(2, "Red"), part(3, "Red")];
        let mut copy = copy_of(&parts);
        let known = from_file(&file(&parts), None, &copy).unwrap();
        let p = part_len_of(&copy);
        let chunk = |i: usize| known.bytes[i * p..(i + 1) * p].to_vec();
        let range = Range { from: 0, to: 10, window: None };
        let block = BlockId::number(10);
        // Listed: three parts published, parts 0 and 1 counted, with the
        // outcomes Yes (1) and No (2).
        copy.rule_set.mode = Mode::Listed;
        copy.progress.published = U256::from(3u8);
        copy.progress.read = U256::from(2u8);
        let rs = copy.rule_set.clone();
        let verdict = |outcome: usize| rs.lists.verdicts[rs.reading_of[outcome] as usize - 1];
        let light = label("Light");
        let want = vec![[label("Green"), light, verdict(1)], [label("Red"), light, verdict(2)]];
        let reads = vec![(0, vec![1]), (1, vec![2])];
        let asked = Arc::new(Mutex::new(Vec::new()));
        // Every published part is in the block range.
        let node = read_world(copy.address, reads.clone(), vec![(0, known.bytes.clone())], vec![], asked.clone());
        crate::chain::block_on(async {
            let chain = crate::chain::connect(&node.url).await?;
            assert_eq!(list_so_far(&chain, &copy, range, block).await?, want);
            // The number of entries must be the read of progress().
            let mut more = copy.clone();
            more.progress.read = U256::from(3u8);
            assert!(list_so_far(&chain, &more, range, block).await.is_err());
            Ok(())
        })
        .unwrap();
        // A narrow block range: part 2, published and not counted, is in no
        // PartsPublished log of the range. Only the counted parts are
        // required, so the list is the same.
        let node = read_world(copy.address, reads.clone(), vec![(0, chunk(0)), (1, chunk(1))], vec![], asked.clone());
        crate::chain::block_on(async {
            let chain = crate::chain::connect(&node.url).await?;
            assert_eq!(list_so_far(&chain, &copy, range, block).await?, want);
            Ok(())
        })
        .unwrap();
        // A counted part (part 1) that no PartsPublished log in the range
        // gives.
        let node = read_world(copy.address, reads.clone(), vec![(0, chunk(0)), (2, chunk(2))], vec![], asked.clone());
        crate::chain::block_on(async {
            let chain = crate::chain::connect(&node.url).await?;
            let e = list_so_far(&chain, &copy, range, block).await.unwrap_err().to_string();
            assert!(e.contains("part 1 was counted"), "{e}");
            Ok(())
        })
        .unwrap();
        // Capped and Sorted: the list of the counters of tally(), with no
        // check against progress().m, and no PartsPublished log read, so no
        // published part is required in the block range.
        // K = 2, Q = 1, V = 4: the class (1, 0, 0) has the index 4, and
        // the class (0, 0, 1) the index 1.
        let mut counts = vec![0u64; 8];
        counts[4] = 1;
        counts[1] = 3;
        for mode in [Mode::Capped, Mode::Sorted] {
            let mut c = copy.clone();
            c.rule_set.mode = mode;
            c.rule_set.cap = eval::U256({
                let mut b = [0u8; 32];
                b[31] = 2;
                b
            });
            c.progress.m = U256::from(99u8);
            let want = ::tally::presented(&c.rule_set, &c.args.argument, &counts).unwrap();
            assert!(!want.is_empty());
            let asked = Arc::new(Mutex::new(Vec::new()));
            let node = read_world(c.address, vec![], vec![], counts.clone(), asked.clone());
            crate::chain::block_on(async {
                let chain = crate::chain::connect(&node.url).await?;
                assert_eq!(list_so_far(&chain, &c, range, block).await?, want);
                Ok(())
            })
            .unwrap();
            assert!(asked.lock().unwrap().is_empty(), "{mode:?}");
        }
    }

    #[test]
    fn checks_1_to_4_pass_where_the_evaluator_code_differs_from_its_hash() {
        // The evaluator's code is not the code of the rule set's
        // evaluatorCodeHash: check 5 fails, so every read of the copy fails
        // (rules fund stops there), and checks 1 to 4 pass (rules withdraw
        // goes on).
        let (node, factory, copy) = world_with(rule_set(), vec![0x60, 0x01]);
        let block = BlockId::number(10);
        crate::chain::block_on(async {
            let chain = crate::chain::connect(&node.url).await?;
            assert!(check_copy(&chain, factory, copy, block).await.is_ok());
            let e = read_copy(&chain, factory, copy, block, Found::Address).await.unwrap_err().to_string();
            assert!(e.contains("WrongEvaluatorCode"));
            Ok(())
        })
        .unwrap();
        assert!(!node.methods().iter().any(|m| m.starts_with("eth_send")));
    }

    #[test]
    fn a_copy_whose_evaluator_is_delegated_is_read_and_refused_only_by_the_delegation_check() {
        // The rule set pins the hash of a delegation designator, and that
        // designator is at the evaluator: the read of the copy passes (rules
        // status and rules forward go on), and the delegation check, made
        // before a send of settle or step, refuses it.
        let designator = [&[0xef, 0x01, 0x00][..], &[0x11; 20][..]].concat();
        let rs = RuleSet { evaluator_code_hash: keccak256(&designator).0, ..rule_set() };
        let (node, factory, copy) = world_with(rs, designator);
        let block = BlockId::number(10);
        crate::chain::block_on(async {
            let chain = crate::chain::connect(&node.url).await?;
            let read = read_copy(&chain, factory, copy, block, Found::Address).await?;
            assert!(read.evaluator_delegated);
            assert!(check_evaluator_not_delegated(&read).unwrap_err().to_string().contains("EvaluatorDelegated"));
            Ok(())
        })
        .unwrap();
        assert!(!node.methods().iter().any(|m| m.starts_with("eth_send")));
    }

    #[test]
    fn a_failed_read_of_the_factory_is_an_error_and_not_a_finding() {
        use crate::mock::{hex, quantity};
        // The node has code at the factory, and answers each call with an
        // error that is not a failed call: find stops with an error, and
        // does not read the address as not a copy.
        let node = crate::mock::Node::start(|method, _| match method {
            "eth_chainId" => Ok(quantity(1)),
            "eth_getCode" => Ok(hex(&[0x00])),
            "eth_call" => Err((-32603, "internal error".to_string(), None)),
            m => Err(crate::mock::no_method(m)),
        });
        let range = Range { from: 0, to: 10, window: None };
        let block = BlockId::number(10);
        crate::chain::block_on(async {
            let chain = crate::chain::connect(&node.url).await?;
            let factory = Address::with_last_byte(0xfa);
            assert!(find(&chain, factory, Address::with_last_byte(0xc0), block, range).await.is_err());
            Ok(())
        })
        .unwrap();
    }
}
