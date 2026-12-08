//! An instance on its stepped route: its state, the labels of its recorded
//! parts, the reference run, and the next step that is due (`STEPS.md`,
//! section 11).

use std::collections::BTreeMap;

use alloy::eips::BlockId;
use alloy::primitives::{Address, B256, Bytes, U256, keccak256};
use alloy::sol_types::{SolCall, SolEvent};
use anyhow::{Result, anyhow, bail};
use form::{Key, Stored};

use crate::abi::{self, IBundleJudgeV3, IERC20, IFormEvaluator, IPools, Part, Pool, Progress};
use crate::chain::{CallFailure, Chain, Estimated, Head};
use crate::config::{ConfigV3, address_of_call, config_call};
use crate::labels::{Reading, reading};
use crate::parts::Known;
use crate::tx::Sending;

/// What an instance shows of itself.
#[derive(Clone, Debug)]
pub struct State {
    pub address: Address,
    pub config: ConfigV3,
    /// `configHash()`, which equals the hash of `config`: [`read_state_at`]
    /// checks it.
    pub config_hash: B256,
    pub progress: Progress,
    pub phase: u8,
    pub token: Address,
    /// `fundBalance()`: all the tokens of the step fund, the balance of its
    /// active epoch and of a closed epoch that still holds tokens. The
    /// instance pays senders from all of them, so a payment is
    /// [`crate::chain::payment`] of this balance.
    pub fund_balance: U256,
    pub verdict: U256,
    pub reasons: B256,
    pub fee_to: Address,
    pub snapshot_hash: B256,
    /// The factory whose `addressOf(config())` is this instance, when the
    /// caller gave one ([`Pins::factory`]); `None` when the instance was
    /// not checked against a factory.
    pub factory: Option<Address>,
}

/// What the caller requires of an instance, besides the checks that every
/// read makes. Each has no default.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Pins {
    /// `--form-evaluator`: the form evaluator that an instance on the
    /// stepped route must name.
    pub form_evaluator: Option<Address>,
    /// `--factory`: a `BundleJudgeV3Factory` whose `addressOf(config())`
    /// must be the instance.
    pub factory: Option<Address>,
}

/// Reads the state of the instance at `instance` at the block `block`, every
/// view at that one block. Logs read up to the same block agree with this
/// state. It is an error, and the caller runs and sends nothing, when:
///
/// - no code is at `instance`, or the hash of its `config()` is not its
///   `configHash()`;
/// - on the stepped route, the keccak256 of the code at the configuration's
///   form evaluator is not its `formEvaluatorCodeHash`
///   ([`check_form_evaluator_code`]): every step of the instance then
///   reverts `WrongEvaluatorCode`, and the form store that the reference
///   would read is not the one that the configuration fixes;
/// - on the stepped route, `pins.form_evaluator` is given and the
///   configuration names another form evaluator ([`check_form_evaluator`]);
/// - `pins.factory` is given and its `addressOf(config())` is another
///   address ([`check_factory`]).
pub async fn read_state_at(chain: &Chain, instance: Address, block: BlockId, pins: Pins) -> Result<State> {
    if chain.code_at(instance, block).await?.is_empty() {
        bail!("no contract is at {instance}");
    }
    let raw = chain.view_raw_at(instance, config_call(), block).await?;
    let config =
        ConfigV3::abi_decode(&raw).map_err(|e| anyhow!("the answer of config() at {instance} does not decode: {e}"))?;
    let config_hash = chain.view_at(instance, IBundleJudgeV3::configHashCall {}, block).await?;
    if config.hash() != config_hash {
        bail!(
            "config() at {instance} hashes to {:#x}, and configHash() at {instance} gives {config_hash:#x}: the instance is not a BundleJudgeV3",
            config.hash()
        );
    }
    if config.route == abi::ROUTE_STEPPED {
        let code = chain.code_at(config.form_evaluator, block).await?;
        check_form_evaluator_code(instance, &config, &code)?;
        check_form_evaluator(instance, &config, pins.form_evaluator)?;
    }
    if let Some(factory) = pins.factory {
        let at = factory_address_of(chain, factory, &config, block).await?;
        check_factory(instance, factory, at)?;
    }
    Ok(State {
        factory: pins.factory,
        address: instance,
        progress: chain.view_at(instance, IBundleJudgeV3::progressCall {}, block).await?,
        phase: chain.view_at(instance, IBundleJudgeV3::phaseCall {}, block).await?,
        token: chain.view_at(instance, IBundleJudgeV3::tokenCall {}, block).await?,
        fund_balance: chain.view_at(instance, IBundleJudgeV3::fundBalanceCall {}, block).await?,
        verdict: chain.view_at(instance, IBundleJudgeV3::verdictCall {}, block).await?,
        reasons: chain.view_at(instance, IBundleJudgeV3::reasonsCall {}, block).await?,
        fee_to: chain.view_at(instance, IBundleJudgeV3::feeToCall {}, block).await?,
        snapshot_hash: chain.view_at(instance, IBundleJudgeV3::snapshotHashCall {}, block).await?,
        config,
        config_hash,
    })
}

/// A block range for logs, and the size of the first request (`None`: the
/// whole range).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Range {
    pub from: u64,
    pub to: u64,
    pub window: Option<u64>,
}

/// The published parts of the instance, from its `PartPublished` logs in
/// `range`, checked against its parts head.
pub async fn published(chain: &Chain, state: &State, range: Range) -> Result<Known> {
    let logs = chain
        .logs(state.address, IBundleJudgeV3::PartPublished::SIGNATURE_HASH, None, range.from, range.to, range.window)
        .await?;
    let mut pairs = Vec::new();
    for l in &logs {
        let e = IBundleJudgeV3::PartPublished::decode_log_data(l.data())
            .map_err(|e| anyhow!("a PartPublished log does not decode: {e}"))?;
        pairs.push((e.index, e.part));
    }
    published_from(&pairs, state)
}

/// The published parts from the `(index, part)` pairs of `PartPublished`
/// logs: the parts below the state's publish cursor, checked against the
/// publish cursor's hash and the parts head. Logs at the cursor or past it
/// come from publishes after the state was read, and are left out.
pub fn published_from(pairs: &[(U256, Part)], state: &State) -> Result<Known> {
    let cursor = state.progress.published;
    let below: Vec<(U256, Part)> = pairs.iter().filter(|(i, _)| *i < cursor).cloned().collect();
    let parts = crate::parts::from_published(&below)?;
    let count = to_usize(cursor, "the publish cursor")?;
    if parts.len() != count {
        bail!(
            "the logs give {} below the publish cursor {count}: give a block range that holds every PartPublished log",
            crate::counted(parts.len(), "part", "parts")
        );
    }
    Known::prefix(parts, state.progress.publishCursor, state.config.parts_head)
}

/// The three label hashes of each recorded part, in the order of
/// `partLabels`.
///
/// When `known` holds every recorded part, the labels are made from the
/// configuration's maps and the outcomes of the `PartRead` logs in `range`,
/// and the first and the last are checked against `partLabels`. Otherwise
/// each is read with `partLabels`. Every `partLabels` read is at the block
/// `block`, the block of `state`.
pub async fn recorded_labels(
    chain: &Chain,
    state: &State,
    known: Option<&Known>,
    range: Range,
    block: BlockId,
) -> Result<Vec<eval::Part>> {
    let read = to_usize(state.progress.read, "the read cursor")?;
    let labels = match known {
        Some(k) if k.len() >= read => labels_from_logs(chain, state, k, read, range).await?,
        _ => {
            let mut out = Vec::with_capacity(read);
            for i in 0..read {
                out.push(part_labels(chain, state.address, i, block).await?);
            }
            return Ok(out);
        }
    };
    for i in [0, read.saturating_sub(1)] {
        if i < read && part_labels(chain, state.address, i, block).await? != labels[i] {
            bail!("the labels made for part {i} are not what partLabels({i}) gives");
        }
    }
    Ok(labels)
}

async fn part_labels(chain: &Chain, instance: Address, i: usize, block: BlockId) -> Result<eval::Part> {
    let r = chain.view_at(instance, IBundleJudgeV3::partLabelsCall { index: U256::from(i) }, block).await?;
    Ok([r.kind.0, r.qualifier.0, r.verdict.0])
}

async fn labels_from_logs(
    chain: &Chain,
    state: &State,
    known: &Known,
    read: usize,
    range: Range,
) -> Result<Vec<eval::Part>> {
    let logs = chain
        .logs(state.address, IBundleJudgeV3::PartRead::SIGNATURE_HASH, None, range.from, range.to, range.window)
        .await?;
    let mut outcome: BTreeMap<U256, u8> = BTreeMap::new();
    for l in &logs {
        let e = IBundleJudgeV3::PartRead::decode_log_data(l.data())
            .map_err(|e| anyhow!("a PartRead log does not decode: {e}"))?;
        outcome.insert(e.index, e.outcome);
    }
    let mut out = Vec::with_capacity(read);
    for (i, p) in known.parts[..read].iter().enumerate() {
        let o =
            *outcome.get(&U256::from(i)).ok_or_else(|| anyhow!("no PartRead log for part {i} in the block range"))?;
        match reading(&state.config, p.kind, p.qualifier, o) {
            Reading::Labels([k, q, v]) => out.push([k.0, q.0, v.0]),
            _ => bail!("part {i} is recorded, but the maps give it no labels"),
        }
    }
    Ok(out)
}

/// What the reference evaluator gives for the instance's run, run from the
/// start for at most a number of steps.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Reference {
    /// Running when the run did not finish within the number of steps.
    pub status: eval::Status,
    pub result: Key,
    /// The number of steps done: the steps of the whole run when it
    /// finished.
    pub steps: u64,
}

impl Reference {
    /// Whether the run finished within the number of steps.
    pub fn finished(&self) -> bool {
        self.status != eval::Status::Running
    }
}

/// Loads and checks the stored definitions needed for `state`'s entry key
/// from the form evaluator's form store at the block `block`.
pub async fn load_stored(chain: &Chain, state: &State, block: BlockId) -> Result<Stored> {
    let c = &state.config;
    let store = chain.view_at(c.form_evaluator, IFormEvaluator::formStoreCall {}, block).await?;
    crate::forms::load_stored(chain, store, c.entry_key.0, block).await
}

/// Runs the reference evaluator on the instance's inputs: its entry key,
/// argument and run labels, the stored definitions of the form evaluator's
/// store, and the labels of its recorded parts. The run does at most
/// `bound` steps from the start; `None` runs it to its end, which can take
/// any number of steps.
///
/// `state` comes from [`read_state_at`], which checked the code of the form
/// evaluator against the configuration's `formEvaluatorCodeHash` and the
/// caller's [`Pins`]. The stored definitions go through the store's checks
/// ([`crate::forms::load_stored`]), so a definition that the checks refuse
/// is an error and not a run. The form store and the stored definitions are
/// read at the block `block`, the block of `state`.
pub async fn reference(
    chain: &Chain,
    state: &State,
    parts: Vec<eval::Part>,
    bound: Option<u64>,
    block: BlockId,
) -> Result<Reference> {
    let c = &state.config;
    let stored = load_stored(chain, state, block).await?;
    let argument = eval::U256(c.argument.to_be_bytes::<32>());
    run_reference(&stored, c.entry_key.0, argument, run_labels(c), parts, bound)
}

/// An error when `given` is an address and the configuration `c` of the
/// instance at `instance` names another form evaluator. The form evaluator
/// reads the stored definitions from its own form store, so the evaluator
/// that a caller gives also fixes the store.
pub fn check_form_evaluator(instance: Address, c: &ConfigV3, given: Option<Address>) -> Result<()> {
    match given {
        Some(e) if e != c.form_evaluator => bail!(
            "config() at {instance} names the form evaluator {}, not the form evaluator given with --form-evaluator ({e}); nothing is run or sent",
            c.form_evaluator
        ),
        _ => Ok(()),
    }
}

/// An error when `code`, the code at the form evaluator that the
/// configuration `c` of the instance at `instance` names, does not have the
/// keccak256 `c.form_evaluator_code_hash`. The instance compares the code
/// hash of its form evaluator with that value on each call to it, and
/// reverts `WrongEvaluatorCode` when they differ.
pub fn check_form_evaluator_code(instance: Address, c: &ConfigV3, code: &[u8]) -> Result<()> {
    let have = keccak256(code);
    if have == c.form_evaluator_code_hash {
        return Ok(());
    }
    let read = if code.is_empty() {
        format!("no code is at the form evaluator {}", c.form_evaluator)
    } else {
        format!(
            "the code at the form evaluator {} ({}) has the keccak256 {have:#x}",
            c.form_evaluator,
            crate::counted(code.len(), "byte", "bytes")
        )
    };
    bail!(
        "{read}, and config() at {instance} gives the formEvaluatorCodeHash {:#x}: each step of the instance reverts WrongEvaluatorCode, and the form store of that form evaluator is not the one the configuration fixes; nothing is run or sent",
        c.form_evaluator_code_hash
    )
}

/// The address that the factory at `factory` gives with `addressOf(c)` at
/// the block `block`: the address of its instance of the configuration `c`
/// (`STEPS.md`, section 3.3).
pub async fn factory_address_of(chain: &Chain, factory: Address, c: &ConfigV3, block: BlockId) -> Result<Address> {
    let out = chain.view_raw_at(factory, address_of_call(c), block).await?;
    if out.len() != 32 || out[..12].iter().any(|&b| b != 0) {
        bail!(
            "{factory} answers addressOf(config) with 0x{} ({}), which is not one address (an address with no contract answers 0x)",
            form::hex(&out),
            crate::counted(out.len(), "byte", "bytes")
        );
    }
    Ok(Address::from_slice(&out[12..]))
}

/// An error when `at`, the address that the factory at `factory` gives for
/// the configuration of the instance at `instance`, is not `instance`.
pub fn check_factory(instance: Address, factory: Address, at: Address) -> Result<()> {
    if at != instance {
        bail!(
            "the factory {factory} gives addressOf(config()) = {at} for the configuration that config() at {instance} returns: {instance} is not that factory's instance of its configuration; nothing is run or sent"
        );
    }
    Ok(())
}

/// The instance's `progress()` at the block `block`, when its run moved
/// since `state` was read: another step count, or another run status.
/// `None` when it did not move. A step sized and estimated at `state` does
/// other steps once the run moved, so the caller sizes it again.
pub async fn progress_moved(chain: &Chain, state: &State, block: BlockId) -> Result<Option<Progress>> {
    let now = chain.view_at(state.address, IBundleJudgeV3::progressCall {}, block).await?;
    let moved = now.steps != state.progress.steps || now.run != state.progress.run;
    Ok(moved.then_some(now))
}

/// What the second read before a send of `step` gives when the run moved,
/// or what [`read_again`] gives: the instance's state, read again at the
/// block `head`, and the gas cap from the most gas of one transaction at
/// that block ([`Chain::transaction_gas`]).
#[derive(Clone, Debug)]
pub struct Moved {
    pub state: State,
    pub head: Head,
    pub gas_cap: u64,
}

/// The second read before a send of `step`. It reads a new latest block,
/// and the run's `progress()` at that block. `None` when the run did not
/// move since `state` was read. When the run moved, it reads the state of
/// the instance again at that block, with the checks of [`read_state_at`]
/// and `pins`, and the gas cap again from the most gas of one transaction
/// at that block ([`Chain::transaction_gas`], [`Sending::sizing_cap`]), so
/// that the step is sized again on one block.
pub async fn read_again_if_moved(chain: &Chain, state: &State, sending: &Sending, pins: Pins) -> Result<Option<Moved>> {
    let head = chain.head().await?;
    let block = BlockId::number(head.number);
    if progress_moved(chain, state, block).await?.is_none() {
        return Ok(None);
    }
    read_at(chain, state.address, head, sending, pins).await.map(Some)
}

/// Reads a new latest block, and the state of the instance at `instance`
/// again at that block, with the checks of [`read_state_at`] and `pins`,
/// and the gas cap from the most gas of one transaction at that block,
/// whether the run moved or not. After a `step` that ran out of gas, the
/// step is sized again on this block: the run can have moved, and the
/// estimate of the same steps can differ at a new block.
pub async fn read_again(chain: &Chain, instance: Address, sending: &Sending, pins: Pins) -> Result<Moved> {
    let head = chain.head().await?;
    read_at(chain, instance, head, sending, pins).await
}

/// The [`Moved`] of the instance at `instance` at the block `head`.
async fn read_at(chain: &Chain, instance: Address, head: Head, sending: &Sending, pins: Pins) -> Result<Moved> {
    let block = BlockId::number(head.number);
    let state = read_state_at(chain, instance, block, pins).await?;
    let gas_cap = sending.sizing_cap(chain.transaction_gas(&head).await?)?;
    Ok(Moved { state, head, gas_cap })
}

/// What `rules forward` reads before it sends `forward(pools, id)`, all at
/// the block `head`: the state of the instance with its checks, the pool,
/// and the instance's `forwardBalance(pools, id)`.
#[derive(Clone, Debug)]
pub struct ForwardView {
    pub state: State,
    pub head: Head,
    pub pool: Pool,
    pub balance: U256,
}

/// Reads the latest block, then the [`ForwardView`] of the pool `id` on
/// `pools` for the instance at `instance` at that block. The forward window
/// is open or closed at the time of that block.
pub async fn forward_view(
    chain: &Chain,
    instance: Address,
    pools: Address,
    id: U256,
    pins: Pins,
) -> Result<ForwardView> {
    let head = chain.head().await?;
    let block = BlockId::number(head.number);
    let state = read_state_at(chain, instance, block, pins).await?;
    let pool = chain.view_at(pools, IPools::poolCall { id }, block).await?;
    let balance = chain.view_at(instance, IBundleJudgeV3::forwardBalanceCall { pools, id }, block).await?;
    Ok(ForwardView { state, head, pool, balance })
}

/// What `rules fund` reads before a deposit, all at the block `head`: the
/// state of the instance with its checks, the funder's balance and
/// allowance to the instance on the instance's token, and the funder's
/// share of the fund.
#[derive(Clone, Debug)]
pub struct FundView {
    pub state: State,
    pub head: Head,
    pub balance: U256,
    pub allowance: U256,
    pub share: U256,
}

/// Reads the latest block, then the [`FundView`] of `funder` for the
/// instance at `instance` at that block. The share is of the step fund, or,
/// with `pool` (a Pools contract and a pool id), of the forward fund of
/// that pool.
pub async fn fund_view(
    chain: &Chain,
    instance: Address,
    funder: Address,
    pool: Option<(Address, U256)>,
    pins: Pins,
) -> Result<FundView> {
    let head = chain.head().await?;
    let block = BlockId::number(head.number);
    let state = read_state_at(chain, instance, block, pins).await?;
    let balance = chain.view_at(state.token, IERC20::balanceOfCall { owner: funder }, block).await?;
    let allowance =
        chain.view_at(state.token, IERC20::allowanceCall { owner: funder, spender: instance }, block).await?;
    let share = match pool {
        Some((pools, id)) => {
            chain.view_at(instance, IBundleJudgeV3::forwardFundOfCall { pools, id, funder }, block).await?
        }
        None => chain.view_at(instance, IBundleJudgeV3::fundOfCall { funder }, block).await?,
    };
    Ok(FundView { state, head, balance, allowance, share })
}

/// Runs the reference evaluator from the start for at most `bound` steps,
/// or to its end when `bound` is `None`.
pub fn run_reference(
    stored: &Stored,
    entry: Key,
    argument: eval::U256,
    labels: eval::RunLabels,
    parts: Vec<eval::Part>,
    bound: Option<u64>,
) -> Result<Reference> {
    let mut m = eval::Machine::begin(stored, entry, argument, labels, parts).map_err(|e| anyhow!("{e}"))?;
    match bound {
        Some(n) => {
            m.step(n);
        }
        None => {
            m.run_to_end();
        }
    }
    Ok(Reference { status: m.status(), result: m.result(), steps: m.steps() })
}

/// The run labels of a configuration, for the reference evaluator.
pub fn run_labels(c: &ConfigV3) -> eval::RunLabels {
    let l = &c.run_labels;
    eval::RunLabels { cell: l.cell.0, end: l.end.0, record: l.record.0, zero: l.zero.0, succ: l.succ.0 }
}

/// The steps that the form evaluator has done on the instance's run, from
/// its `stateOf(instance, 0)` at the block `block`, the block of `state`.
pub async fn evaluator_steps(chain: &Chain, state: &State, block: BlockId) -> Result<U256> {
    let call = IFormEvaluator::stateOfCall { owner: state.address, runId: U256::ZERO };
    let s = chain.view_at(state.config.form_evaluator, call, block).await?;
    Ok(s.steps)
}

/// The next step that is due on an instance.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Due {
    /// The instance is not on the stepped route.
    NotStepped,
    /// The instance ended `Undecided`, with this cause and index.
    Undecided { cause: u8, index: U256 },
    /// The instance is `Final`: `forward` is due on its parent pools.
    Final,
    /// `publishParts` of the parts from index `from`, with this tail.
    Publish { from: usize, chunk: Vec<Part>, tail: B256 },
    /// `readParts` of the parts from index `from`, with this tail.
    Read { from: usize, chunk: Vec<Part>, tail: B256 },
    /// Every published part is read, and the rest of the list is not
    /// published.
    Waiting { published: U256 },
    /// `step` is due.
    Run,
}

/// The next step that is due, from the instance's state and the parts that
/// the tool has. `file` tells whether the parts came from a parts file
/// (which allows a publish).
pub fn plan(state: &State, known: &Known, file: bool) -> Result<Due> {
    let p = &state.progress;
    if state.config.route != abi::ROUTE_STEPPED {
        return Ok(Due::NotStepped);
    }
    match state.phase {
        abi::PHASE_UNDECIDED => return Ok(Due::Undecided { cause: p.cause, index: p.causeIndex }),
        abi::PHASE_FINAL => return Ok(Due::Final),
        0 => {}
        other => bail!("the phase is {}, which the stepped route does not have", abi::name_of(&abi::PHASES, other)),
    }
    if file && p.publishCursor != B256::ZERO {
        let from = to_usize(p.published, "the publish cursor")?;
        if from > known.len() || known.hashes[from] != p.publishCursor {
            bail!("the parts file does not give the publish cursor's hash at index {from}");
        }
        let (chunk, tail) = known.chunk(from, known.len());
        return Ok(Due::Publish { from, chunk, tail });
    }
    match p.run {
        abi::RUN_NONE | abi::RUN_BEGUN => {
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
                let (chunk, tail) = known.chunk(read, known.len());
                return Ok(Due::Read { from: read, chunk, tail });
            }
            Ok(Due::Waiting { published: p.published })
        }
        abi::RUN_RUNNING => Ok(Due::Run),
        other => bail!(
            "the run is {} and the phase is None, which the stepped route does not allow",
            abi::name_of(&abi::RUN_STATUSES, other)
        ),
    }
}

/// The calldata of `publishParts(chunk, tail)` or `readParts(chunk, tail)`.
pub fn chunk_call(publish: bool, chunk: Vec<Part>, tail: B256) -> Bytes {
    if publish {
        IBundleJudgeV3::publishPartsCall { chunk, tail }.abi_encode().into()
    } else {
        IBundleJudgeV3::readPartsCall { chunk, tail }.abi_encode().into()
    }
}

/// The calldata of `step(maxSteps)`.
pub fn step_call(max_steps: u64) -> Bytes {
    IBundleJudgeV3::stepCall { maxSteps: U256::from(max_steps) }.abi_encode().into()
}

/// The next size after a size that did not fit: half, rounded up, or
/// `None` at 1 or 0.
pub fn halve(size: u64) -> Option<u64> {
    (size > 1).then(|| size.div_ceil(2))
}

/// The largest size, from `n` down by halves, whose transaction the node
/// estimates at most `gas_cap` gas.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Fit {
    /// The size, its estimate and its calldata.
    Fits { size: u64, gas: u64, data: Bytes },
    /// Even the smallest size failed: the failure of the call, the estimate
    /// that was more than the cap, or the message of the node's error answer
    /// ([`Estimated::Refused`]).
    Fails { size: u64, failed: Option<CallFailure>, gas: Option<u64>, refused: Option<String> },
}

/// A size whose estimate the node refused with an error answer
/// ([`Estimated::Refused`]), and the node's message.
pub type Refusal = (u64, String);

/// Finds the largest size of a transaction to `to`, from `n` down by
/// halves, that the node estimates within `gas_cap` (the gas limit of the
/// block `block`, as [`crate::tx::Sending::sizing_cap`] gives it). Each
/// estimate is on the state of the block `block`, the block of the state
/// that gave `n`. `data_for(size)` gives the calldata of a size. A size
/// whose estimate reverts, is more than `gas_cap`, or gets an error answer
/// of the node ([`Estimated::Refused`]) does not fit.
pub async fn fit(
    chain: &Chain,
    from: Option<Address>,
    to: Address,
    n: u64,
    gas_cap: u64,
    block: BlockId,
    data_for: &dyn Fn(u64) -> Bytes,
) -> Result<Fit> {
    Ok(fit_with_refusal(chain, from, to, n, gas_cap, block, data_for).await?.0)
}

/// [`fit`], and the smallest size whose estimate the node refused with an
/// error answer, when there is one.
pub async fn fit_with_refusal(
    chain: &Chain,
    from: Option<Address>,
    to: Address,
    n: u64,
    gas_cap: u64,
    block: BlockId,
    data_for: &dyn Fn(u64) -> Bytes,
) -> Result<(Fit, Option<Refusal>)> {
    let mut size = n;
    let mut refusal: Option<Refusal> = None;
    loop {
        let data = data_for(size);
        let (failed, gas, refused) = match chain.estimate_size_at(from, to, &data, block).await? {
            Estimated::Gas(gas) if gas <= gas_cap => return Ok((Fit::Fits { size, gas, data }, refusal)),
            Estimated::Gas(gas) => (None, Some(gas), None),
            Estimated::Failed(failure) => (Some(failure), None, None),
            Estimated::Refused(message) => {
                // The sizes go down, so this is the smallest size refused.
                refusal = Some((size, message.clone()));
                (None, None, Some(message))
            }
        };
        match halve(size) {
            Some(next) => size = next,
            None => return Ok((Fit::Fails { size, failed, gas, refused }, refusal)),
        }
    }
}

/// Why a size does not fit: the failure of the call in its estimate, or the
/// estimate that is more than the gas cap.
pub type Miss = (Option<CallFailure>, Option<u64>);

/// The search for a `maxSteps` whose `step` the node estimates within a gas
/// cap, with no count of the steps left: from 1, the size is doubled while
/// it fits; then the gap between the largest size tried that fits and the
/// smallest that does not is halved until they are next to each other.
/// Because the gas of `step` is not monotone in `maxSteps` (an end-of-call
/// flush depends on the state reached at the stopping step, and a finishing
/// call skips the final flush), a larger size can also fit beyond the one
/// found.
///
/// `step(n)` with `n` above the steps left does only the steps left, so
/// when a doubled size gets the same estimate as the size before it, the
/// search pauses ([`StepSearch::leveled`]). If a caller checks that the
/// smaller size has not finished the run (the equal estimate came from
/// non-monotonic flush gas), calling [`StepSearch::not_finished`] promotes
/// the doubled size and resumes doubling from there.
///
/// A search made with [`StepSearch::up_to`] estimates no size above its
/// bound: the doubling stops at the bound. A sender bounds the search after
/// a mined `step` of `n` steps ran out of gas, to `n` halved.
#[derive(Clone, Debug, Default)]
pub struct StepSearch {
    /// The largest size that the search may estimate, when it has one.
    bound: Option<u64>,
    /// The largest size known to fit, with its estimate.
    fits: Option<(u64, u64)>,
    /// The smallest size known not to fit.
    fails: Option<u64>,
    /// Why size 1 does not fit: the failure of the call, its estimate above
    /// the cap, or the message of the node's error answer.
    first_miss: Option<(Option<CallFailure>, Option<u64>, Option<String>)>,
    /// The smallest size whose estimate the node refused with an error
    /// answer, and the node's message.
    refusal: Option<Refusal>,
    /// The doubled `(size, gas)` that matched `fits`'s gas estimate while
    /// doubling, pausing the search until the caller either stops or calls
    /// [`StepSearch::not_finished`].
    level: Option<(u64, u64)>,
}

impl StepSearch {
    /// A search that estimates no size above `bound` (when it is given; a
    /// bound of 0 is taken as 1, because a step of 0 steps does nothing).
    pub fn up_to(bound: Option<u64>) -> StepSearch {
        StepSearch { bound: bound.map(|b| b.max(1)), ..StepSearch::default() }
    }

    /// The next size to estimate, or `None` when the search is over or
    /// paused on an equal doubled estimate ([`StepSearch::leveled`]).
    pub fn next_size(&self) -> Option<u64> {
        if self.level.is_some() {
            return None;
        }
        match (self.fits, self.fails) {
            (None, None) => Some(1),
            (None, Some(_)) => None,
            (Some((lo, _)), None) => match self.bound {
                Some(b) if lo >= b => None,
                Some(b) => Some(lo.saturating_mul(2).min(b)),
                None => lo.checked_mul(2),
            },
            (Some((lo, _)), Some(hi)) if hi - lo > 1 => Some(lo + (hi - lo) / 2),
            (Some(_), Some(_)) => None,
        }
    }

    /// The smaller size `lo` when doubling paused because a larger size
    /// returned the same gas estimate as `lo`, or `None` otherwise.
    pub fn leveled(&self) -> Option<u64> {
        self.level.and(self.fits.map(|(lo, _)| lo))
    }

    /// Resumes doubling after [`StepSearch::leveled`] when the caller knows
    /// that `lo` does not finish the run: promotes the doubled size that
    /// matched `lo`'s estimate and clears the pause.
    pub fn not_finished(&mut self) {
        if let Some((size, gas)) = self.level.take() {
            self.fits = Some((size, gas));
        }
    }

    /// Records the answer for `size`: its estimate when it fits, else why
    /// it does not.
    pub fn record(&mut self, size: u64, answer: std::result::Result<u64, Miss>) {
        match answer {
            Ok(gas) => {
                if let Some((lo, lo_gas)) = self.fits
                    && self.fails.is_none()
                    && size > lo
                    && gas == lo_gas
                {
                    self.level = Some((size, gas));
                    return;
                }
                self.fits = Some((size, gas));
            }
            Err((failed, gas)) => self.miss(size, (failed, gas, None)),
        }
    }

    /// Records that the node refused the estimate of `size` with an error
    /// answer, with the node's message ([`Estimated::Refused`]): the size
    /// does not fit.
    pub fn record_refused(&mut self, size: u64, message: String) {
        if self.refusal.as_ref().is_none_or(|(smallest, _)| size < *smallest) {
            self.refusal = Some((size, message.clone()));
        }
        self.miss(size, (None, None, Some(message)));
    }

    fn miss(&mut self, size: u64, why: (Option<CallFailure>, Option<u64>, Option<String>)) {
        self.fails = Some(size);
        if size == 1 {
            self.first_miss = Some(why);
        }
    }

    /// The smallest size whose estimate the node refused with an error
    /// answer so far, and the node's message.
    pub fn refusal(&self) -> Option<&Refusal> {
        self.refusal.as_ref()
    }

    /// The result of the search: the size that fits, or size 1 with why it
    /// does not.
    pub fn result(self) -> Fit {
        match self.fits {
            Some((size, gas)) => Fit::Fits { size, gas, data: step_call(size) },
            None => {
                let (failed, gas, refused) = self.first_miss.unwrap_or((None, None, None));
                Fit::Fails { size: 1, failed, gas, refused }
            }
        }
    }
}

/// Drives `search` against `chain` until [`StepSearch::next_size`] returns
/// `None` (either finished, or paused at [`StepSearch::leveled`]).
pub async fn drive_step_search(
    chain: &Chain,
    from: Option<Address>,
    to: Address,
    gas_cap: u64,
    block: BlockId,
    search: &mut StepSearch,
) -> Result<()> {
    while let Some(size) = search.next_size() {
        match chain.estimate_size_at(from, to, &step_call(size), block).await? {
            Estimated::Gas(gas) if gas <= gas_cap => search.record(size, Ok(gas)),
            Estimated::Gas(gas) => search.record(size, Err((None, Some(gas)))),
            Estimated::Failed(failure) => search.record(size, Err((Some(failure), None))),
            Estimated::Refused(message) => search.record_refused(size, message),
        }
    }
    Ok(())
}

/// Finds a `maxSteps` of a `step` to `to` that the node estimates within
/// `gas_cap` (the gas limit of the block `block`, as
/// [`crate::tx::Sending::sizing_cap`] gives it), by the search of
/// [`StepSearch`]. It needs no reference run. The estimate is for the steps
/// from where the run is at the block `block`, the block of the state that
/// the reference uses; when another sender's step lands first, the same
/// `maxSteps` does later steps. A size whose estimate reverts, is more than
/// `gas_cap`, or gets an error answer of the node ([`Estimated::Refused`])
/// does not fit.
pub async fn fit_steps(chain: &Chain, from: Option<Address>, to: Address, gas_cap: u64, block: BlockId) -> Result<Fit> {
    Ok(fit_steps_with_refusal(chain, from, to, gas_cap, block).await?.0)
}

/// [`fit_steps`], and the smallest size whose estimate the node refused
/// with an error answer, when there is one.
pub async fn fit_steps_with_refusal(
    chain: &Chain,
    from: Option<Address>,
    to: Address,
    gas_cap: u64,
    block: BlockId,
) -> Result<(Fit, Option<Refusal>)> {
    fit_steps_up_to(chain, from, to, gas_cap, block, None).await
}

/// [`fit_steps_with_refusal`], with no size above `bound` estimated when a
/// bound is given ([`StepSearch::up_to`]).
pub async fn fit_steps_up_to(
    chain: &Chain,
    from: Option<Address>,
    to: Address,
    gas_cap: u64,
    block: BlockId,
    bound: Option<u64>,
) -> Result<(Fit, Option<Refusal>)> {
    let mut search = StepSearch::up_to(bound);
    drive_step_search(chain, from, to, gas_cap, block, &mut search).await?;
    let refusal = search.refusal().cloned();
    Ok((search.result(), refusal))
}

/// A `uint256` as a `usize`, or an error naming it.
pub fn to_usize(v: U256, name: &str) -> Result<usize> {
    usize::try_from(v).map_err(|_| anyhow!("{name} ({v}) is too large for this computer"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::abi::{RunLabels, RunState};
    use crate::parts::{hashes, head};

    fn part(n: u8) -> Part {
        Part {
            pools: Address::repeat_byte(n),
            id: U256::from(n),
            claim: B256::repeat_byte(n),
            kind: B256::repeat_byte(1),
            qualifier: B256::ZERO,
        }
    }

    fn state(parts: &[Part], published: usize, read: usize, run: u8, phase: u8) -> State {
        let h = hashes(parts);
        let config = ConfigV3 {
            content: B256::ZERO,
            logic: B256::ZERO,
            parts: vec![],
            outcome_of: vec![],
            route: abi::ROUTE_STEPPED,
            rule: B256::ZERO,
            submitter: Address::ZERO,
            submit_bond: 0,
            challenge_bond: 0,
            challenge_window: 0,
            fallback_judge: Address::ZERO,
            fallback_window: 0,
            fallback_fee: 0,
            evaluator: Address::ZERO,
            evaluator_code_hash: B256::ZERO,
            evaluator_gas: 0,
            entry_key: B256::ZERO,
            form_evaluator: Address::ZERO,
            form_evaluator_code_hash: B256::ZERO,
            parts_head: head(parts),
            argument: U256::ZERO,
            run_labels: RunLabels {
                cell: B256::ZERO,
                end: B256::ZERO,
                record: B256::ZERO,
                zero: B256::ZERO,
                succ: B256::ZERO,
            },
            kind_words: vec![],
            kind_labels: vec![],
            qualifier_words: vec![],
            qualifier_labels: vec![],
            unruled_label: B256::ZERO,
            verdict_labels: vec![],
            rate_per_part_read: U256::ZERO,
            rate_per_eval_step: U256::ZERO,
            rate_per_forward: U256::ZERO,
        };
        State {
            address: Address::ZERO,
            config_hash: config.hash(),
            config,
            progress: Progress {
                published: U256::from(published),
                publishCursor: h[published],
                read: U256::from(read),
                readCursor: h[read],
                run,
                steps: U256::ZERO,
                cause: 0,
                causeIndex: U256::ZERO,
            },
            phase,
            token: Address::ZERO,
            fund_balance: U256::ZERO,
            verdict: U256::ZERO,
            reasons: B256::ZERO,
            fee_to: Address::ZERO,
            snapshot_hash: B256::ZERO,
            factory: None,
        }
    }

    fn file(parts: &[Part]) -> Known {
        Known::whole(parts.to_vec(), head(parts)).unwrap()
    }

    fn logs(parts: &[Part], published: usize) -> Known {
        let h = hashes(parts);
        Known::prefix(parts[..published].to_vec(), h[published], h[0]).unwrap()
    }

    #[test]
    fn with_a_file_publish_comes_first() {
        let parts: Vec<Part> = (0..5).map(part).collect();
        let s = state(&parts, 2, 0, abi::RUN_NONE, 0);
        match plan(&s, &file(&parts), true).unwrap() {
            Due::Publish { from, chunk, tail } => {
                assert_eq!(from, 2);
                assert_eq!(chunk, parts[2..].to_vec());
                assert_eq!(tail, B256::ZERO);
            }
            d => panic!("{d:?}"),
        }
    }

    #[test]
    fn without_a_file_reads_only_published_parts() {
        let parts: Vec<Part> = (0..5).map(part).collect();
        let s = state(&parts, 3, 1, abi::RUN_BEGUN, 0);
        match plan(&s, &logs(&parts, 3), false).unwrap() {
            Due::Read { from, chunk, tail } => {
                assert_eq!(from, 1);
                assert_eq!(chunk, parts[1..3].to_vec());
                assert_eq!(tail, hashes(&parts)[3]);
            }
            d => panic!("{d:?}"),
        }
        let s = state(&parts, 3, 3, abi::RUN_BEGUN, 0);
        assert_eq!(plan(&s, &logs(&parts, 3), false).unwrap(), Due::Waiting { published: U256::from(3) });
        // Nothing published at all.
        let s = state(&parts, 0, 0, abi::RUN_NONE, 0);
        assert_eq!(plan(&s, &logs(&parts, 0), false).unwrap(), Due::Waiting { published: U256::ZERO });
    }

    #[test]
    fn every_part_published_reads_to_the_end() {
        let parts: Vec<Part> = (0..4).map(part).collect();
        let s = state(&parts, 4, 2, abi::RUN_BEGUN, 0);
        match plan(&s, &logs(&parts, 4), false).unwrap() {
            Due::Read { from, chunk, tail } => {
                assert_eq!((from, chunk.len(), tail), (2, 2, B256::ZERO));
            }
            d => panic!("{d:?}"),
        }
    }

    #[test]
    fn an_empty_list_is_read_with_an_empty_chunk() {
        let s = state(&[], 0, 0, abi::RUN_NONE, 0);
        assert_eq!(plan(&s, &logs(&[], 0), false).unwrap(), Due::Read { from: 0, chunk: vec![], tail: B256::ZERO });
        assert_eq!(plan(&s, &file(&[]), true).unwrap(), Due::Read { from: 0, chunk: vec![], tail: B256::ZERO });
    }

    #[test]
    fn running_final_undecided_and_other_routes() {
        let parts: Vec<Part> = (0..2).map(part).collect();
        let s = state(&parts, 2, 2, abi::RUN_RUNNING, 0);
        assert_eq!(plan(&s, &file(&parts), true).unwrap(), Due::Run);
        let s = state(&parts, 2, 2, 3, abi::PHASE_FINAL);
        assert_eq!(plan(&s, &file(&parts), true).unwrap(), Due::Final);
        let mut s = state(&parts, 2, 1, 1, abi::PHASE_UNDECIDED);
        s.progress.cause = 4;
        s.progress.causeIndex = U256::from(1);
        assert_eq!(plan(&s, &file(&parts), true).unwrap(), Due::Undecided { cause: 4, index: U256::from(1) });
        let mut s = state(&parts, 2, 2, abi::RUN_RUNNING, 0);
        s.config.route = 0;
        assert_eq!(plan(&s, &file(&parts), true).unwrap(), Due::NotStepped);
    }

    #[test]
    fn a_wrong_cursor_hash_is_an_error() {
        let parts: Vec<Part> = (0..3).map(part).collect();
        let mut s = state(&parts, 3, 1, abi::RUN_BEGUN, 0);
        s.progress.readCursor = B256::repeat_byte(9);
        assert!(plan(&s, &file(&parts), true).is_err());
    }

    fn pairs(parts: &[Part]) -> Vec<(U256, Part)> {
        parts.iter().enumerate().map(|(i, p)| (U256::from(i), p.clone())).collect()
    }

    #[test]
    fn logs_past_the_publish_cursor_are_left_out() {
        let parts: Vec<Part> = (0..5).map(part).collect();
        let s = state(&parts, 3, 0, abi::RUN_BEGUN, 0);
        // The logs were read at a later block than the state: two more
        // parts were published in between.
        let k = published_from(&pairs(&parts), &s).unwrap();
        assert_eq!(k.parts, parts[..3].to_vec());
        assert_eq!(k.hashes, hashes(&parts)[..4].to_vec());
        assert!(!k.whole);
        // One extra log, past the cursor.
        let k = published_from(&pairs(&parts[..4]), &s).unwrap();
        assert_eq!(k.len(), 3);
        // Exactly the logs below the cursor.
        assert_eq!(published_from(&pairs(&parts[..3]), &s).unwrap().len(), 3);
        // Too few logs: the block range misses some.
        assert!(published_from(&pairs(&parts[..2]), &s).is_err());
    }

    /// The size that the search finds with the estimates of `gas`, and the
    /// number of estimates it asked for.
    fn search_with(gas: impl Fn(u64) -> u64, cap: u64) -> (Option<(u64, u64)>, usize) {
        let mut search = StepSearch::default();
        let mut asked = 0;
        while let Some(n) = search.next_size() {
            asked += 1;
            let g = gas(n);
            search.record(n, if g <= cap { Ok(g) } else { Err((None, Some(g))) });
        }
        match search.result() {
            Fit::Fits { size, gas, data } => {
                assert_eq!(data, step_call(size));
                (Some((size, gas)), asked)
            }
            Fit::Fails { size, gas, .. } => {
                assert_eq!(size, 1);
                assert!(gas.is_some());
                (None, asked)
            }
        }
    }

    #[test]
    fn step_sizes_by_doubling_and_halving() {
        // 1,000 steps left, each with the same gas.
        let gas = |n: u64| 21_000 + 100 * n.min(1_000);
        // Every step left fits: the search stops when the estimate stops
        // growing.
        let (found, asked) = search_with(gas, u64::MAX);
        assert_eq!(found, Some((1_024, gas(1_000))));
        assert_eq!(asked, 12);
        // Only 300 steps fit under the cap.
        assert_eq!(search_with(gas, gas(300)).0, Some((300, gas(300))));
        // One step fits, and two do not.
        assert_eq!(search_with(gas, gas(1)).0, Some((1, gas(1))));
        // Not one step fits.
        assert_eq!(search_with(gas, gas(1) - 1).0, None);
        // A run with an astronomical number of steps left: the search asks
        // for a number of estimates that grows with the logarithm of the
        // size that fits, and never needs the steps left.
        let endless = |n: u64| 21_000u64.saturating_add(n.saturating_mul(100));
        let (found, asked) = search_with(endless, 30_000_000);
        assert_eq!(found, Some((299_790, endless(299_790))));
        assert!(asked < 64, "{asked} estimates");
    }

    #[test]
    fn non_monotonic_plateau_continues_when_run_is_not_finished() {
        // Non-monotonic flush gas: size 8 happens to cost the same as size 4
        // while 200 steps remain, and sizes >= 200 all finish with the same gas.
        let remaining = 200u64;
        let gas = |n: u64| match n {
            4 | 8 => 50_000,
            n if n >= remaining => 90_000,
            n => 21_000 + 400 * n,
        };
        let mut search = StepSearch::default();
        let mut asked = vec![];
        let mut leveled_at = vec![];
        loop {
            while let Some(n) = search.next_size() {
                asked.push(n);
                search.record(n, Ok(gas(n)));
            }
            let Some(lo) = search.leveled() else {
                break;
            };
            leveled_at.push(lo);
            if lo >= remaining {
                break;
            }
            search.not_finished();
        }
        assert_eq!(leveled_at, vec![4, 256]);
        assert_eq!(asked, vec![1, 2, 4, 8, 16, 32, 64, 128, 256, 512]);
        assert_eq!(search.result(), Fit::Fits { size: 256, gas: 90_000, data: step_call(256) });
    }

    #[test]
    fn non_monotonic_dip_and_bounded_plateau_resume_cleanly() {
        // A dip (gas(8) < gas(4)) keeps doubling without pausing.
        let dip = |n: u64| match n {
            1 => 30_000,
            2 => 40_000,
            4 => 80_000,
            8 => 45_000,
            _ => 50_000,
        };
        assert_eq!(search_with(dip, u64::MAX).0, Some((16, 50_000)));

        // A false plateau that lands on the search's bound promotes to the bound.
        let mut search = StepSearch::up_to(Some(8));
        while let Some(n) = search.next_size() {
            let g = if n == 4 || n == 8 { 50_000 } else { 21_000 + 100 * n };
            search.record(n, Ok(g));
        }
        assert_eq!(search.leveled(), Some(4));
        search.not_finished();
        assert_eq!(search.next_size(), None);
        assert_eq!(search.result(), Fit::Fits { size: 8, gas: 50_000, data: step_call(8) });
    }

    #[test]
    fn the_reference_run_stops_at_its_bound() {
        // `Nat.even` of 2^255 would take more than 2^255 steps. With a
        // bound, the reference returns at the bound, Running.
        let text = format!(
            "{}\nBig : ∀n : Nat -> ∀l : List -> Bool =\n  λn => λl => (Nat.even n)\n",
            include_str!("../../../fixtures/eval/lib.bendtt")
        );
        let f = form::encode_text(text.as_bytes(), "Big").unwrap();
        let mut stored = Stored::new();
        for g in &f.groups {
            stored.store(&g.bytes).unwrap();
        }
        let labels = eval::RunLabels::of_labels(b"Cons", b"Nil", b"Item", b"Zero", b"Succ");
        let big = eval::U256::pow2(255).unwrap();
        let r = run_reference(&stored, f.entry, big, labels, vec![], Some(10_000)).unwrap();
        assert_eq!(r.status, eval::Status::Running);
        assert!(!r.finished());
        assert_eq!(r.steps, 10_000);
        assert_eq!(r.result, [0; 32]);
        // A small argument finishes within the bound.
        let r = run_reference(&stored, f.entry, eval::U256::from_u128(4), labels, vec![], Some(10_000)).unwrap();
        assert!(r.finished());
        assert_eq!(r.status, eval::Status::Value);
        assert!(r.steps < 10_000);
        assert_eq!(r.result, form::keccak256(b"True"));
    }

    #[test]
    fn another_form_evaluator_is_reported() {
        let s = state(&[], 0, 0, abi::RUN_NONE, 0);
        assert!(check_form_evaluator(s.address, &s.config, None).is_ok());
        assert!(check_form_evaluator(s.address, &s.config, Some(Address::ZERO)).is_ok());
        let e = check_form_evaluator(s.address, &s.config, Some(Address::repeat_byte(7))).unwrap_err().to_string();
        assert!(e.contains("names the form evaluator"), "{e}");
    }

    #[test]
    fn the_form_evaluator_code_must_have_its_hash() {
        let mut s = state(&[], 0, 0, abi::RUN_NONE, 0);
        s.config.form_evaluator = Address::repeat_byte(0xfe);
        s.config.form_evaluator_code_hash = keccak256([0x60, 0x01]);
        assert!(check_form_evaluator_code(s.address, &s.config, &[0x60, 0x01]).is_ok());
        let e = check_form_evaluator_code(s.address, &s.config, &[0x60, 0x02]).unwrap_err().to_string();
        assert!(e.contains("formEvaluatorCodeHash") && e.contains("WrongEvaluatorCode"), "{e}");
        assert!(e.contains(&format!("{}", Address::repeat_byte(0xfe))), "{e}");
        let e = check_form_evaluator_code(s.address, &s.config, &[]).unwrap_err().to_string();
        assert!(e.contains("no code is at the form evaluator"), "{e}");
    }

    #[test]
    fn the_factory_must_give_the_instance() {
        let (inst, fac) = (Address::repeat_byte(1), Address::repeat_byte(2));
        assert!(check_factory(inst, fac, inst).is_ok());
        let e = check_factory(inst, fac, Address::repeat_byte(3)).unwrap_err().to_string();
        assert!(e.contains("addressOf") && e.contains(&format!("{fac}")), "{e}");
    }

    // ------------------------------------------------------------------
    // Against a stand-in node.

    const INSTANCE: Address = Address::repeat_byte(0x1a);
    const EVALUATOR: Address = Address::repeat_byte(0xfe);
    const FACTORY: Address = Address::repeat_byte(0xfa);
    const EVALUATOR_CODE: [u8; 3] = [0x60, 0x00, 0x00];
    const TOKEN: Address = Address::repeat_byte(0x70);
    const POOLS: Address = Address::repeat_byte(0x9a);
    const POOL_ID: U256 = U256::from_limbs([3, 0, 0, 0]);
    const FUNDER: Address = Address::repeat_byte(0x11);
    // The values that the commands read besides the state, at the block of
    // the stand-in chain's head. At any other block (`latest` included) the
    // stand-in chain gives other values, so a read at another block shows.
    const BALANCE: u64 = 1_000;
    const ALLOWANCE: u64 = 700;
    const FUND_OF: u64 = 40;
    const FORWARD_FUND_OF: u64 = 50;
    const FORWARD_BALANCE: u64 = 900;

    /// What the stand-in chain holds: its latest block, the instance's
    /// configuration, the code at its form evaluator, the address that the
    /// factory's `addressOf` gives, the instance's step count, and the
    /// estimate of `step(n)`.
    #[derive(Clone)]
    struct World {
        head: Head,
        config: ConfigV3,
        evaluator_code: Vec<u8>,
        address_of: Address,
        steps: u64,
        gas_of_steps: fn(u64) -> u64,
        /// The gas information contract at `abi::ARB_GAS_INFO`, when the
        /// chain has one: the value of `getMaxTxGasLimit` (`None` when the
        /// view reverts, as on a chain before it), and the third value of
        /// `getGasAccountingParams`.
        gas_info: Option<(Option<u64>, u64)>,
    }

    fn world() -> World {
        let mut config = state(&[], 0, 0, abi::RUN_RUNNING, 0).config;
        config.form_evaluator = EVALUATOR;
        config.form_evaluator_code_hash = keccak256(EVALUATOR_CODE);
        World {
            head: Head { number: 100, timestamp: 15, gas_limit: 30_000_000 },
            config,
            evaluator_code: EVALUATOR_CODE.to_vec(),
            address_of: INSTANCE,
            steps: 0,
            gas_of_steps: |n| 21_000 + 100 * n.min(1_000),
            gas_info: None,
        }
    }

    /// The answer of the stand-in chain to one request.
    fn answer(w: &World, method: &str, params: &[serde_json::Value]) -> crate::mock::Reply {
        use crate::mock::{block_of, call_of, hex, no_method, quantity};
        use alloy::sol_types::SolValue;
        let at_head = block_of(params) == Some(format!("{:#x}", w.head.number).as_str());
        // A value at the block of the head, or another value at any other
        // block.
        let pick = |here: u64, elsewhere: u64| U256::from(if at_head { here } else { elsewhere });
        match method {
            "eth_chainId" => Ok(quantity(1)),
            "eth_getBlockByNumber" => Ok(crate::mock::block(w.head)),
            "eth_getCode" => {
                let at = params.first().and_then(crate::mock::address);
                let code: &[u8] = match at {
                    Some(a) if a == INSTANCE => &[0x60, 0x80],
                    Some(a) if a == w.config.form_evaluator => w.evaluator_code.as_slice(),
                    _ => &[],
                };
                Ok(hex(code))
            }
            "eth_estimateGas" => {
                let (_, input) = call_of(params);
                let n = U256::from_be_slice(&input[4..36]).to::<u64>();
                Ok(quantity((w.gas_of_steps)(n)))
            }
            "eth_call" => {
                let (to, input) = call_of(params);
                let selector: [u8; 4] = input.get(..4).and_then(|s| s.try_into().ok()).unwrap_or_default();
                if to == Some(FACTORY) && selector == crate::config::ADDRESS_OF_SELECTOR {
                    return Ok(hex(&w.address_of.abi_encode()));
                }
                if to == Some(w.config.form_evaluator) && selector == IFormEvaluator::stateOfCall::SELECTOR {
                    let zero = B256::ZERO;
                    let run = RunState {
                        status: abi::RUN_RUNNING,
                        entryKey: zero,
                        argument: U256::ZERO,
                        labels: RunLabels { cell: zero, end: zero, record: zero, zero, succ: zero },
                        count: U256::ZERO,
                        steps: pick(w.steps, w.steps + 1),
                        result: zero,
                    };
                    return Ok(hex(&run.abi_encode()));
                }
                if to == Some(TOKEN) && selector == IERC20::balanceOfCall::SELECTOR {
                    return Ok(hex(&pick(BALANCE, 1).abi_encode()));
                }
                if to == Some(TOKEN) && selector == IERC20::allowanceCall::SELECTOR {
                    return Ok(hex(&pick(ALLOWANCE, 2).abi_encode()));
                }
                if to == Some(POOLS) && selector == IPools::poolCall::SELECTOR {
                    // A parent pool of the instance whose forward window is
                    // open at the time of the head; at another block it has
                    // the outcome Yes.
                    let pool = Pool {
                        judge: INSTANCE,
                        lock: 10,
                        outcome: if at_head { 0 } else { 1 },
                        yesOnly: Address::ZERO,
                        ruleBy: 20,
                        noOnly: Address::ZERO,
                        yes: 0,
                        no: 0,
                        judgeFee: 0,
                        stakeMin: 0,
                        remaining: 0,
                        basis: 0,
                        space: B256::ZERO,
                        rules: B256::ZERO,
                        content: w.config.content,
                    };
                    return Ok(hex(&pool.abi_encode()));
                }
                if to == Some(abi::ARB_GAS_INFO)
                    && let Some((per_transaction, per_block)) = w.gas_info
                {
                    // At another block than the head, the values are 1 and
                    // 2, so a read at another block shows in the gas cap.
                    if selector == crate::abi::IArbGasInfo::getMaxTxGasLimitCall::SELECTOR {
                        return match per_transaction {
                            Some(g) => Ok(hex(&pick(g, 1).abi_encode())),
                            None => Err((3, "execution reverted".to_string(), Some("0x".to_string()))),
                        };
                    }
                    if selector == crate::abi::IArbGasInfo::getGasAccountingParamsCall::SELECTOR {
                        let params = (U256::from(7_000_000u64), U256::ZERO, pick(per_block, 2));
                        return Ok(hex(&params.abi_encode()));
                    }
                }
                if to != Some(INSTANCE) {
                    // A node answers a call to an address with no code with
                    // no data.
                    return Ok(hex(&[]));
                }
                let progress = Progress {
                    published: U256::ZERO,
                    publishCursor: B256::ZERO,
                    read: U256::ZERO,
                    readCursor: B256::ZERO,
                    run: abi::RUN_RUNNING,
                    steps: U256::from(w.steps),
                    cause: 0,
                    causeIndex: U256::ZERO,
                };
                let views: Vec<([u8; 4], Vec<u8>)> = vec![
                    (crate::config::selector("config()"), w.config.abi_encode()),
                    (IBundleJudgeV3::configHashCall::SELECTOR, w.config.hash().abi_encode()),
                    (IBundleJudgeV3::progressCall::SELECTOR, progress.abi_encode()),
                    (IBundleJudgeV3::phaseCall::SELECTOR, U256::ZERO.abi_encode()),
                    (IBundleJudgeV3::fundBalanceCall::SELECTOR, U256::ZERO.abi_encode()),
                    (IBundleJudgeV3::verdictCall::SELECTOR, U256::ZERO.abi_encode()),
                    (IBundleJudgeV3::tokenCall::SELECTOR, TOKEN.abi_encode()),
                    (IBundleJudgeV3::feeToCall::SELECTOR, Address::ZERO.abi_encode()),
                    (IBundleJudgeV3::reasonsCall::SELECTOR, B256::ZERO.abi_encode()),
                    (IBundleJudgeV3::snapshotHashCall::SELECTOR, B256::ZERO.abi_encode()),
                    (IBundleJudgeV3::fundOfCall::SELECTOR, pick(FUND_OF, 4).abi_encode()),
                    (IBundleJudgeV3::forwardFundOfCall::SELECTOR, pick(FORWARD_FUND_OF, 5).abi_encode()),
                    (IBundleJudgeV3::forwardBalanceCall::SELECTOR, pick(FORWARD_BALANCE, 6).abi_encode()),
                ];
                match views.into_iter().find(|(s, _)| *s == selector) {
                    Some((_, out)) => Ok(hex(&out)),
                    None => Err(no_method("a view that the stand-in instance does not have")),
                }
            }
            m => Err(no_method(m)),
        }
    }

    /// A stand-in node on a world that a test can change while it runs.
    fn node(w: World) -> (crate::mock::Node, std::sync::Arc<std::sync::Mutex<World>>) {
        let shared = std::sync::Arc::new(std::sync::Mutex::new(w));
        let s = shared.clone();
        (crate::mock::Node::start(move |m, p| answer(&s.lock().unwrap(), m, p)), shared)
    }

    fn read(node: &crate::mock::Node, pins: Pins) -> Result<State> {
        crate::chain::block_on(async {
            let chain = crate::chain::connect(&node.url).await?;
            read_state_at(&chain, INSTANCE, BlockId::number(world().head.number), pins).await
        })
    }

    /// Asserts that each request of `n` that names a block, from the
    /// `from`-th one on, names the block `head`: an `eth_call`, an
    /// `eth_getCode` or an `eth_estimateGas` at `latest` or at another
    /// block fails the test.
    fn all_at(n: &crate::mock::Node, from: usize, head: Head) {
        let blocks = n.blocks();
        let want = format!("{:#x}", head.number);
        assert!(blocks.len() > from, "no request names a block: {blocks:?}");
        for (m, b) in &blocks[from..] {
            assert_eq!(b.as_deref(), Some(want.as_str()), "{m} is not at the block {want}: {blocks:?}");
        }
    }

    #[test]
    fn an_instance_is_read_with_its_checks() {
        let (n, _) = node(world());
        let s = read(&n, Pins::default()).unwrap();
        assert_eq!(s.factory, None);
        let pins = Pins { form_evaluator: Some(EVALUATOR), factory: Some(FACTORY) };
        let s = read(&n, pins).unwrap();
        assert_eq!(s.factory, Some(FACTORY));
    }

    #[test]
    fn other_code_at_the_form_evaluator_is_refused() {
        let mut w = world();
        w.evaluator_code = vec![0x60, 0x00, 0x01];
        let (n, _) = node(w);
        // With no flag at all: the comparison is made on every read.
        let e = read(&n, Pins::default()).unwrap_err().to_string();
        assert!(e.contains("formEvaluatorCodeHash") && e.contains(&format!("{EVALUATOR}")), "{e}");
        assert!(e.contains(&format!("{INSTANCE}")), "{e}");
        // Nothing is estimated or sent: only code and views were read.
        let m = n.methods();
        assert!(m.iter().all(|x| ["eth_chainId", "eth_getCode", "eth_call"].contains(&x.as_str())), "{m:?}");
        // On another route the form evaluator is not used and not compared.
        let mut w = world();
        w.evaluator_code = vec![];
        w.config.route = 0;
        let (n, _) = node(w);
        assert!(read(&n, Pins::default()).is_ok());
    }

    #[test]
    fn an_instance_that_the_factory_does_not_give_is_refused() {
        let mut w = world();
        w.address_of = Address::repeat_byte(0x99);
        let (n, _) = node(w);
        // Without --factory it is read, and its state gives no factory.
        assert_eq!(read(&n, Pins::default()).unwrap().factory, None);
        let e = read(&n, Pins { factory: Some(FACTORY), ..Pins::default() }).unwrap_err().to_string();
        assert!(e.contains(&format!("{FACTORY}")) && e.contains(&format!("{}", Address::repeat_byte(0x99))), "{e}");
        // An address with no contract answers addressOf with no data.
        let none = Address::repeat_byte(0x77);
        let e = read(&n, Pins { factory: Some(none), ..Pins::default() }).unwrap_err().to_string();
        assert!(e.contains("not one address") && e.contains(&format!("{none}")), "{e}");
    }

    #[test]
    fn another_form_evaluator_given_is_refused() {
        let (n, _) = node(world());
        let e = read(&n, Pins { form_evaluator: Some(Address::repeat_byte(0x42)), ..Pins::default() })
            .unwrap_err()
            .to_string();
        assert!(e.contains("--form-evaluator"), "{e}");
    }

    #[test]
    fn a_run_that_moved_is_seen_before_the_send() {
        let (n, shared) = node(world());
        let block = BlockId::number(world().head.number);
        let moved = crate::chain::block_on(async {
            let chain = crate::chain::connect(&n.url).await?;
            let s = read_state_at(&chain, INSTANCE, block, Pins::default()).await?;
            let still = progress_moved(&chain, &s, block).await?;
            // Another sender's step lands: the run is now at step 64.
            shared.lock().unwrap().steps = 64;
            let after = progress_moved(&chain, &s, block).await?;
            Ok((still, after))
        })
        .unwrap();
        assert_eq!(moved.0, None);
        assert_eq!(moved.1.map(|p| p.steps), Some(U256::from(64)));
    }

    #[test]
    fn a_run_that_moved_is_read_again_at_a_new_block() {
        let w = world();
        let gas = w.gas_of_steps;
        let first = w.head;
        let (n, shared) = node(w);
        let s = crate::tx::Sending::default();
        let (still, moved, fit, before) = crate::chain::block_on(async {
            let chain = crate::chain::connect(&n.url).await?;
            let state = read_state_at(&chain, INSTANCE, BlockId::number(first.number), Pins::default()).await?;
            // The run did not move: nothing more is read.
            let still = read_again_if_moved(&chain, &state, &s, Pins::default()).await?;
            // Another sender's step lands in a new block, whose gas limit has
            // room for 200 steps.
            let next = Head { number: first.number + 1, timestamp: first.timestamp + 2, gas_limit: gas(200) };
            {
                let mut w = shared.lock().unwrap();
                w.steps = 64;
                w.head = next;
            }
            let before = n.blocks().len();
            let moved = read_again_if_moved(&chain, &state, &s, Pins::default()).await?.expect("the run moved");
            let fit = fit_steps(&chain, None, INSTANCE, moved.gas_cap, BlockId::number(moved.head.number)).await?;
            Ok((still, moved, fit, before))
        })
        .unwrap();
        assert!(still.is_none(), "{still:?}");
        // The new block, the gas cap from its gas limit, and the state at it.
        assert_eq!(moved.head.number, first.number + 1);
        assert_eq!(moved.gas_cap, gas(200));
        assert_eq!(moved.state.progress.steps, U256::from(64));
        assert!(matches!(fit, Fit::Fits { size: 200, .. }), "{fit:?}");
        // The progress, the state again with its checks, and the estimates:
        // each at the new block.
        all_at(&n, before, moved.head);
    }

    #[test]
    fn the_gas_cap_is_the_most_gas_of_one_transaction_that_the_chain_gives() {
        // An Arbitrum header holds a large gas limit, which is not the gas of
        // one transaction.
        let header = 1u64 << 50;
        let headroom = crate::tx::Sending { gas_headroom: Some(1_000_000), ..crate::tx::Sending::default() };
        let plain = crate::tx::Sending::default();
        let cases = [
            // No gas information contract: the header's gas limit.
            (None, &plain, header),
            (Some((Some(32_000_000), 32_000_000)), &plain, 32_000_000),
            (Some((Some(20_000_000), 32_000_000)), &plain, 20_000_000),
            // A chain without getMaxTxGasLimit: the gas of a block.
            (Some((None, 32_000_000)), &plain, 32_000_000),
            (Some((Some(32_000_000), 32_000_000)), &headroom, 31_000_000),
        ];
        for (info, sending, cap) in cases {
            let mut w = world();
            w.head.gas_limit = header;
            w.gas_info = info;
            let head = w.head;
            let (n, _) = node(w);
            let (gas, again) = crate::chain::block_on(async {
                let chain = crate::chain::connect(&n.url).await?;
                let gas = chain.transaction_gas(&head).await?;
                let again = read_again(&chain, INSTANCE, sending, Pins::default()).await?;
                Ok((gas, again))
            })
            .unwrap();
            assert_eq!(sending.sizing_cap(gas).unwrap(), cap, "{info:?}");
            assert_eq!(again.gas_cap, cap, "{info:?}");
            assert_eq!(again.head, head);
            // Every read, the gas views included, is at the block of the
            // head.
            all_at(&n, 0, head);
        }
    }

    /// The size that a search bounded by `bound` finds with the estimates of
    /// `gas` under `cap`, and the sizes that it estimates, in order.
    fn bounded_search(gas: impl Fn(u64) -> u64, cap: u64, bound: Option<u64>) -> (Option<(u64, u64)>, Vec<u64>) {
        let mut search = StepSearch::up_to(bound);
        let mut asked = vec![];
        while let Some(n) = search.next_size() {
            asked.push(n);
            let g = gas(n);
            search.record(n, if g <= cap { Ok(g) } else { Err((None, Some(g))) });
        }
        let found = match search.result() {
            Fit::Fits { size, gas, .. } => Some((size, gas)),
            Fit::Fails { .. } => None,
        };
        (found, asked)
    }

    #[test]
    fn a_bounded_step_search_estimates_no_size_above_its_bound() {
        let gas = |n: u64| 21_000 + 100 * n.min(1_000);
        // No cap that stops it: the doubling stops at the bound.
        let (found, asked) = bounded_search(gas, u64::MAX, Some(300));
        assert_eq!(found, Some((300, gas(300))));
        assert_eq!(asked, vec![1, 2, 4, 8, 16, 32, 64, 128, 256, 300]);
        // A cap below the bound: the size of a search with no bound.
        assert_eq!(bounded_search(gas, gas(150), Some(300)).0, Some((150, gas(150))));
        assert_eq!(bounded_search(gas, gas(150), None).0, Some((150, gas(150))));
        // Bound 1: one estimate, of one step; a bound of 0 is taken as 1.
        assert_eq!(bounded_search(gas, u64::MAX, Some(1)), (Some((1, gas(1))), vec![1]));
        assert_eq!(bounded_search(gas, u64::MAX, Some(0)), (Some((1, gas(1))), vec![1]));
        // One step above the cap: no size fits, as with no bound.
        assert_eq!(bounded_search(gas, gas(1) - 1, Some(8)).0, None);
        // Each failed transaction halves the bound of the next search, down
        // to one step.
        let mut size = 1_000u64;
        let mut bounds = vec![];
        while let Some(next) = halve(size) {
            bounds.push(next);
            size = bounded_search(gas, u64::MAX, Some(next)).0.expect("a size fits").0;
            assert_eq!(size, next);
        }
        assert_eq!(bounds, vec![500, 250, 125, 63, 32, 16, 8, 4, 2, 1]);
        // On a node, the bounded search asks for no estimate above its bound.
        let asked = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
        let seen = asked.clone();
        let (_node, url) = estimating(move |n, _| {
            seen.lock().unwrap().push(n);
            Ok(crate::mock::quantity(gas(n)))
        });
        let (fit, _) = crate::chain::block_on(async {
            let chain = crate::chain::connect(&url).await?;
            fit_steps_up_to(&chain, None, INSTANCE, u64::MAX, BlockId::number(world().head.number), Some(40)).await
        })
        .unwrap();
        assert_eq!(fit, Fit::Fits { size: 40, gas: gas(40), data: step_call(40) });
        assert_eq!(*asked.lock().unwrap(), vec![1, 2, 4, 8, 16, 32, 40]);
    }

    #[test]
    fn forward_reads_everything_at_one_block() {
        let (n, _) = node(world());
        let pins = Pins { form_evaluator: Some(EVALUATOR), factory: Some(FACTORY) };
        let v = crate::chain::block_on(async {
            let chain = crate::chain::connect(&n.url).await?;
            forward_view(&chain, INSTANCE, POOLS, POOL_ID, pins).await
        })
        .unwrap();
        let head = world().head;
        assert_eq!(v.head, head);
        assert_eq!(v.state.factory, Some(FACTORY));
        assert_eq!(v.balance, U256::from(FORWARD_BALANCE));
        assert_eq!(v.pool.outcome, 0);
        assert!(crate::pools::window_open(&v.pool, v.head.timestamp));
        // The head is read before every other read, and every read is at
        // its block: the checks of the instance, its state, the pool and
        // forwardBalance.
        let m = n.methods();
        let first_read = m.iter().position(|x| x == "eth_call" || x == "eth_getCode").expect("a read");
        assert!(m[..first_read].iter().any(|x| x == "eth_getBlockByNumber"), "{m:?}");
        all_at(&n, 0, head);
    }

    #[test]
    fn fund_reads_everything_at_one_block() {
        for pool in [None, Some((POOLS, POOL_ID))] {
            let (n, _) = node(world());
            let v = crate::chain::block_on(async {
                let chain = crate::chain::connect(&n.url).await?;
                fund_view(&chain, INSTANCE, FUNDER, pool, Pins::default()).await
            })
            .unwrap();
            let head = world().head;
            assert_eq!(v.head, head);
            assert_eq!(v.state.token, TOKEN);
            assert_eq!((v.balance, v.allowance), (U256::from(BALANCE), U256::from(ALLOWANCE)));
            let share = if pool.is_some() { FORWARD_FUND_OF } else { FUND_OF };
            assert_eq!(v.share, U256::from(share));
            // The state with its checks, the balance, the allowance and the
            // share: each at the block of the head.
            all_at(&n, 0, head);
        }
    }

    #[test]
    fn the_evaluator_steps_are_read_at_the_block_of_the_state() {
        let mut w = world();
        w.steps = 12;
        let at = w.head;
        let (n, _) = node(w);
        let steps = crate::chain::block_on(async {
            let chain = crate::chain::connect(&n.url).await?;
            let block = BlockId::number(at.number);
            let s = read_state_at(&chain, INSTANCE, block, Pins::default()).await?;
            evaluator_steps(&chain, &s, block).await
        })
        .unwrap();
        // At another block the stand-in form evaluator gives 13.
        assert_eq!(steps, U256::from(12u8));
        assert!(n.blocks().last().is_some_and(|(m, _)| m == "eth_call"));
        all_at(&n, 0, at);
    }

    #[test]
    fn a_step_with_headroom_is_sized_under_the_cap_less_the_headroom() {
        let (n, _) = node(world());
        let w = world();
        let gas = w.gas_of_steps;
        // The block's gas limit: room for 300 steps and 5,000 gas more.
        let block = gas(300) + 5_000;
        let s = crate::tx::Sending { gas_headroom: Some(5_000), ..crate::tx::Sending::default() };
        let cap = s.sizing_cap(block).unwrap();
        let at = BlockId::number(w.head.number);
        let fit = crate::chain::block_on(async {
            let chain = crate::chain::connect(&n.url).await?;
            fit_steps(&chain, None, INSTANCE, cap, at).await
        })
        .unwrap();
        match fit {
            Fit::Fits { size, gas: g, .. } => {
                assert_eq!((size, g), (300, gas(300)));
                assert_eq!(s.limit(g).unwrap(), block);
            }
            f => panic!("{f:?}"),
        }
        // With no headroom, the size uses the whole block.
        let fit = crate::chain::block_on(async {
            let chain = crate::chain::connect(&n.url).await?;
            fit_steps(&chain, None, INSTANCE, block, at).await
        })
        .unwrap();
        assert!(matches!(fit, Fit::Fits { size: 350, .. }), "{fit:?}");
    }

    /// An error answer whose code and words are not those of a failed call
    /// or of "no such method".
    const TOO_LARGE: i64 = -32099;
    const TOO_LARGE_WORDS: &str = "the request is larger than this node takes";

    /// A stand-in node that answers the estimate of `step(n)` with
    /// `estimate(n, url)`, and the URL to connect to it: the node's URL with
    /// a path, which is also the `url` that `estimate` gets.
    fn estimating(
        estimate: impl Fn(u64, &str) -> crate::mock::Reply + Send + Sync + 'static,
    ) -> (crate::mock::Node, String) {
        let url = std::sync::Arc::new(std::sync::OnceLock::<String>::new());
        let known = url.clone();
        let node = crate::mock::Node::start(move |method, params| match method {
            "eth_chainId" => Ok(crate::mock::quantity(1)),
            "eth_estimateGas" => {
                let (_, input) = crate::mock::call_of(params);
                let n = U256::from_be_slice(&input[4..36]).to::<u64>();
                estimate(n, known.get().map_or("", String::as_str))
            }
            m => Err(crate::mock::no_method(m)),
        });
        let full = format!("{}v1/secret-path", node.url);
        url.set(full.clone()).expect("the URL is set one time");
        (node, full)
    }

    /// [`fit_with_refusal`] of `step(size)`, from `n` down, on the node at
    /// `url`.
    fn chunk_fit(url: &str, n: u64, cap: u64) -> Result<(Fit, Option<Refusal>)> {
        crate::chain::block_on(async {
            let chain = crate::chain::connect(url).await?;
            fit_with_refusal(&chain, None, INSTANCE, n, cap, BlockId::number(world().head.number), &step_call).await
        })
    }

    /// [`fit_steps_with_refusal`] on the node at `url`.
    fn step_fit(url: &str, cap: u64) -> Result<(Fit, Option<Refusal>)> {
        crate::chain::block_on(async {
            let chain = crate::chain::connect(url).await?;
            fit_steps_with_refusal(&chain, None, INSTANCE, cap, BlockId::number(world().head.number)).await
        })
    }

    #[test]
    fn a_size_that_the_node_refuses_does_not_fit_and_the_search_goes_on() {
        fn gas(n: u64) -> u64 {
            21_000 + 100 * n
        }
        fn estimated(n: u64) -> crate::mock::Reply {
            Ok(crate::mock::quantity(gas(n)))
        }
        // Above 20 steps: an error answer with a code and words that are not
        // listed, a revert, or an estimate above the cap. At 20 steps and
        // below: an estimate within the cap.
        fn refuse(n: u64) -> crate::mock::Reply {
            if n > 20 { Err((TOO_LARGE, TOO_LARGE_WORDS.to_string(), None)) } else { estimated(n) }
        }
        fn revert(n: u64) -> crate::mock::Reply {
            if n > 20 { Err((3, "execution reverted".to_string(), Some("0x".to_string()))) } else { estimated(n) }
        }
        let cap = gas(20);
        // Each answer of the node, and whether it is an error answer.
        type Estimate = fn(u64) -> crate::mock::Reply;
        let kinds: [(Estimate, bool); 3] = [(refuse, true), (revert, false), (estimated, false)];
        for (estimate, refused) in kinds {
            let (_node, url) = estimating(move |n, _| estimate(n));
            // From 64 down by halves: 64 and 32 do not fit, 16 fits.
            let (chunk, chunk_refusal) = chunk_fit(&url, 64, cap).unwrap();
            assert_eq!(chunk, Fit::Fits { size: 16, gas: gas(16), data: step_call(16) });
            // Doubled up to 32, then the gap halved: 20 fits, 21 does not.
            let (steps, steps_refusal) = step_fit(&url, cap).unwrap();
            assert_eq!(steps, Fit::Fits { size: 20, gas: gas(20), data: step_call(20) });
            if refused {
                assert_eq!(chunk_refusal.map(|(size, _)| size), Some(32));
                let (size, m) = steps_refusal.expect("a refused size");
                assert_eq!(size, 21);
                assert!(m.contains(TOO_LARGE_WORDS) && m.contains(&TOO_LARGE.to_string()), "{m}");
            } else {
                assert_eq!((chunk_refusal, steps_refusal), (None, None));
            }
            // fit and fit_steps find the same sizes.
            let at = BlockId::number(world().head.number);
            let plain = crate::chain::block_on(async {
                let chain = crate::chain::connect(&url).await?;
                let chunk = fit(&chain, None, INSTANCE, 64, cap, at, &step_call).await?;
                let steps = fit_steps(&chain, None, INSTANCE, cap, at).await?;
                Ok((chunk, steps))
            })
            .unwrap();
            assert_eq!(plain, (chunk, steps));
        }
    }

    #[test]
    fn a_node_that_refuses_every_size_gives_its_message_with_no_url() {
        // The node's message holds the whole URL, with its path.
        let (node, url) = estimating(|_, url| Err((TOO_LARGE, format!("{TOO_LARGE_WORDS} at {url}"), None)));
        for (fit, refusal) in [chunk_fit(&url, 8, u64::MAX).unwrap(), step_fit(&url, u64::MAX).unwrap()] {
            match &fit {
                Fit::Fails { size: 1, failed: None, gas: None, refused: Some(m) } => {
                    assert!(m.contains(TOO_LARGE_WORDS), "{m}");
                    assert!(!m.contains("secret-path") && !m.contains(&url), "{m}");
                    // The URL is shown as its origin, then `/...`.
                    assert!(m.contains(&format!("{}...", node.url)), "{m}");
                    assert_eq!(refusal, Some((1, m.clone())));
                }
                f => panic!("{f:?}"),
            }
        }
    }

    /// The smallest size fails with no revert data: the result of each search
    /// holds the node's message, with no full URL.
    #[test]
    fn a_smallest_size_that_fails_gives_the_message_of_the_node_with_no_url() {
        let (node, url) = estimating(|_, url| Err((-32000, format!("invalid opcode: INVALID at {url}"), None)));
        let message =
            format!("server returned an error response: error code -32000: invalid opcode: INVALID at {}...", node.url);
        let failed = Some(CallFailure { revert: Bytes::new(), message });
        for (fit, refusal) in [chunk_fit(&url, 8, u64::MAX).unwrap(), step_fit(&url, u64::MAX).unwrap()] {
            assert_eq!(fit, Fit::Fails { size: 1, failed: failed.clone(), gas: None, refused: None });
            assert_eq!(refusal, None);
        }
    }

    #[test]
    fn no_such_method_and_no_answer_stop_the_search_at_once() {
        for reply in [crate::mock::no_method("eth_estimateGas"), crate::mock::no_answer()] {
            let r = reply.clone();
            let (node, url) = estimating(move |_, _| Err(r.clone()));
            let errors = [chunk_fit(&url, 64, u64::MAX).unwrap_err(), step_fit(&url, u64::MAX).unwrap_err()];
            // One estimate for each search: the first size.
            let m = node.methods();
            assert_eq!(m.iter().filter(|x| *x == "eth_estimateGas").count(), 2, "{reply:?}: {m:?}");
            for e in errors {
                let text = format!("{e:#}");
                assert!(text.contains("estimating the gas of a call to"), "{text}");
                assert!(!text.contains("secret-path"), "{text}");
            }
        }
    }

    #[test]
    fn halving() {
        let mut sizes = vec![];
        let mut s = Some(10u64);
        while let Some(x) = s {
            sizes.push(x);
            s = halve(x);
        }
        assert_eq!(sizes, vec![10, 5, 3, 2, 1]);
        assert_eq!(halve(0), None);
    }

    #[test]
    fn calldata_selectors() {
        let d = step_call(5);
        assert_eq!(&d[..4], &crate::config::selector("step(uint256)"));
        let d = chunk_call(false, vec![], B256::ZERO);
        assert_eq!(&d[..4], &crate::config::selector("readParts((address,uint256,bytes32,bytes32,bytes32)[],bytes32)"));
        let d = chunk_call(true, vec![], B256::ZERO);
        assert_eq!(
            &d[..4],
            &crate::config::selector("publishParts((address,uint256,bytes32,bytes32,bytes32)[],bytes32)")
        );
    }
}
