//! The binary `rules`: encode, check, store and run forms, and settle an
//! instance on its stepped route. See the README and `STEPS.md`.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use alloy::eips::BlockId;
use alloy::primitives::{Address, B256, Bytes, U256};
use alloy::sol_types::{SolCall, SolEvent};
use anyhow::{Context, Result, anyhow, bail};
use clap::{Args, Parser, Subcommand};
use form::{Group, Key, Stored};
use serde_json::{Value, json};

use sender::abi::{self, IBundleJudgeV3, IERC20, IFormStore, IPools, ITallyJudge};
use sender::chain::{self, Chain, payment};
#[cfg(test)]
use sender::config;
use sender::config::{ConfigV3, parse_address, parse_b256, parse_pool_pair, parse_u256};
use sender::forms::{self, Loaded};
use sender::instance::{self, Due, Fit, Pins, Range, State};
use sender::parts::{self, Known};
use sender::tally as tj;
use sender::tx::{self, Outcome, Sending};
use sender::{counted, counted_after_the, labels, pools, with_kernel_stack};

#[derive(Parser)]
#[command(
    name = "rules",
    version,
    about = "Encode, check, store and run BendTT forms, and settle a BundleJudgeV3 instance in steps or a copy of the tally judge"
)]
struct Cli {
    #[command(subcommand)]
    command: Command,
}

#[derive(Subcommand)]
enum Command {
    /// Encode an entry of BendTT files into the groups of its form.
    Encode(EncodeArgs),
    /// Show the keys of each group, and the address of each group's code.
    Key(KeyArgs),
    /// Run the store's checks on each group of a form, in order.
    Check(CheckArgs),
    /// Run Bend's type check on each group of a form, in order.
    Typecheck(ReadArgs),
    /// Show each group of a form in BendTT syntax.
    Show(ReadArgs),
    /// Store the groups of a form that the form store does not hold.
    Store(StoreArgs),
    /// Run the reference evaluator.
    Eval(EvalArgs),
    /// Read the published parts of an instance and write a parts file.
    Parts(PartsArgs),
    /// Show the state of an instance.
    ///
    /// For a copy of the tally judge in the phase None before begin has run, it also states w_max, a word count that
    /// the answer table of the copy cannot pass, and F_1, the gas for which the step fund pays the first step call,
    /// from the copy's gas table (STEPS.md section 13.11), with the line that F_1 is not a bound because the command
    /// does not have the figures measured on the rule set, and a line when F_1 is more than the gas cap. It refuses
    /// nothing because of F_1.
    Status(StatusArgs),
    /// Find the next step that is due on an instance, simulate it, and send it with --send.
    ///
    /// The command sizes the transaction with the node's gas estimates, under a gas cap: the most gas of one
    /// transaction at the latest block, as read from the chain; that gas less --gas-headroom; or --gas-limit when it
    /// is less. The most gas of one transaction is the gas limit in the block's header, or, on an Arbitrum chain, the
    /// least of that limit and the most gas of one transaction and of one block that the chain's gas information
    /// contract (address 0x6c) gives. When the node returns an error for the estimate of a size, or an estimate above
    /// the gas cap, the command estimates a smaller size, down to one part or one step. When the node returns "no
    /// such method", or when the request gets no JSON-RPC answer, the command stops with an error. Immediately before
    /// it simulates or sends step, it reads a new latest block and the run's progress at that block. When another
    /// sender's step moved the run, it reads the state of the instance at that block, takes the gas cap again at that
    /// block, and sizes and estimates the step again from that state.
    ///
    /// The gas limit of the transaction, and what the wallet's balance must cover (the node refuses a transaction
    /// whose gas limit times its maximum fee per gas is more than the balance; the gas used is what is paid):
    /// without --gas-limit and --gas-headroom, the gas limit is the estimate, and the balance must cover the
    /// estimate times the maximum fee per gas; with --gas-headroom h, the gas limit is the estimate plus h, and the
    /// balance must cover the estimate plus h, times the maximum fee per gas; with --gas-limit l, the gas limit is l,
    /// and the balance must cover l times the maximum fee per gas.
    ///
    /// A step that another sender's step precedes does later steps of the run. When those cost more gas than the
    /// estimate, the transaction runs out of gas and uses its whole gas limit. A reverted transaction changes
    /// nothing on the chain (STEPS.md, section 7.3), so sending again is safe.
    ///
    /// With --send, when the transaction of a step of n steps is mined and runs out of gas, and n is more than 1, the
    /// command reads the state of the instance and the gas cap again at a new latest block, sizes the step again
    /// with at most n halved (rounded up), and sends it. This repeats down to one step, so one command can send more
    /// than one step transaction. A transaction that reverts with gas left, or a step of one step that runs out of
    /// gas, stops the command with an error.
    ///
    /// With --tally-factory, when the instance is a copy of that factory, the command settles the copy as STEPS.md
    /// section 13.12 gives: it publishes and reads packed parts, sizes each read call by the call plan of the copy's
    /// gas table, and, once the tally is frozen, selects the route of the run. When begin has run and firstStepFound()
    /// is true, it selects settle, whatever the number of steps. When begin has run and firstStepFound() is false, it
    /// selects step, also when the memo holds a record of the presented list. When begin has not run and the memo
    /// holds a record, it selects settle, whatever the number of steps. Else it runs the reference evaluator on the
    /// presented list. When the copy's step is 0, it prints that the gas table of the copy pays no gas for a step and
    /// selects settle. When the copy's step is above 0, it selects settle when A of STEPS.md section 13.10
    /// (evaluateFixed + evaluateStep x s) is at most B (begin + answerWord x w + memoCheckEntry x m' + stepCall x
    /// ceil(s / d) + step x s), each at the copy's gas table, and step when it is more. On the route step, it sizes
    /// and sends step. On the route settle, it sends settle when settle with no parent pool fits under the gas cap.
    /// When settle with no parent pool does not fit under the gas cap, it sends step in its place when the memo has no
    /// record of the key, and, when the copy's step is 0, prints before it sends step that the steps of the run are
    /// paid nothing; when the memo has a record of the key, it stops with an error and sends nothing. When the node
    /// answers the estimate of settle with no parent pool with an error that is not a call failure (STEPS.md section
    /// 13.12), it is not known whether settle with no parent pool fits: the command stops with an error that gives
    /// the node's message, sends no step in the place of settle, and sends nothing. When the run is
    /// due, before it selects the route, and again each time it reads the copy again before a send of step, it checks
    /// that the evaluator's code is not an EIP-7702 delegation designator. Before begin has run, it states w_max and
    /// F_1 of the first step call as rules status does. When begin has not run and a step of one step does not fit
    /// under the gas cap, it estimates step(0) at the block of the state, from the address of --key-file, else of
    /// --from, else from no sender address: when that estimate fits, it sends step(0) as the first step call; when
    /// the estimate is more than the gas cap or the node reports that the call runs out of gas, it states that the
    /// copy has no stepped route for that address at the gas cap at that block (with no sender address, that a first
    /// step call from the node's default sender does not fit), and sends nothing; when the estimate fails in another
    /// way, it prints the revert, the node's message, or that the node gave no answer, and sends nothing.
    /// Before it sends step or settle, it prints the estimate of the call's gas, the units of the call, the gas those
    /// units pay at the copy's gas table, the payment from the step fund (and, on settle, from the forward fund of each
    /// named parent pool, or that the balance of that forward fund is not read) at pricePerGas and the fund's balance,
    /// and each cause that applies when those units pay for less gas than the estimate (STEPS.md section 13.12); no
    /// payment line stops the send. Before it sends a first step call at an m at most memoCheckMaxEntries, it prints
    /// that the first step call is paid nothing when the memo has a record of the key at the time that the call runs.
    /// Before it sends a first step call, it prints that if a step call or a settling call runs before the call and
    /// ends the run, the call reverts and is paid nothing, and that otherwise, if another step call runs begin before
    /// the call, the call runs as a later step call, does not do the work of the first step call, and is paid no
    /// Begin, AnswerWords or MemoCheck. When m is at most memoCheckMaxEntries, that line also states that if the step
    /// call that ran begin found a record of the key, the call is paid nothing for the run, and if that earlier call
    /// did not find a record, the call is paid EvalSteps for the steps it runs, and StepCall when it ends the run or
    /// runs at least 1 step and at least stepCallMinSteps steps; when m is above memoCheckMaxEntries, it states
    /// instead that the call is paid EvalSteps for the steps it runs, and StepCall when it ends the run or runs at
    /// least 1 step and at least stepCallMinSteps steps. Before it sends a step call after the first, it prints that
    /// if a step call or a settling call runs before the call and ends the run, the call reverts and is paid nothing;
    /// that otherwise, another step call that runs before the call can leave fewer steps of the run; and that when
    /// the remaining steps are at most the size of the call, and the call does not run out of its gas limit, the call
    /// runs those steps, ends the run, and is paid EvalSteps for those steps and StepCall.
    /// Before it sends settle, whether or not begin has run, it prints that if a step call or a settling call runs
    /// before the settling call and ends the run, the settling call reverts and is paid nothing.
    /// Before it sends settle when begin has not run and the memo has no record of the key, it prints that if another
    /// call writes a record of the key before the settling call runs, and the copy is still in the phase None when the
    /// call runs, the run is paid MemoHit and MemoCheck in place of the printed units of the run when begin has still
    /// not run, or when a first step call runs begin before the settling call and finds that record with m at most
    /// memoCheckMaxEntries. Before it sends settle when begin has not run, and the memo has no record of the key or m
    /// is above memoCheckMaxEntries, it prints that a first step call that runs begin before the settling call runs
    /// makes the settling call paid nothing for the run, when the memo has no record of the key at the time that the
    /// first step call runs, or when m is above memoCheckMaxEntries, and the copy is still in the phase None at the
    /// time that the settling call runs. The settling call names, in order, the parent pools on the --pools contract
    /// whose forward window is open that fit under the gas cap, and no parent pool when the run ends Undecided; if
    /// the settling call ends the run and the copy is Final, each other parent pool can be ruled by the verdict only
    /// with a forward call (rules forward sends one), in its forward window (before its ruleBy). When, because of the
    /// gas cap, the settling call leaves out a parent pool whose forward window is open, the command prints each such
    /// pool, and after those pools it prints that if the settling call ends the run, any parent pool the settling call
    /// does not name is ruled only when a forward call on that pool is mined in that pool's forward window (before
    /// its ruleBy), and without such a forward call that pool is not ruled by the verdict.
    Step(StepArgs),
    /// Send settle(parents) on a copy of the tally judge whose tally is frozen: the run by evaluate through the memo,
    /// then a forward of each named parent pool.
    ///
    /// Without --parent, the parent pools are those of the copy on each --pools contract whose forward window is open
    /// at the latest block, and no other. With --parent, they are those pools, in that order. When the memo's record or
    /// the reference evaluator gives an Undecided end, the call names no parent pool, because the copy then skips each
    /// one and no unit pays its gas. When settle with all the parent pools does not fit under the gas cap, the call
    /// names the first parent pools that fit (STEPS.md section 13.12), and the command prints each other parent pool:
    /// if the settling call ends the run and the copy is Final, each pool it prints can be ruled by the verdict only
    /// with a forward call (rules forward sends one), in its forward window (before its ruleBy). After those pools, and
    /// with --no-parent when the run does not end Undecided, it prints that if the settling call ends the run, any
    /// parent pool the settling call does not name is ruled only when a forward call on that pool is mined in that
    /// pool's forward window (before its ruleBy), and without such a forward call that pool is not ruled by the
    /// verdict. When settle with no parent pool does not fit, the command stops with an error and
    /// sends nothing. When the node answers the estimate of settle with no parent pool with an error that is not a
    /// call failure (STEPS.md section 13.12), it is not known whether settle with no parent pool fits: the command
    /// stops with an error that gives the node's message and sends nothing. Before it reads the memo, the command
    /// checks that the evaluator's code is not an EIP-7702 delegation designator. Before it sends settle, it prints
    /// the estimate of the call's gas, the units of the call, the gas those units pay at the copy's gas table, the
    /// payment from the forward fund of each named parent pool (or that the balance of that forward fund is not read)
    /// and from the step fund at pricePerGas and the fund's balance, and each cause that applies when those units pay
    /// for less gas than the estimate (STEPS.md section 13.12); no payment line stops the send. When begin has not run
    /// and the memo has no record of the key, it also prints that if another call writes a record of the key before
    /// the settling call runs, and the copy is still in the phase None when the call runs, the run is paid MemoHit and
    /// MemoCheck in place of the printed units of the run when begin has still not run, or when a first step call runs
    /// begin before the settling call and finds that record with m at most memoCheckMaxEntries. When begin has not
    /// run, and the memo has no record of the key or m is above memoCheckMaxEntries, it also prints that a first step
    /// call that runs begin before the settling call runs makes the settling call paid nothing for the run, when the
    /// memo has no record of the key at the time that the first step call runs, or when m is above
    /// memoCheckMaxEntries, and the copy is still in the phase None at the time that the settling call runs. Whether
    /// or not begin has run, it prints, as the first line after the payment lines, that if a step call or a settling
    /// call runs before the settling call and ends the run, the settling call reverts and is paid nothing. The command
    /// simulates the call first, and sends it only with --send and --key-file.
    Settle(SettleArgs),
    /// Send forward for one parent pool of a Final instance.
    Forward(ForwardArgs),
    /// Send claim on a pool for a staker.
    Claim(ClaimArgs),
    /// Add to the step fund, or with --pools and --pool to the forward fund of one pool.
    ///
    /// A deposit gets shares of the active epoch of the fund. The deposit opens a new epoch, and closes the active
    /// epoch, when the balance of the active epoch is 0 and the active epoch has shares, or when the share total of the
    /// active epoch is not equal to its balance and the share arithmetic of the deposit would pass 2^256 - 1. The share
    /// total and the balance of an epoch stay equal until a payment to a sender comes out of that epoch. A closed epoch
    /// takes no more deposits, but the instance still pays senders from its balance.
    ///
    /// A payment to a sender draws from the oldest balance first: it draws from the balance of the closed epoch
    /// first, and then from the balance of the active epoch. In each epoch it comes out of the funders' shares in
    /// proportion.
    ///
    /// When the funder's earlier share is in a closed epoch, or in the epoch that the deposit closes, the deposit moves
    /// that share into the epoch of the deposit, at one share per unit. The instance transfers no tokens to the
    /// funder's wallet and emits no Withdrawn event. The balance of the fund increases by exactly the amount. Payments
    /// to senders then draw from the moved share as part of the epoch of the new deposit, after the other funders of
    /// the closed epoch. To withdraw the earlier share to the funder's wallet, run withdraw before the deposit.
    ///
    /// Before a deposit into the step fund of a copy of the tally judge in the phase None before begin has run, the
    /// command states w_max and F_1 of the first step call as rules status does (STEPS.md section 13.11). It refuses
    /// nothing because of F_1.
    Fund(FundArgs),
    /// Return the sender's unspent share of the step fund, or with --pools and --pool of a forward fund.
    ///
    /// The share is the funder's part of the balance of the epoch that holds the funder's deposit, active or closed.
    /// Payments to senders draw from the oldest balance first, so the share can decrease while the funder sends no
    /// transaction.
    Withdraw(WithdrawArgs),
    /// Compute the address of the instance of a configuration.
    Address(AddressArgs),
}

/// A form: BendTT files with an entry, or one form file.
#[derive(Args)]
struct FormArgs {
    /// BendTT files (read as one book, in this order), or one form file.
    files: Vec<PathBuf>,
    /// The name of the entry definition, for BendTT files.
    #[arg(long)]
    entry: Option<String>,
}

/// A form read from a form store in place of files.
#[derive(Args)]
struct StoredArgs {
    /// The node's URL. There is no default.
    #[arg(long)]
    rpc: Option<String>,
    /// The address of the form store.
    #[arg(long)]
    store: Option<String>,
    /// The key of the entry in the form store.
    #[arg(long)]
    key: Option<String>,
}

#[derive(Args)]
struct SendArgs {
    /// Send the transaction after the simulation.
    #[arg(long)]
    send: bool,
    /// The file that holds the private key of the sender.
    #[arg(long)]
    key_file: Option<PathBuf>,
    /// The sender's address for a simulation without a key file.
    #[arg(long)]
    from: Option<String>,
    /// The gas limit, in place of the node's estimate. rules step then sizes its transaction to an estimate of at most
    /// this limit, or of at most the most gas of one transaction at the latest block when that is less. The wallet's
    /// balance must cover this limit times the maximum fee per gas.
    #[arg(long, conflicts_with = "gas_headroom")]
    gas_limit: Option<u64>,
    /// Gas added to the node's estimate to make the gas limit. rules step then sizes its transaction to an estimate of
    /// at most the most gas of one transaction at the latest block less this gas. The wallet's balance must cover the
    /// estimate plus this gas, times the maximum fee per gas. There is no default: without this flag and --gas-limit,
    /// the gas limit is the estimate, and the balance must cover the estimate times the maximum fee per gas.
    #[arg(long)]
    gas_headroom: Option<u64>,
    /// The maximum fee per gas in wei, in place of the node's gas price.
    #[arg(long)]
    max_fee_per_gas: Option<u128>,
}

/// What an instance must be, besides the checks that every read of an instance makes: code at its address, a
/// config() whose hash is its configHash(), and, on the Stepped route, code at its form evaluator whose keccak256 is
/// its formEvaluatorCodeHash.
#[derive(Args)]
struct PinArgs {
    /// The form evaluator that a Stepped instance must name. An instance that names another one is refused: nothing
    /// is run or sent for it.
    #[arg(long)]
    form_evaluator: Option<String>,
    /// A BundleJudgeV3Factory: the instance must be the address that its addressOf(config()) gives. Another instance
    /// is refused: nothing is run or sent for it. There is no default: without this flag, the instance is not checked
    /// against a factory.
    #[arg(long)]
    factory: Option<String>,
}

impl PinArgs {
    fn pins(&self) -> Result<Pins> {
        Ok(Pins {
            form_evaluator: self.form_evaluator.as_deref().map(|e| address_flag(e, "--form-evaluator")).transpose()?,
            factory: self.factory.as_deref().map(|f| address_flag(f, "--factory")).transpose()?,
        })
    }

    fn given(&self) -> bool {
        self.form_evaluator.is_some() || self.factory.is_some()
    }
}

/// The tally factory, for the commands that read a copy of the tally judge or send to it.
#[derive(Args)]
struct TallyArgs {
    /// A tally factory (STEPS.md, section 13.2). When the address of --instance is a copy of this factory (the
    /// CREATE2 address of the argument bytes at that address, or a Created event of the factory in the block range),
    /// the command reads it as a copy of the tally judge, with the checks of STEPS.md section 13.11 (rules withdraw
    /// makes checks 1 to 4 only). Without this flag, or when the address is not a copy of this factory, the command
    /// reads the address as a BundleJudgeV3. There is no default.
    #[arg(long)]
    tally_factory: Option<String>,
    /// A cap on the size of contract code, in bytes, that the caller gives. When the command reads a copy of the
    /// tally judge, it computes the address of the copy's rule set from the rule set's code (STEPS.md section 13.12)
    /// and states the number of bytes of that code against this cap (STEPS.md section 13.3), or only the number of
    /// bytes when the flag is not given. The command does not read a cap from the chain, and the statement is not a
    /// refusal. rules parts states it on the standard error, so that its standard output holds only the parts file.
    /// rules withdraw reads no rule set, and it states nothing with this flag.
    #[arg(long)]
    code_cap: Option<u64>,
}

#[derive(Args)]
struct RangeArgs {
    /// The first block of the logs to read (0 when not given).
    #[arg(long)]
    from_block: Option<u64>,
    /// The last block of the logs to read (the latest block when not given).
    #[arg(long)]
    to_block: Option<u64>,
    /// The number of blocks of the first request for logs (the whole range when not given).
    #[arg(long)]
    window: Option<u64>,
}

#[derive(Args)]
struct EncodeArgs {
    /// BendTT files, read as one book, in this order.
    files: Vec<PathBuf>,
    /// The name of the entry definition.
    #[arg(long)]
    entry: Option<String>,
    /// Write the form file here in place of the standard output.
    #[arg(long)]
    out: Option<PathBuf>,
}

#[derive(Args)]
struct KeyArgs {
    /// BendTT files (read as one book), or one form file.
    files: Vec<PathBuf>,
    /// An entry name, for BendTT files. Give it more than one time for more than one entry.
    #[arg(long)]
    entry: Vec<String>,
    /// The address of a form store: show the address of each group's code there.
    #[arg(long)]
    store: Option<String>,
    /// Write JSON.
    #[arg(long)]
    json: bool,
}

#[derive(Args)]
struct CheckArgs {
    #[command(flatten)]
    form: FormArgs,
    /// Warn about a group whose code is larger than this number of bytes.
    #[arg(long)]
    code_cap: Option<u64>,
    /// The node's URL, to take the keys that a form store holds as stored.
    #[arg(long)]
    rpc: Option<String>,
    /// The address of the form store, with --rpc.
    #[arg(long)]
    store: Option<String>,
}

#[derive(Args)]
struct ReadArgs {
    #[command(flatten)]
    form: FormArgs,
    #[command(flatten)]
    stored: StoredArgs,
}

#[derive(Args)]
struct StoreArgs {
    #[command(flatten)]
    form: FormArgs,
    /// The node's URL. There is no default.
    #[arg(long)]
    rpc: String,
    /// The address of the form store.
    #[arg(long)]
    store: String,
    /// Warn about a group whose code is larger than this number of bytes. When the simulation of a store gives no
    /// revert data, the error also compares the group's stored code with this number. There is no default.
    #[arg(long)]
    code_cap: Option<u64>,
    #[command(flatten)]
    sending: SendArgs,
}

#[derive(Args)]
struct EvalArgs {
    #[command(flatten)]
    form: FormArgs,
    #[command(flatten)]
    stored: StoredArgs,
    /// Run on the inputs of this instance (with --rpc).
    #[arg(long)]
    instance: Option<String>,
    /// The argument: decimal digits, or 0x and hex digits.
    #[arg(long)]
    argument: Option<String>,
    /// The label of a list cell (a label, or 0x and 64 hex digits for a label hash).
    #[arg(long)]
    cell: Option<String>,
    /// The label of the end of a list.
    #[arg(long)]
    end: Option<String>,
    /// The label of a part's record.
    #[arg(long)]
    record: Option<String>,
    /// The label of zero.
    #[arg(long)]
    zero: Option<String>,
    /// The label of the successor.
    #[arg(long)]
    succ: Option<String>,
    /// A file with one part on each line: its kind, qualifier and verdict labels.
    #[arg(long)]
    parts: Option<PathBuf>,
    /// The number of steps to run: past the instance's step count with --instance, else from the start; or all, to run to the end. Required with --instance.
    #[arg(long)]
    steps: Option<String>,
    #[command(flatten)]
    pins: PinArgs,
    #[command(flatten)]
    tally: TallyArgs,
    #[command(flatten)]
    range: RangeArgs,
}

#[derive(Args)]
struct PartsArgs {
    /// The node's URL. There is no default.
    #[arg(long)]
    rpc: String,
    /// The address of the instance.
    #[arg(long)]
    instance: String,
    #[command(flatten)]
    pins: PinArgs,
    #[command(flatten)]
    tally: TallyArgs,
    #[command(flatten)]
    range: RangeArgs,
    /// Write the parts file here in place of the standard output.
    #[arg(long)]
    out: Option<PathBuf>,
    /// Do not read the pools of the parts. Without this flag, the command reads the pool that each published part
    /// names, at the block that it reads, and shows on the standard error whether the pool is opened, its judge, and
    /// whether its content equals the part's claim.
    #[arg(long)]
    no_pools: bool,
}

#[derive(Args)]
struct StatusArgs {
    /// The node's URL. There is no default.
    #[arg(long)]
    rpc: String,
    /// The address of the instance.
    #[arg(long)]
    instance: String,
    /// Show the amount that withdraw returns to this funder now, from the step fund and from each --forward fund.
    /// Payments to senders draw from the oldest balance first, so this amount can decrease while the funder sends no
    /// transaction.
    #[arg(long)]
    funder: Option<String>,
    /// Show the forward fund of a pool, given as <pools address>:<pool id>. Give it more than one time for more pools.
    #[arg(long)]
    forward: Vec<String>,
    /// A parts file with the whole parts list: show the pool of each part of it. Without it, the command shows the
    /// pools of the published parts, from the PartPublished logs in the block range.
    #[arg(long, conflicts_with = "no_pools")]
    parts: Option<PathBuf>,
    /// Do not read the parts and their pools. Without this flag, the command reads the pool that each known part
    /// names, at the block that it reads, and shows whether the pool is opened, its judge, and whether its content
    /// equals the part's claim.
    #[arg(long)]
    no_pools: bool,
    /// A Pools contract: for a copy of the tally judge, show its parent pools on this contract, from the PoolOpened
    /// events in the block range, with the forward window and the forward fund of each. Give it more than one time for
    /// more contracts.
    #[arg(long)]
    pools: Vec<String>,
    #[command(flatten)]
    tally: TallyArgs,
    #[command(flatten)]
    pins: PinArgs,
    #[command(flatten)]
    range: RangeArgs,
}

#[derive(Args)]
struct StepArgs {
    /// The node's URL. There is no default.
    #[arg(long)]
    rpc: String,
    /// The address of the instance.
    #[arg(long)]
    instance: String,
    /// A parts file with the whole parts list. With it, the command can publish.
    #[arg(long)]
    parts: Option<PathBuf>,
    /// A Pools contract: show the parent pools of a Final instance on it. For a copy of the tally judge, the
    /// settling call also names, in order, the parent pools on it whose forward window is open that fit under the gas
    /// cap; if the settling call ends the run and the copy is Final, each other one can be ruled by the verdict only
    /// with a forward call (rules forward sends one), in its forward window (before its ruleBy).
    #[arg(long)]
    pools: Option<String>,
    #[command(flatten)]
    tally: TallyArgs,
    #[command(flatten)]
    pins: PinArgs,
    #[command(flatten)]
    range: RangeArgs,
    #[command(flatten)]
    sending: SendArgs,
}

#[derive(Args)]
struct SettleArgs {
    /// The node's URL. There is no default.
    #[arg(long)]
    rpc: String,
    /// The address of the copy.
    #[arg(long)]
    instance: String,
    /// The tally factory of the copy (STEPS.md, section 13.2). There is no default.
    #[arg(long)]
    tally_factory: String,
    /// A cap on the size of contract code, in bytes, that the caller gives. When the command reads a copy of the
    /// tally judge, it computes the address of the copy's rule set from the rule set's code (STEPS.md section 13.12)
    /// and states the number of bytes of that code against this cap (STEPS.md section 13.3), or only the number of
    /// bytes when the flag is not given. The command does not read a cap from the chain, and the statement is not a
    /// refusal.
    #[arg(long)]
    code_cap: Option<u64>,
    /// A parent pool to name in the settling call, as <pools address>:<pool id>. Give it more than one time for more
    /// pools. The call names these pools in this order, each one time, or the first of them that fit under the gas
    /// cap.
    #[arg(long, conflicts_with = "no_parent")]
    parent: Vec<String>,
    /// A Pools contract: without --parent, the call names the parent pools of the copy on this contract whose forward
    /// window is open, from the PoolOpened events in the block range, or the first of them that fit under the gas
    /// cap. Give it more than one time for more contracts.
    #[arg(long)]
    pools: Vec<String>,
    /// Name no parent pool. If the settling call ends the run and the copy is Final, each parent pool can be ruled by
    /// the verdict only with a forward call (rules forward sends one), in its forward window (before its ruleBy).
    #[arg(long)]
    no_parent: bool,
    #[command(flatten)]
    range: RangeArgs,
    #[command(flatten)]
    sending: SendArgs,
}

#[derive(Args)]
struct ForwardArgs {
    /// The node's URL. There is no default.
    #[arg(long)]
    rpc: String,
    /// The address of the instance.
    #[arg(long)]
    instance: String,
    /// The Pools contract of the parent pool.
    #[arg(long)]
    pools: String,
    /// The id of the parent pool.
    #[arg(long)]
    pool: String,
    #[command(flatten)]
    tally: TallyArgs,
    #[command(flatten)]
    pins: PinArgs,
    #[command(flatten)]
    range: RangeArgs,
    #[command(flatten)]
    sending: SendArgs,
}

#[derive(Args)]
struct ClaimArgs {
    /// The node's URL. There is no default.
    #[arg(long)]
    rpc: String,
    /// The Pools contract.
    #[arg(long)]
    pools: String,
    /// The pool id.
    #[arg(long)]
    pool: String,
    /// The staker that the pool pays.
    #[arg(long)]
    staker: String,
    #[command(flatten)]
    sending: SendArgs,
}

#[derive(Args)]
struct FundArgs {
    /// The node's URL. There is no default.
    #[arg(long)]
    rpc: String,
    /// The address of the instance.
    #[arg(long)]
    instance: String,
    /// The amount, in the token's smallest unit.
    #[arg(long)]
    amount: String,
    /// The Pools contract of the pool, for a forward fund.
    #[arg(long)]
    pools: Option<String>,
    /// The pool id, for a forward fund.
    #[arg(long)]
    pool: Option<String>,
    #[command(flatten)]
    pins: PinArgs,
    #[command(flatten)]
    tally: TallyArgs,
    #[command(flatten)]
    range: RangeArgs,
    #[command(flatten)]
    sending: SendArgs,
}

#[derive(Args)]
struct WithdrawArgs {
    /// The node's URL. There is no default.
    #[arg(long)]
    rpc: String,
    /// The address of the instance.
    #[arg(long)]
    instance: String,
    /// The Pools contract of the pool, for a forward fund.
    #[arg(long)]
    pools: Option<String>,
    /// The pool id, for a forward fund.
    #[arg(long)]
    pool: Option<String>,
    #[command(flatten)]
    tally: TallyArgs,
    #[command(flatten)]
    range: RangeArgs,
    #[command(flatten)]
    sending: SendArgs,
}

#[derive(Args)]
struct AddressArgs {
    /// The configuration file (STEPS.md, section 3.2).
    config: PathBuf,
    /// The address of the factory.
    #[arg(long)]
    factory: String,
    /// A file with the creation code of BundleJudgeV3, in hex.
    #[arg(long)]
    creation_code: Option<PathBuf>,
    /// The factory's token, with --creation-code.
    #[arg(long)]
    token: Option<String>,
    /// The factory's fee in parts per million, with --creation-code.
    #[arg(long)]
    fee_ppm: Option<u32>,
    /// The factory's fee recipient, with --creation-code.
    #[arg(long)]
    fee_recipient: Option<String>,
    /// The node's URL: ask the factory's addressOf and show whether code is at that address. With
    /// --creation-code, the command stops with an error when the two addresses are not equal.
    #[arg(long)]
    rpc: Option<String>,
}

fn main() -> ExitCode {
    let cli = Cli::parse();
    match run(cli.command) {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("error: {e:#}");
            ExitCode::FAILURE
        }
    }
}

fn run(command: Command) -> Result<()> {
    match command {
        Command::Encode(a) => encode(a),
        Command::Key(a) => key(a),
        Command::Check(a) => check(a),
        Command::Typecheck(a) => typecheck(a),
        Command::Show(a) => show(a),
        Command::Store(a) => chain::block_on(store(a)),
        Command::Eval(a) => eval_command(a),
        Command::Parts(a) => chain::block_on(parts_command(a)),
        Command::Status(a) => chain::block_on(status(a)),
        Command::Step(a) => chain::block_on(step(a)),
        Command::Settle(a) => chain::block_on(settle(a)),
        Command::Forward(a) => chain::block_on(forward(a)),
        Command::Claim(a) => chain::block_on(claim(a)),
        Command::Fund(a) => chain::block_on(fund(a)),
        Command::Withdraw(a) => chain::block_on(withdraw(a)),
        Command::Address(a) => chain::block_on(address(a)),
    }
}

// ------------------------------------------------------------------ helpers

fn hex32(k: &Key) -> String {
    format!("0x{}", form::hex(k))
}

fn address_flag(s: &str, flag: &str) -> Result<Address> {
    parse_address(s).with_context(|| format!("reading {flag}"))
}

fn u256_flag(s: &str, flag: &str) -> Result<U256> {
    parse_u256(s).with_context(|| format!("reading {flag}"))
}

/// The sending flags, with the key read one time.
fn sending(a: &SendArgs) -> Result<Sending> {
    let key = match &a.key_file {
        Some(p) => Some(sender::key::read_key(p)?),
        None => None,
    };
    let from = a.from.as_deref().map(|s| address_flag(s, "--from")).transpose()?;
    let s = Sending {
        send: a.send,
        key,
        from,
        gas_limit: a.gas_limit,
        gas_headroom: a.gas_headroom,
        max_fee: a.max_fee_per_gas,
    };
    s.check()?;
    Ok(s)
}

/// The block range of logs: from `--from-block` (0) to `--to-block` (the
/// block `head`, at which the instance's state is read, so that the logs
/// and the state agree).
fn range(a: &RangeArgs, head: u64) -> Range {
    Range { from: a.from_block.unwrap_or(0), to: a.to_block.unwrap_or(head), window: a.window }
}

/// The state of an instance, read with its checks and `pins`, and the range
/// of its logs, both at the latest block, and that block.
async fn state_and_range(
    chain: &Chain,
    instance: Address,
    pins: Pins,
    a: &RangeArgs,
) -> Result<(State, Range, chain::Head)> {
    let head = chain.head().await?;
    let state = instance::read_state_at(chain, instance, BlockId::number(head.number), pins).await?;
    Ok((state, range(a, head.number), head))
}

/// The value of `--steps`: a number, or `None` for `all`.
fn steps_flag(s: &str) -> Result<Option<u64>> {
    if s == "all" {
        return Ok(None);
    }
    s.parse::<u64>().map(Some).map_err(|_| anyhow!("--steps takes a number of steps or all"))
}

/// A label hash from a flag or a file: `0x` and 64 hex digits is a label
/// hash; any other text is a label's bytes.
fn label_hash(s: &str) -> Key {
    match parse_b256(s) {
        Ok(b) => b.0,
        Err(_) => form::keccak256(s.as_bytes()),
    }
}

/// Reads a form from files, or from a form store when `--rpc`, `--store`
/// and `--key` are given.
async fn read_any(form_args: &FormArgs, stored: &StoredArgs) -> Result<Loaded> {
    match (&stored.rpc, &stored.store, &stored.key) {
        (Some(rpc), Some(store), Some(key)) => {
            if !form_args.files.is_empty() {
                bail!("give files, or --rpc with --store and --key, not both");
            }
            let chain = chain::connect(rpc).await?;
            let entry = forms::key_of_text(key)?;
            // This form is not read with the state of an instance, so its
            // reads are at the latest block.
            let set = forms::load_stored(&chain, address_flag(store, "--store")?, entry, BlockId::latest()).await?;
            Ok(Loaded { groups: forms::in_storing_order(&set), entry, names: vec![] })
        }
        (None, None, None) => forms::read_form(&form_args.files, form_args.entry.as_deref()),
        _ => bail!("reading from a form store requires --rpc, --store and --key together"),
    }
}

/// Prints what happened to a transaction, with the payments to the sender
/// and the events of the stepped route in its receipt.
fn print_outcome(o: &Outcome, instance: Option<Address>, me: Option<Address>) {
    match o {
        Outcome::Simulated { gas, .. } => {
            println!("simulated: the call succeeds; gas limit {gas}");
            println!("not sent: add --send and --key-file to send it");
        }
        Outcome::Sent { gas, receipt } => {
            let block = receipt.block_number.map_or_else(|| "?".to_string(), |b| b.to_string());
            println!(
                "sent: transaction {:#x}, block {block}, gas used {} of the limit {gas}",
                receipt.transaction_hash, receipt.gas_used
            );
            for l in receipt.logs() {
                if Some(l.address()) != instance {
                    continue;
                }
                if let Ok(e) = IBundleJudgeV3::StepPaid::decode_log_data(l.data()) {
                    let to_me = if Some(e.to) == me { " (to the sender)" } else { "" };
                    println!(
                        "paid {} to {}{to_me} from fund {:#x}, for {} {}",
                        e.amount,
                        e.to,
                        e.fund,
                        e.units,
                        abi::name_of(&abi::PAID_FOR, e.what)
                    );
                } else if let Ok(e) = IBundleJudgeV3::Stepped::decode_log_data(l.data()) {
                    println!(
                        "stepped: {}, run status {}",
                        counted(e.steps, "evaluator step", "evaluator steps"),
                        abi::name_of(&abi::RUN_STATUSES, e.status)
                    );
                } else if let Ok(e) = IBundleJudgeV3::Ended::decode_log_data(l.data()) {
                    println!(
                        "ended: phase {}, cause {}, index {}, result {:#x}",
                        abi::name_of(&abi::PHASES, e.phase),
                        abi::name_of(&abi::END_CAUSES, e.cause),
                        e.index,
                        e.result
                    );
                } else if let Ok(e) = IBundleJudgeV3::Forwarded::decode_log_data(l.data()) {
                    println!(
                        "forwarded: pool {} on {}, outcome {}, judge's fee {}",
                        e.id,
                        e.pools,
                        abi::name_of(&abi::OUTCOMES, e.outcome),
                        e.fee
                    );
                } else if let Ok(e) = IBundleJudgeV3::Funded::decode_log_data(l.data()) {
                    println!("deposited {} by {} into fund {:#x}", e.amount, e.funder, e.fund);
                } else if let Ok(e) = IBundleJudgeV3::Withdrawn::decode_log_data(l.data()) {
                    let to_me = if Some(e.funder) == me { " (the sender)" } else { "" };
                    println!("withdrawn {} to {}{to_me} from fund {:#x}", e.amount, e.funder, e.fund);
                } else if let Ok(e) = ITallyJudge::PartsPublished::decode_log_data(l.data()) {
                    println!("published: {} bytes of packed parts from index {}", e.chunk.len(), e.start);
                } else if let Ok(e) = ITallyJudge::PartsRead::decode_log_data(l.data()) {
                    println!("read: {} from index {}", counted(e.count, "part", "parts"), e.start);
                } else if let Ok(e) = ITallyJudge::Frozen::decode_log_data(l.data()) {
                    println!(
                        "frozen: the presented list has {}, list hash {:#x}",
                        counted(e.m, "entry", "entries"),
                        e.listHash
                    );
                } else if let Ok(e) = ITallyJudge::Settled::decode_log_data(l.data()) {
                    println!(
                        "settled: route {}, {}, memo key {:#x}, {}, run status {}",
                        abi::name_of(&abi::TALLY_ROUTES, e.route),
                        counted(e.m, "entry", "entries"),
                        e.memoKey,
                        counted(e.steps, "step", "steps"),
                        abi::name_of(&abi::RUN_STATUSES, e.status)
                    );
                } else if let Ok(e) = ITallyJudge::ForwardSkipped::decode_log_data(l.data()) {
                    println!("{}", skipped_line(&e));
                } else if let Ok(e) = ITallyJudge::Paid::decode_log_data(l.data()) {
                    println!("judge's fee {} to {}", e.amount, e.to);
                }
            }
        }
    }
}

/// The receipt line of a `ForwardSkipped` log: the pool, its pools contract
/// and the reason, and nothing more.
fn skipped_line(e: &ITallyJudge::ForwardSkipped) -> String {
    format!("skipped: pool {} on {}, {}", e.id, e.pools, abi::name_of(&abi::SKIP_REASONS, e.why))
}

/// The line of `rules status` that shows the step fund's balance.
fn step_fund_line(balance: U256) -> String {
    format!(
        "step fund balance {balance} (all the tokens of the step fund; the instance pays senders from all of them, the oldest balance first)"
    )
}

/// The line of `rules status` that shows the forward fund of `(pools, id)`:
/// its balance and what one forward pays from it.
fn forward_fund_line(pools: Address, id: U256, balance: U256, pays: U256) -> String {
    format!(
        "forward fund of pool {id} on {pools}: balance {balance} (all the tokens of that forward fund; the instance pays a forward from all of them, the oldest balance first), fund id {:#x}, a forward pays {pays}",
        parts::fund_id(pools, id)
    )
}

/// The line of `rules fund` before a deposit, when the funder already has a
/// share of `share` in the fund.
fn earlier_share_line(me: Address, share: U256) -> String {
    format!(
        "the share of {me} in this fund is {share}: when that share is in a closed epoch, or in the epoch that this deposit closes, this deposit moves it into the epoch of this deposit; the instance transfers no tokens to {me}, and the fund balance increases by exactly the amount; to withdraw that share to {me}, run rules withdraw before the deposit"
    )
}

/// The lines that show, at the block `block`, the pool that each part of
/// `known` names (`pools::part_pool_lines`), under a line that names the
/// block. The reads are one for each different pool, after the parts are
/// read; the command shows them and refuses nothing because of them.
async fn pool_lines(chain: &Chain, known: &Known, instance: Address, block: u64) -> Vec<String> {
    if known.is_empty() {
        return vec!["no part is known, so no pool is read".to_string()];
    }
    let got = pools::part_pools(chain, &known.parts, BlockId::number(block)).await;
    let mut lines = vec![part_pools_head(known.len(), block)];
    lines.extend(pools::part_pool_lines(&known.parts, &got, instance));
    lines
}

/// The line above the pools of the `n` known parts, read at `block`.
fn part_pools_head(n: usize, block: u64) -> String {
    let pools = if n == 1 { "pool" } else { "pools" };
    format!("the {pools} of the {}, at block {block}:", counted_after_the(n, "known part", "known parts"))
}

// ------------------------------------------------------------------ commands on files

fn encode(a: EncodeArgs) -> Result<()> {
    let entry = a.entry.as_deref().ok_or_else(|| anyhow!("encode requires --entry"))?;
    if a.files.is_empty() {
        bail!("give one or more BendTT files");
    }
    let f = forms::encode_books(&a.files, entry)?;
    for (i, g) in f.groups.iter().enumerate() {
        if g.order != form::Order::Canonical || g.opaque {
            eprintln!(
                "warning: group {i} ({}) is {}{}; a store refuses it",
                g.names.join(", "),
                forms::order_name(g.order),
                if g.opaque { ", with an opaque member" } else { "" }
            );
        }
    }
    let text = serde_json::to_string_pretty(&forms::form_json(&f))?;
    match a.out {
        Some(p) => std::fs::write(&p, text + "\n").with_context(|| format!("writing {}", p.display()))?,
        None => println!("{text}"),
    }
    Ok(())
}

/// The JSON of one form for `rules key --json`.
fn key_json(name: &str, l: &Loaded, store: Option<Address>) -> Result<Value> {
    let mut groups = Vec::new();
    for (i, g) in l.groups.iter().enumerate() {
        let creation =
            form::key::creation_code(g.bytes()).ok_or_else(|| anyhow!("group {i} is too large for the loader"))?;
        let mut o = json!({
            "bytes": format!("0x{}", form::hex(g.bytes())),
            "hash": hex32(&g.hash()),
            "keys": g.keys().iter().map(hex32).collect::<Vec<_>>(),
            "names": l.names.get(i).cloned().unwrap_or_default(),
            "creationHash": hex32(&form::keccak256(&creation)),
        });
        if let Some(s) = store {
            let code = form::code_address(&s.0.0, g.bytes())
                .ok_or_else(|| anyhow!("group {i} is too large for the loader"))?;
            o["code"] = json!(format!("0x{}", form::hex(&code)));
        }
        groups.push(o);
    }
    Ok(json!({ "entry": name, "key": hex32(&l.entry), "groups": groups }))
}

fn key(a: KeyArgs) -> Result<()> {
    let store = a.store.as_deref().map(|s| address_flag(s, "--store")).transpose()?;
    let mut loaded: Vec<(String, Loaded)> = Vec::new();
    if a.entry.is_empty() {
        loaded.push((String::new(), forms::read_form(&a.files, None)?));
    } else {
        for e in &a.entry {
            loaded.push((e.clone(), forms::read_form(&a.files, Some(e))?));
        }
    }
    if a.json {
        let list = loaded.iter().map(|(n, l)| key_json(n, l, store)).collect::<Result<Vec<_>>>()?;
        let doc = json!({
            "store": store.map(|s| format!("{s:#x}")),
            "forms": list,
        });
        println!("{}", serde_json::to_string_pretty(&doc)?);
        return Ok(());
    }
    for (name, l) in &loaded {
        if !name.is_empty() {
            println!("entry {name}");
        }
        println!("entry key {}", hex32(&l.entry));
        for (i, g) in l.groups.iter().enumerate() {
            println!(
                "group {i}: hash {}, {} bytes, code {} bytes",
                hex32(&g.hash()),
                g.bytes().len(),
                g.bytes().len() + 1
            );
            for (p, k) in g.keys().iter().enumerate() {
                let n = l.names.get(i).and_then(|v| v.get(p)).map_or(String::new(), |s| format!(" {s}"));
                println!("  position {p}: key {}{n}", hex32(k));
            }
            if let Some(c) = form::key::creation_code(g.bytes()) {
                println!("  creation code hash {}", hex32(&form::keccak256(&c)));
            }
            if let Some(code) = store.and_then(|s| form::code_address(&s.0.0, g.bytes())) {
                println!("  code address {}", Address::from(code));
            }
        }
    }
    Ok(())
}

/// Warns about a group whose code is larger than `cap` (FORMAT.md,
/// section 12.3).
fn warn_size(i: usize, g: &Group, cap: Option<u64>) {
    if let Some(cap) = cap {
        let code = g.bytes().len() as u64 + 1;
        if code > cap {
            println!(
                "warning: the code of group {i} is {code} bytes, more than the cap of {}; a store on that chain cannot keep it",
                counted(cap, "byte", "bytes")
            );
        }
    }
}

/// The keys that a group names outside the form, and whether the form
/// store holds each.
async fn stored_on_chain(chain: &Chain, store: Address, groups: &[Group]) -> Result<BTreeSet<Key>> {
    let mut own = BTreeSet::new();
    for g in groups {
        own.extend(g.keys());
    }
    let mut out = BTreeSet::new();
    for g in groups {
        for k in g.named_keys() {
            if !own.contains(&k)
                && !out.contains(&k)
                && chain.view(store, IFormStore::storedCall { key: B256::from(k) }).await?
            {
                out.insert(k);
            }
        }
    }
    Ok(out)
}

/// Runs the store's checks on each group, in order, with the earlier groups
/// and `outside` as stored. The answer of each group.
fn check_all(groups: Vec<Group>, outside: BTreeSet<Key>) -> Result<Vec<Result<(), form::Refusal>>> {
    with_kernel_stack(move || {
        let mut have: BTreeSet<Key> = outside;
        let mut out = Vec::new();
        for g in &groups {
            let r = form::check_decoded(g, &|k: &Key| have.contains(k));
            if r.is_ok() {
                have.extend(g.keys());
            }
            out.push(r);
        }
        out
    })
}

fn check(a: CheckArgs) -> Result<()> {
    let l = forms::read_form(&a.form.files, a.form.entry.as_deref())?;
    let outside = match (&a.rpc, &a.store) {
        (Some(rpc), Some(store)) => {
            let store = address_flag(store, "--store")?;
            let groups = l.groups.clone();
            chain::block_on(async move {
                let chain = chain::connect(rpc).await?;
                stored_on_chain(&chain, store, &groups).await
            })?
        }
        (None, None) => BTreeSet::new(),
        _ => bail!("--rpc and --store go together"),
    };
    let answers = check_all(l.groups.clone(), outside)?;
    let mut refused = 0;
    for (i, (g, r)) in l.groups.iter().zip(&answers).enumerate() {
        match r {
            Ok(()) => println!("group {i} {}: accepted", hex32(&g.hash())),
            Err(e) => {
                refused += 1;
                println!(
                    "group {i} {}: refused: {} (code {}) at {}",
                    hex32(&g.hash()),
                    e.code.name(),
                    e.code.number(),
                    e.at
                );
            }
        }
        warn_size(i, g, a.code_cap);
    }
    if refused > 0 {
        let verb = if refused == 1 { "is" } else { "are" };
        bail!("{refused} of {} {verb} refused", counted(l.groups.len(), "group", "groups"));
    }
    Ok(())
}

fn typecheck(a: ReadArgs) -> Result<()> {
    let l = chain::block_on(read_any(&a.form, &a.stored))?;
    let n = l.groups.len();
    let groups = l.groups;
    match with_kernel_stack(move || form::typecheck_form(&groups))? {
        Ok(()) => {
            println!("every member of the {} passes Bend's type check", counted_after_the(n, "group", "groups"));
            Ok(())
        }
        Err((i, e)) => bail!("group {i} does not pass Bend's type check: {e}"),
    }
}

fn show(a: ReadArgs) -> Result<()> {
    let l = chain::block_on(read_any(&a.form, &a.stored))?;
    print!("{}", form::show_all(&l.groups));
    Ok(())
}

// ------------------------------------------------------------------ eval

/// The parts of a labels file: one part on each line, three labels.
fn read_part_labels(path: &Path) -> Result<Vec<eval::Part>> {
    let text = std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))?;
    let mut out = Vec::new();
    for (n, line) in text.lines().enumerate() {
        let line = line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let f: Vec<&str> = line.split_whitespace().collect();
        if f.len() != 3 {
            bail!("line {} of {} does not have three labels", n + 1, path.display());
        }
        out.push([label_hash(f[0]), label_hash(f[1]), label_hash(f[2])]);
    }
    Ok(out)
}

fn eval_command(a: EvalArgs) -> Result<()> {
    if let Some(inst) = &a.instance {
        return chain::block_on(eval_instance(&a, inst));
    }
    if a.pins.given() {
        bail!("--form-evaluator and --factory go with --instance");
    }
    if a.tally.tally_factory.is_some() {
        bail!("--tally-factory goes with --instance");
    }
    let l = chain::block_on(read_any(&a.form, &a.stored))?;
    let need = |v: &Option<String>, flag: &str| v.clone().ok_or_else(|| anyhow!("eval requires {flag}"));
    let argument = eval::U256::parse(&need(&a.argument, "--argument")?)
        .ok_or_else(|| anyhow!("--argument is not an unsigned 256-bit number"))?;
    let labels = eval::RunLabels {
        cell: label_hash(&need(&a.cell, "--cell")?),
        end: label_hash(&need(&a.end, "--end")?),
        record: label_hash(&need(&a.record, "--record")?),
        zero: label_hash(&need(&a.zero, "--zero")?),
        succ: label_hash(&need(&a.succ, "--succ")?),
    };
    let parts = match &a.parts {
        Some(p) => read_part_labels(p)?,
        None => Vec::new(),
    };
    let groups = l.groups;
    let stored: Stored = with_kernel_stack(move || -> Result<Stored> {
        let mut s = Stored::new();
        for (i, g) in groups.iter().enumerate() {
            s.store(g.bytes()).map_err(|e| anyhow!("a store refuses group {i}: {e}"))?;
        }
        Ok(s)
    })??;
    let bound = a.steps.as_deref().map(steps_flag).transpose()?.flatten();
    let r = instance::run_reference(&stored, l.entry, argument, labels, parts, bound)?;
    println!("status {}", r.status);
    println!("result {}", if r.status == eval::Status::Value { hex32(&r.result) } else { "none".to_string() });
    println!("steps {}", r.steps);
    if !r.finished() {
        println!("the run is not finished after {}", counted(r.steps, "step", "steps"));
    }
    Ok(())
}

async fn eval_instance(a: &EvalArgs, inst: &str) -> Result<()> {
    let rpc = a.stored.rpc.as_deref().ok_or_else(|| anyhow!("--instance requires --rpc"))?;
    let steps = a.steps.as_deref().ok_or_else(|| {
        anyhow!("eval --instance requires --steps: the number of steps to run past the instance's step count, or all")
    })?;
    let chain = chain::connect(rpc).await?;
    let inst = address_flag(inst, "--instance")?;
    if let Some((c, r, head)) =
        tally_copy(&chain, a.tally.tally_factory.as_deref(), a.tally.code_cap, inst, &a.range, &mut std::io::stdout())
            .await?
    {
        return tally_eval(&chain, &c, r, head, steps).await;
    }
    // The state, the labels of the recorded parts and the stored definitions
    // are read at the one block `head`.
    let (state, r, head) = state_and_range(&chain, inst, a.pins.pins()?, &a.range).await?;
    let block = BlockId::number(head.number);
    let done: u64 = u64::try_from(state.progress.steps).map_err(|_| anyhow!("the step count is too large"))?;
    let bound =
        steps_flag(steps)?.map(|n| done.checked_add(n).ok_or_else(|| anyhow!("--steps is too large"))).transpose()?;
    let known = match instance::published(&chain, &state, r).await {
        Ok(k) => Some(k),
        Err(e) => {
            eprintln!(
                "the PartPublished logs are not used ({e:#}): the labels of the recorded parts come from partLabels, one read for each part"
            );
            None
        }
    };
    let labels = instance::recorded_labels(&chain, &state, known.as_ref(), r, block).await?;
    let n = labels.len();
    let reference = instance::reference(&chain, &state, labels, bound, block).await?;
    println!("parts recorded {n} (run {})", abi::name_of(&abi::RUN_STATUSES, state.progress.run));
    println!("status {}", reference.status);
    if reference.status == eval::Status::Value {
        println!("result {}", hex32(&reference.result));
        match labels::verdict_of(&state.config, B256::from(reference.result)) {
            Some(j) => println!("the instance ends Final with verdict {j}"),
            None => println!("the instance ends Undecided"),
        }
    }
    println!("steps {} (the instance has run {})", reference.steps, state.progress.steps);
    if !reference.finished() {
        println!("the run is not finished after {}", counted(reference.steps, "step", "steps"));
    }
    if state.progress.run < abi::RUN_RUNNING {
        println!("the run is not sealed: these are the answers for the parts recorded so far");
    }
    Ok(())
}

// ------------------------------------------------------------------ commands on a chain

async fn store(a: StoreArgs) -> Result<()> {
    let s = sending(&a.sending)?;
    let l = forms::read_form(&a.form.files, a.form.entry.as_deref())?;
    let chain = chain::connect(&a.rpc).await?;
    let store = address_flag(&a.store, "--store")?;
    let outside = stored_on_chain(&chain, store, &l.groups).await?;
    let answers = check_all(l.groups.clone(), outside.clone())?;
    for (i, r) in answers.iter().enumerate() {
        if let Err(e) = r {
            bail!(
                "group {i} is refused by the checks: {} (code {}) at {}; nothing is sent",
                e.code.name(),
                e.code.number(),
                e.at
            );
        }
    }
    let mut on_chain = outside;
    for (i, g) in l.groups.iter().enumerate() {
        warn_size(i, g, a.code_cap);
        let first = g.key(0);
        if chain.view(store, IFormStore::storedCall { key: B256::from(first) }).await? {
            println!("group {i} {}: stored already", hex32(&g.hash()));
            on_chain.extend(g.keys());
            continue;
        }
        if !g.named_keys().iter().all(|k| on_chain.contains(k)) {
            println!("group {i} {}: not simulated, because it names groups that are not stored yet", hex32(&g.hash()));
            continue;
        }
        println!("group {i} {}: store", hex32(&g.hash()));
        // The simulation's keys are compared with this tool's keys before
        // any send, so a store that is sent to gives exactly these keys.
        let out = forms::store_group(&chain, &s, store, i, g, a.code_cap).await?;
        print_outcome(&out, None, s.sender());
        if matches!(out, Outcome::Sent { .. }) {
            on_chain.extend(g.keys());
        }
    }
    Ok(())
}

async fn parts_command(a: PartsArgs) -> Result<()> {
    let chain = chain::connect(&a.rpc).await?;
    let inst = address_flag(&a.instance, "--instance")?;
    if copy_parts(&chain, &a, inst, &mut std::io::stdout(), &mut std::io::stderr()).await? {
        return Ok(());
    }
    let (state, r, head) = state_and_range(&chain, inst, a.pins.pins()?, &a.range).await?;
    let known = instance::published(&chain, &state, r).await?;
    let doc = if known.whole {
        parts::file_json(&known.parts)
    } else {
        eprintln!(
            "{} published; the rest of the list is not published yet, so the file has no partsHead",
            counted(known.len(), "part is", "parts are")
        );
        json!({ "parts": known.parts.iter().map(sender::config::part_to_json).collect::<Vec<_>>() })
    };
    let text = serde_json::to_string_pretty(&doc)?;
    match a.out {
        Some(p) => std::fs::write(&p, text + "\n").with_context(|| format!("writing {}", p.display()))?,
        None => println!("{text}"),
    }
    // On the standard error, so that the standard output holds only the
    // parts file.
    if !a.no_pools {
        for line in pool_lines(&chain, &known, state.address, head.number).await {
            eprintln!("{line}");
        }
    }
    Ok(())
}

/// Reads `<pools address>:<pool id>`.
fn pool_pair(s: &str) -> Result<(Address, U256)> {
    let (p, id) = s.split_once(':').ok_or_else(|| anyhow!("--forward takes <pools address>:<pool id>"))?;
    Ok((address_flag(p, "--forward")?, u256_flag(id, "--forward")?))
}

fn print_state(s: &State) {
    let p = &s.progress;
    let c = &s.config;
    println!("instance {}", s.address);
    println!("route {}", abi::name_of(&abi::ROUTES, c.route));
    println!("phase {}", abi::name_of(&abi::PHASES, s.phase));
    println!("config hash {:#x} (it matches config())", s.config_hash);
    println!("token {}", s.token);
    match s.factory {
        Some(f) => println!("factory {f} (its addressOf(config()) is this instance)"),
        None => println!("the instance was not checked against a factory (give --factory <address> to check it)"),
    }
    println!("entry key {:#x}", c.entry_key);
    if c.route == abi::ROUTE_STEPPED {
        println!(
            "form evaluator {} (the keccak256 of its code is the formEvaluatorCodeHash {:#x})",
            c.form_evaluator, c.form_evaluator_code_hash
        );
    } else {
        println!("form evaluator {}", c.form_evaluator);
    }
    println!("parts head {:#x}", c.parts_head);
    println!("published {} (publish cursor hash {:#x})", p.published, p.publishCursor);
    println!("read {} (read cursor hash {:#x})", p.read, p.readCursor);
    println!("run {}", abi::name_of(&abi::RUN_STATUSES, p.run));
    println!("evaluator steps {}", p.steps);
    println!("cause {} (index {})", abi::name_of(&abi::END_CAUSES, p.cause), p.causeIndex);
    println!("snapshot hash {:#x}", s.snapshot_hash);
    if s.phase == abi::PHASE_FINAL {
        println!("verdict {}", s.verdict);
        println!("reasons {:#x}", s.reasons);
        println!("fee to {}", s.fee_to);
    }
    println!("rate per part read {}", c.rate_per_part_read);
    println!("rate per evaluator step {}", c.rate_per_eval_step);
    println!("rate per forward {}", c.rate_per_forward);
    println!("{}", step_fund_line(s.fund_balance));
}

async fn status(a: StatusArgs) -> Result<()> {
    let chain = chain::connect(&a.rpc).await?;
    let inst = address_flag(&a.instance, "--instance")?;
    // The state, the form evaluator's step count, the fund views and the
    // pools are read at the one block `head`, so their lines agree.
    if copy_status(&chain, &a, inst, &mut std::io::stdout()).await? {
        return Ok(());
    }
    if !a.pools.is_empty() {
        println!(
            "--pools shows parent pools only for a copy of the tally judge; for a BundleJudgeV3, rules step --pools shows them once it is Final"
        );
    }
    let (s, r, head) = state_and_range(&chain, inst, a.pins.pins()?, &a.range).await?;
    let block = BlockId::number(head.number);
    print_state(&s);
    if s.config.route == abi::ROUTE_STEPPED && s.progress.run != abi::RUN_NONE {
        println!("form evaluator's step count {}", instance::evaluator_steps(&chain, &s, block).await?);
    }
    let funder = a.funder.as_deref().map(|f| address_flag(f, "--funder")).transpose()?;
    if let Some(f) = funder {
        println!(
            "step fund share of {f}: {} (the amount that withdraw returns now)",
            chain.view_at(inst, IBundleJudgeV3::fundOfCall { funder: f }, block).await?
        );
    }
    for pair in &a.forward {
        let (pools, id) = pool_pair(pair)?;
        let balance = chain.view_at(inst, IBundleJudgeV3::forwardBalanceCall { pools, id }, block).await?;
        println!(
            "{}",
            forward_fund_line(pools, id, balance, payment(s.config.rate_per_forward, U256::from(1u8), balance))
        );
        if let Some(f) = funder {
            println!(
                "  share of {f}: {} (the amount that withdraw --pools {pools} --pool {id} returns now)",
                chain.view_at(inst, IBundleJudgeV3::forwardFundOfCall { pools, id, funder: f }, block).await?
            );
        }
    }
    if a.no_pools || s.config.route != abi::ROUTE_STEPPED {
        return Ok(());
    }
    // The pools of the parts are shown only: a failure to read the parts
    // is a line, not an error.
    let known = match &a.parts {
        Some(p) => parts::read_file(p).and_then(|list| Known::whole(list, s.config.parts_head)),
        None => instance::published(&chain, &s, r).await,
    };
    match known {
        Ok(k) => {
            for line in pool_lines(&chain, &k, s.address, head.number).await {
                println!("{line}");
            }
            if !k.whole {
                println!(
                    "the rest of the parts list is not published yet, so its pools are not shown; give the parts file with --parts to show them"
                );
            }
        }
        Err(e) => println!(
            "the pools of the parts are not shown, because the parts are not read: {e:#}. Give the parts file with --parts, or a block range that holds every PartPublished log"
        ),
    }
    Ok(())
}

async fn step(a: StepArgs) -> Result<()> {
    let s = sending(&a.sending)?;
    let chain = chain::connect(&a.rpc).await?;
    let inst = address_flag(&a.instance, "--instance")?;
    if let Some((c, r, head)) =
        tally_copy(&chain, a.tally.tally_factory.as_deref(), a.tally.code_cap, inst, &a.range, &mut std::io::stdout())
            .await?
    {
        return tally_step(&chain, &s, &a, c, r, head).await;
    }
    let pins = a.pins.pins()?;
    // Every read and estimate of this command is at the block `head`, and
    // each transaction is sized under the gas cap from the most gas of one
    // transaction at that block. The second read before a send of step
    // reads a new block, and the simulation before a send is at the latest
    // block, the state that the transaction goes onto.
    let (state, r, head) = state_and_range(&chain, inst, pins, &a.range).await?;
    let cap = s.sizing_cap(chain.transaction_gas(&head).await?)?;
    let block = BlockId::number(head.number);
    let file = a.parts.is_some();
    let known = match &a.parts {
        Some(p) => Known::whole(parts::read_file(p)?, state.config.parts_head)?,
        None => instance::published(&chain, &state, r).await?,
    };
    let due = instance::plan(&state, &known, file)?;
    match due {
        Due::NotStepped => println!(
            "the instance is on the route {}, not Stepped: nothing is due",
            abi::name_of(&abi::ROUTES, state.config.route)
        ),
        Due::Undecided { cause, index } => {
            println!(
                "the instance ended Undecided, cause {} (index {index}): nothing is due",
                abi::name_of(&abi::END_CAUSES, cause)
            );
        }
        Due::Final => final_pools(&chain, &state, a.pools.as_deref(), r, head).await?,
        Due::Waiting { published } => println!(
            "waiting to be published: {} published and read, and the rest of the list is not published; give --parts with the whole list to publish it",
            counted(published, "part is", "parts are")
        ),
        Due::Publish { from, chunk, .. } => {
            send_chunk(&chain, &s, &state, &known, true, from, chunk.len(), cap, block).await?
        }
        Due::Read { from, chunk, .. } => {
            send_chunk(&chain, &s, &state, &known, false, from, chunk.len(), cap, block).await?
        }
        Due::Run => send_run(&chain, &s, &state, Some(&known), r, head, cap, pins).await?,
    }
    Ok(())
}

/// The lines of a Final instance, and, with `pools`, its parent pools on
/// that Pools contract, each read at the block `head`, the block of `state`.
async fn final_pools(chain: &Chain, state: &State, pools: Option<&str>, r: Range, head: chain::Head) -> Result<()> {
    let c = &state.config;
    let outcome = usize::try_from(state.verdict).ok().and_then(|j| c.outcome_of.get(j).copied());
    println!(
        "the instance is Final: verdict {}, outcome {}, fee to {}",
        state.verdict,
        outcome.map_or_else(|| "none".to_string(), |o| abi::name_of(&abi::OUTCOMES, o)),
        state.fee_to
    );
    let Some(p) = pools else {
        println!("forward is due on each parent pool; give --pools to find them, and send it with rules forward");
        return Ok(());
    };
    let pools = address_flag(p, "--pools")?;
    let found = pools::parent_pools(chain, pools, state.address, c.content, r, head).await?;
    if found.is_empty() {
        println!("no parent pool on {pools} in the block range");
    }
    for pp in found {
        println!(
            "parent pool {}: outcome {}, lock {}, rule by {}, forward window {}, a forward pays {}",
            pp.id,
            abi::name_of(&abi::OUTCOMES, pp.pool.outcome),
            pp.pool.lock,
            pp.pool.ruleBy,
            if pp.open { "open" } else { "closed" },
            payment(c.rate_per_forward, U256::from(1u8), pp.balance)
        );
    }
    Ok(())
}

/// The name of a `publishParts` or `readParts` transaction (`name`) of
/// `size` parts from the part index `from`, as the size search prints it.
fn chunk_text(name: &str, size: u64, from: usize) -> String {
    format!("{name} of {} from index {from}", counted(size, "part", "parts"))
}

/// The name of a `step` transaction with `maxSteps` equal to `size`, as the
/// size search prints it.
fn step_text(size: u64) -> String {
    format!("step({size})")
}

/// The name of a `settle` transaction that names `k` parent pools, as the
/// search of the settling call and the line of the due call print it.
fn settle_text(k: usize) -> String {
    format!("settle with {}", counted(k, "parent pool", "parent pools"))
}

/// The line for a size whose estimate the node refused with an error
/// answer: `what` names the transaction of that size, and `message` is the
/// node's message with no full URL of the node.
fn refused_text(what: &str, message: &str) -> String {
    format!("{what} does not pass: the node refused its estimate: {message}")
}

/// Why the smallest size does not fit: the failure of the call, its estimate
/// above `gas_cap`, or the message of the node's error answer.
fn fails_why(failed: Option<chain::CallFailure>, gas: Option<u64>, refused: Option<String>, gas_cap: u64) -> String {
    match (failed, gas, refused) {
        (Some(f), _, _) => tx::describe_failure(&f),
        (None, Some(g), _) => format!("its estimate {g} is more than the gas cap {gas_cap}"),
        (None, None, Some(m)) => format!("the node refused the estimate of the smallest transaction: {m}"),
        (None, None, None) => "no answer".to_string(),
    }
}

/// The error when no size fits: `what` names the smallest transaction and
/// `why` is why it does not fit. When the node refused the estimate of a
/// larger size, `refused` is the line of [`refused_text`] for that size,
/// and the error gives it after `why`.
fn fails_text(what: &str, why: &str, refused: Option<&str>) -> String {
    match refused {
        Some(line) => format!("{what} does not pass: {why}; {line}"),
        None => format!("{what} does not pass: {why}"),
    }
}

/// Sends the next `publishParts` or `readParts`, sized with the node's
/// estimates on the state of the block `block`, the block of `state`.
#[allow(clippy::too_many_arguments)]
async fn send_chunk(
    chain: &Chain,
    s: &Sending,
    state: &State,
    known: &Known,
    publish: bool,
    from: usize,
    n: usize,
    gas_cap: u64,
    block: BlockId,
) -> Result<()> {
    let name = if publish { "publishParts" } else { "readParts" };
    let data_for = |size: u64| {
        let to = from + size as usize;
        let (chunk, tail) = known.chunk(from, to);
        instance::chunk_call(publish, chunk, tail)
    };
    let (fit, refusal) =
        instance::fit_with_refusal(chain, s.sender(), state.address, n as u64, gas_cap, block, &data_for).await?;
    match fit {
        Fit::Fails { size, failed, gas, refused } => {
            let why = fails_why(failed, gas, refused, gas_cap);
            let also = refusal.filter(|(r, _)| *r != size).map(|(r, m)| refused_text(&chunk_text(name, r, from), &m));
            bail!("{}", fails_text(&chunk_text(name, size, from), &why, also.as_deref()));
        }
        Fit::Fits { size, gas, data } => {
            if let Some((refused, m)) = refusal {
                eprintln!("{}", refused_text(&chunk_text(name, refused, from), &m));
            }
            println!("due: {name} of parts {from} to {} ({size} of {n}), gas estimate {gas}", from + size as usize);
            if !publish {
                let pay = payment(state.config.rate_per_part_read, U256::from(size), state.fund_balance);
                println!("payment from the step fund: {pay} (less if a part in the chunk ends the run)");
            }
            let out = tx::run(chain, s, state.address, data, Some(gas)).await?;
            print_outcome(&out, Some(state.address), s.sender());
        }
    }
    Ok(())
}

/// Sends the next `step`. Its size comes from the node's estimates, with no
/// reference run (`instance::fit_steps`). The reference then runs only as far
/// as the instance's step count plus that size, to tell whether this step
/// ends the run and how. The estimates, the labels and the reference are
/// read at the block `head`, the block of `first`, under `gas_cap`, the gas
/// cap from the most gas of one transaction at that block. Immediately
/// before the simulation and the send, a new latest block and the run's
/// progress at it are read, with or without --send: when another sender's
/// step moved the run, the state and the gas cap are read again at that
/// block, and the step is sized and estimated again from there, because the
/// same `maxSteps` then does later steps, which can cost more gas than the
/// estimate.
///
/// With --send, when the transaction of `step(n)` is mined and runs out of
/// gas (it uses all of its gas limit), and `n` is more than 1, the state and
/// the gas cap are read again at a new latest block, and the step is sized
/// again from there with at most `n` halved, rounded up
/// ([`halved_after`]), and sent. This repeats down to one step. A
/// transaction that reverts with gas left, or `step(1)` that runs out of
/// gas, ends the command with its error.
#[allow(clippy::too_many_arguments)]
async fn send_run(
    chain: &Chain,
    s: &Sending,
    first: &State,
    known: Option<&Known>,
    r: Range,
    head: chain::Head,
    gas_cap: u64,
    pins: Pins,
) -> Result<()> {
    let mut state = first.clone();
    let mut head = head;
    let mut gas_cap = gas_cap;
    let mut recorded: Option<Vec<eval::Part>> = None;
    // The most steps of the next step, after a mined step ran out of gas.
    let mut bound: Option<u64> = None;
    loop {
        let (size, gas, data) = loop {
            let block = BlockId::number(head.number);
            let done: u64 = u64::try_from(state.progress.steps).map_err(|_| anyhow!("the step count is too large"))?;
            let mut stored: Option<form::Stored> = None;
            let mut search = instance::StepSearch::up_to(bound);
            let checked_ref = loop {
                instance::drive_step_search(chain, s.sender(), state.address, gas_cap, block, &mut search).await?;
                let Some(lo) = search.leveled() else {
                    break None;
                };
                if recorded.is_none() {
                    recorded = Some(instance::recorded_labels(chain, &state, known, r, block).await?);
                }
                if stored.is_none() {
                    stored = Some(instance::load_stored(chain, &state, block).await?);
                }
                let upto =
                    done.checked_add(lo).ok_or_else(|| anyhow!("the step count and the step size are too large"))?;
                let r_lo = instance::run_reference(
                    stored.as_ref().expect("stored definitions loaded"),
                    state.config.entry_key.0,
                    eval::U256(state.config.argument.to_be_bytes::<32>()),
                    instance::run_labels(&state.config),
                    recorded.clone().unwrap_or_default(),
                    Some(upto),
                )?;
                if r_lo.finished() {
                    break Some(r_lo);
                }
                search.not_finished();
            };
            let refusal = search.refusal().cloned();
            let fit = search.result();
            let (size, gas, data) = match fit {
                Fit::Fails { size, failed, gas, refused } => {
                    let why = fails_why(failed, gas, refused, gas_cap);
                    let also = refusal.filter(|(r, _)| *r != size).map(|(r, m)| refused_text(&step_text(r), &m));
                    bail!("{}", fails_text(&step_text(size), &why, also.as_deref()));
                }
                Fit::Fits { size, gas, data } => {
                    if let Some((refused, m)) = refusal {
                        eprintln!("{}", refused_text(&step_text(refused), &m));
                    }
                    (size, gas, data)
                }
            };
            let upto =
                done.checked_add(size).ok_or_else(|| anyhow!("the step count and the step size are too large"))?;
            let reference = match checked_ref {
                Some(r_lo) => r_lo,
                None => {
                    // The recorded parts do not change while the run is Running, so
                    // their labels are read one time.
                    if recorded.is_none() {
                        recorded = Some(instance::recorded_labels(chain, &state, known, r, block).await?);
                    }
                    let parts = recorded.clone().unwrap_or_default();
                    match stored {
                        Some(st) => instance::run_reference(
                            &st,
                            state.config.entry_key.0,
                            eval::U256(state.config.argument.to_be_bytes::<32>()),
                            instance::run_labels(&state.config),
                            parts,
                            Some(upto),
                        )?,
                        None => instance::reference(chain, &state, parts, Some(upto), block).await?,
                    }
                }
            };
            if reference.finished() && reference.steps <= done {
                bail!(
                    "the reference evaluator finds {} in the whole run, and the instance has run {done} and is still Running: the stored definitions or the labels differ from the reference's",
                    counted(reference.steps, "step", "steps")
                );
            }
            println!("due: step({size}), gas estimate {gas}");
            let does = if reference.finished() { reference.steps - done } else { size };
            if reference.finished() {
                let end = match reference.status {
                    eval::Status::Value => match labels::verdict_of(&state.config, B256::from(reference.result)) {
                        Some(j) => format!("Final with verdict {j}"),
                        None => format!("Undecided (value {})", hex32(&reference.result)),
                    },
                    _ => "Undecided (Stuck)".to_string(),
                };
                println!(
                    "this step does the last {} of the run, {} in all: the instance becomes {end}",
                    counted_after_the(does, "step", "steps"),
                    reference.steps
                );
            } else {
                println!(
                    "the run goes on after this step: the reference is not finished after {}",
                    counted(upto, "step", "steps")
                );
            }
            let pay = payment(state.config.rate_per_eval_step, U256::from(does), state.fund_balance);
            println!("payment from the step fund: {pay}");
            let Some(again) = instance::read_again_if_moved(chain, &state, s, pins).await? else {
                break (size, gas, data);
            };
            // `again.state` is read at the block where the run is seen to
            // move, so its progress is the progress that moved.
            println!(
                "the run moved from step {} ({}) to step {} ({}) while this command ran, because a transaction of another sender was mined first: the step is sized and estimated again",
                state.progress.steps,
                abi::name_of(&abi::RUN_STATUSES, state.progress.run),
                again.state.progress.steps,
                abi::name_of(&abi::RUN_STATUSES, again.state.progress.run)
            );
            (state, head, gas_cap) = (again.state, again.head, again.gas_cap);
            step_still_due(&state)?;
        };
        let e = match tx::run(chain, s, state.address, data, Some(gas)).await {
            Ok(out) => {
                print_outcome(&out, Some(state.address), s.sender());
                return Ok(());
            }
            Err(e) => e,
        };
        let Some(next) = halved_after(&e, size) else {
            bail!("{}", step_failed_text(&e));
        };
        eprintln!("{e:#}");
        println!("{}", halved_text(size, next));
        bound = Some(next);
        let again = instance::read_again(chain, state.address, s, pins).await?;
        (state, head, gas_cap) = (again.state, again.head, again.gas_cap);
        step_still_due(&state)?;
    }
}

/// The most steps of the next `step` after a sent `step` of `size` steps
/// failed with the error `e`: `size` halved, rounded up, when the
/// transaction was mined and ran out of gas (it used all of its gas limit)
/// and `size` is more than 1. `None` otherwise: the error then ends the
/// command.
fn halved_after(e: &anyhow::Error, size: u64) -> Option<u64> {
    e.downcast_ref::<tx::MinedRevert>().filter(|m| m.out_of_gas()).and(instance::halve(size))
}

/// The error that ends the command after a `step` failed with the error `e`.
/// When the receipt of the transaction is not known ([`chain::Unconfirmed`]),
/// the error states what to do before the next command, so no words follow it.
fn step_failed_text(e: &anyhow::Error) -> String {
    if e.is::<chain::Unconfirmed>() {
        return format!("{e:#}");
    }
    format!("{e:#}. Run rules step again: it reads where the run is and sizes the step from there")
}

/// The line after a mined `step(size)` that ran out of gas, when the next
/// step has at most `next` steps.
fn halved_text(size: u64, next: u64) -> String {
    format!(
        "step({size}) ran out of gas: the step is sized again at a new latest block with at most {}, and sent",
        counted(next, "step", "steps")
    )
}

/// An error when `state`, read again, is no longer in the phase None with
/// the run Running: step is not due, and nothing is sent.
fn step_still_due(state: &State) -> Result<()> {
    if state.phase != 0 || state.progress.run != abi::RUN_RUNNING {
        bail!(
            "the instance at {} is now in the phase {} with the run {}: step is not due, and nothing is sent; run rules step again to see what is due",
            state.address,
            abi::name_of(&abi::PHASES, state.phase),
            abi::name_of(&abi::RUN_STATUSES, state.progress.run)
        );
    }
    Ok(())
}

async fn forward(a: ForwardArgs) -> Result<()> {
    let s = sending(&a.sending)?;
    let chain = chain::connect(&a.rpc).await?;
    let inst = address_flag(&a.instance, "--instance")?;
    if let Some((c, _, head)) =
        tally_copy(&chain, a.tally.tally_factory.as_deref(), a.tally.code_cap, inst, &a.range, &mut std::io::stdout())
            .await?
    {
        return tally_forward(&chain, &s, &a, &c, head).await;
    }
    let pools = address_flag(&a.pools, "--pools")?;
    let id = u256_flag(&a.pool, "--pool")?;
    // The state, the pool and the forward fund are read at the one block
    // that is the latest when the command starts, and the window is open or
    // closed at the time of that block.
    let v = instance::forward_view(&chain, inst, pools, id, a.pins.pins()?).await?;
    if !pools::is_parent(&v.pool, inst, v.state.config.content) {
        println!("warning: pool {id} on {pools} is not a parent pool of the instance (its judge or content differs)");
    }
    println!(
        "phase {}, forward window {}",
        abi::name_of(&abi::PHASES, v.state.phase),
        if pools::window_open(&v.pool, v.head.timestamp) { "open" } else { "closed" }
    );
    println!("payment from the forward fund: {}", payment(v.state.config.rate_per_forward, U256::from(1u8), v.balance));
    let data: Bytes = IBundleJudgeV3::forwardCall { pools, id }.abi_encode().into();
    let out = tx::run(&chain, &s, inst, data, None).await?;
    print_outcome(&out, Some(inst), s.sender());
    Ok(())
}

async fn claim(a: ClaimArgs) -> Result<()> {
    let s = sending(&a.sending)?;
    let chain = chain::connect(&a.rpc).await?;
    let pools = address_flag(&a.pools, "--pools")?;
    let id = u256_flag(&a.pool, "--pool")?;
    let staker = address_flag(&a.staker, "--staker")?;
    let owed = chain.view(pools, IPools::claimableCall { id, staker }).await?;
    println!("claimable by {staker} from pool {id}: {owed}");
    let data: Bytes = IPools::claimCall { id, staker }.abi_encode().into();
    let out = tx::run(&chain, &s, pools, data, None).await?;
    if let Outcome::Simulated { returned, .. } = &out {
        let paid = IPools::claimCall::abi_decode_returns(returned)
            .map_err(|e| anyhow!("the answer of claim does not decode: {e}"))?;
        println!("the simulation pays {paid}");
    }
    print_outcome(&out, None, s.sender());
    Ok(())
}

/// The pool of `--pools` and `--pool`, which go together.
fn pool_flags(pools: &Option<String>, pool: &Option<String>) -> Result<Option<(Address, U256)>> {
    match (pools, pool) {
        (Some(p), Some(id)) => Ok(Some((address_flag(p, "--pools")?, u256_flag(id, "--pool")?))),
        (None, None) => Ok(None),
        _ => bail!("--pools and --pool go together"),
    }
}

async fn fund(a: FundArgs) -> Result<()> {
    let s = sending(&a.sending)?;
    let chain = chain::connect(&a.rpc).await?;
    let inst = address_flag(&a.instance, "--instance")?;
    let amount = u256_flag(&a.amount, "--amount")?;
    let target = pool_flags(&a.pools, &a.pool)?;
    let me = s.sender().ok_or_else(|| anyhow!("fund requires --key-file, or --from for a simulation"))?;
    if let Some((c, _, head)) =
        tally_copy(&chain, a.tally.tally_factory.as_deref(), a.tally.code_cap, inst, &a.range, &mut std::io::stdout())
            .await?
    {
        return tally_fund(&chain, &s, &c, me, amount, target, head, &mut std::io::stdout()).await;
    }
    // The instance is read with its checks before any deposit into it. The
    // state, the balance, the allowance and the share are read at the one
    // block that is the latest when the command starts. The simulations of
    // approve and of the deposit are at the latest block, so that the
    // deposit, after approve is sent, sees the new allowance.
    let v = instance::fund_view(&chain, inst, me, target, a.pins.pins()?).await?;
    let (token, have, allowed, share) = (v.state.token, v.balance, v.allowance, v.share);
    println!("token {token}: balance of {me} {have}, allowance to the instance {allowed}");
    if allowed < amount {
        println!("approve is due first: the allowance is less than the amount");
        let data: Bytes = IERC20::approveCall { spender: inst, amount }.abi_encode().into();
        let out = tx::run(&chain, &s, token, data, None).await?;
        print_outcome(&out, None, Some(me));
        if !s.send {
            println!("the deposit is simulated after approve is sent");
            return Ok(());
        }
    }
    let data: Bytes = match target {
        Some((pools, id)) => {
            println!(
                "deposit into the forward fund of pool {id} on {pools} (fund id {:#x})",
                parts::fund_id(pools, id)
            );
            IBundleJudgeV3::fundForwardCall { pools, id, amount }.abi_encode().into()
        }
        None => {
            println!("deposit into the step fund");
            IBundleJudgeV3::fundCall { amount }.abi_encode().into()
        }
    };
    // The ABI does not show in which epoch a share is, so the line states
    // what the deposit does when it is in another epoch.
    if share > U256::ZERO {
        println!("{}", earlier_share_line(me, share));
    }
    let out = tx::run(&chain, &s, inst, data, None).await?;
    print_outcome(&out, Some(inst), Some(me));
    Ok(())
}

async fn withdraw(a: WithdrawArgs) -> Result<()> {
    let s = sending(&a.sending)?;
    let chain = chain::connect(&a.rpc).await?;
    let inst = address_flag(&a.instance, "--instance")?;
    let target = pool_flags(&a.pools, &a.pool)?;
    let me = s.sender().ok_or_else(|| anyhow!("withdraw requires --key-file, or --from for a simulation"))?;
    if let Some((factory, _, _, head)) = tally_found(&chain, a.tally.tally_factory.as_deref(), inst, &a.range).await? {
        return tally_withdraw(&chain, &s, factory, inst, me, target, head).await;
    }
    let (share, data): (U256, Bytes) = match target {
        Some((pools, id)) => (
            chain.view(inst, IBundleJudgeV3::forwardFundOfCall { pools, id, funder: me }).await?,
            IBundleJudgeV3::withdrawForwardCall { pools, id }.abi_encode().into(),
        ),
        None => (
            chain.view(inst, IBundleJudgeV3::fundOfCall { funder: me }).await?,
            IBundleJudgeV3::withdrawCall {}.abi_encode().into(),
        ),
    };
    println!("unspent share of {me}: {share}");
    let out = tx::run(&chain, &s, inst, data, None).await?;
    print_outcome(&out, Some(inst), Some(me));
    Ok(())
}

async fn address(a: AddressArgs) -> Result<()> {
    let text = std::fs::read_to_string(&a.config).with_context(|| format!("reading {}", a.config.display()))?;
    let v: Value = serde_json::from_str(&text).with_context(|| format!("{} is not JSON", a.config.display()))?;
    let c = ConfigV3::from_json(&v)?;
    let factory = address_flag(&a.factory, "--factory")?;
    println!("config hash {:#x}", c.hash());
    let mut found: Option<Address> = None;
    if let Some(path) = &a.creation_code {
        let hex = std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))?;
        let code = form::unhex(hex.trim()).ok_or_else(|| anyhow!("{} does not hold hex digits", path.display()))?;
        let token =
            address_flag(a.token.as_deref().ok_or_else(|| anyhow!("--creation-code requires --token"))?, "--token")?;
        let fee_ppm = a.fee_ppm.ok_or_else(|| anyhow!("--creation-code requires --fee-ppm"))?;
        let recipient = address_flag(
            a.fee_recipient.as_deref().ok_or_else(|| anyhow!("--creation-code requires --fee-recipient"))?,
            "--fee-recipient",
        )?;
        let at = c.instance_address(factory, &code, token, fee_ppm, recipient);
        println!("address from the creation code {at}");
        found = Some(at);
    }
    match &a.rpc {
        Some(rpc) => {
            let chain = chain::connect(rpc).await?;
            let at = instance::factory_address_of(&chain, factory, &c, BlockId::latest()).await?;
            println!("address from the factory's addressOf {at}");
            if found.is_some_and(|f| f != at) {
                bail!("the two addresses differ: the creation code, token or fee is not the factory's");
            }
            let code = chain.code(at).await?;
            if code.is_empty() {
                println!("no code at {at}: the instance is not deployed");
            } else {
                println!("code at {at}: {}", counted(code.len(), "byte", "bytes"));
            }
        }
        None if found.is_none() => bail!("give --creation-code with --token, --fee-ppm and --fee-recipient, or --rpc"),
        None => {}
    }
    Ok(())
}

// ------------------------------------------------------------------ copies of the tally judge

/// The copy at `inst` of the tally factory of `--tally-factory`, read with
/// the checks of STEPS.md section 13.11 at the latest block, with the range
/// of its logs and that block. `None` when no tally factory is given, or
/// when `inst` is not a copy of it (also when no contract is at the
/// factory's address, or its `implementation()` gives no address): the
/// command then reads `inst` as a BundleJudgeV3. An error of the node or of
/// the connection stops the command. The check of the rule set's address
/// computes that address from the rule set's code, so the command states the
/// number of bytes of that code against `code_cap` (`--code-cap`), or only
/// the number of bytes ([`rule_set_size_line`]), on `size_to`: the standard
/// output, or the standard error for `rules parts`, whose standard output
/// holds only the parts file.
async fn tally_copy(
    chain: &Chain,
    factory: Option<&str>,
    code_cap: Option<u64>,
    inst: Address,
    a: &RangeArgs,
    size_to: &mut (dyn std::io::Write + Send),
) -> Result<Option<(tj::TallyCopy, Range, chain::Head)>> {
    let Some((factory, found, r, head)) = tally_found(chain, factory, inst, a).await? else {
        return Ok(None);
    };
    let c = tj::read_copy(chain, factory, inst, BlockId::number(head.number), found).await?;
    writeln!(
        size_to,
        "{}",
        rule_set_size_line(c.rule_set_address(), ::tally::rule_set_code_len(&c.rule_set), code_cap)
    )?;
    Ok(Some((c, r, head)))
}

/// The line on the size of the code of the rule set at `address`, of
/// `bytes` bytes, against the cap on contract code `cap` that the caller
/// gives with `--code-cap`, or the number of bytes only (`STEPS.md`, section
/// 13.3). The line is not a refusal.
fn rule_set_size_line(address: Address, bytes: u128, cap: Option<u64>) -> String {
    match cap {
        None => format!("the code of the rule set {address} has {bytes} bytes"),
        Some(cap) if bytes > u128::from(cap) => format!(
            "the code of the rule set {address} has {bytes} bytes, more than the cap of {} given with --code-cap: on a chain with that cap on contract code, makeRuleSet and makeListedRuleSet make no contract for this code",
            counted(cap, "byte", "bytes")
        ),
        Some(cap) => format!(
            "the code of the rule set {address} has {bytes} bytes, at most the cap of {} given with --code-cap",
            counted(cap, "byte", "bytes")
        ),
    }
}

/// Whether `inst` is a copy of the tally factory of `--tally-factory` at
/// the latest block (STEPS.md section 13.12), with the factory, how the copy
/// was found, the range of its logs and that block, without reading the
/// copy. `None` as for [`tally_copy`], with the same line.
async fn tally_found(
    chain: &Chain,
    factory: Option<&str>,
    inst: Address,
    a: &RangeArgs,
) -> Result<Option<(Address, tj::Found, Range, chain::Head)>> {
    let Some(f) = factory else {
        return Ok(None);
    };
    let factory = address_flag(f, "--tally-factory")?;
    let head = chain.head().await?;
    let block = BlockId::number(head.number);
    let r = range(a, head.number);
    match tj::find(chain, factory, inst, block, r).await? {
        Ok(found) => Ok(Some((factory, found, r, head))),
        Err(why) => {
            println!("{}", not_a_copy_text(inst, factory, why));
            Ok(None)
        }
    }
}

/// `rules fund` on a copy (STEPS.md section 13.12): the copy `c` was read
/// with its checks at the block `head`. The token, the balance, the
/// allowance and the share are read at that block. When approve is due and
/// is sent, the copy is read again with its checks at a new latest block
/// before the deposit. The lines of the command go to `out`, and the
/// outcome of each transaction to the standard output.
#[allow(clippy::too_many_arguments)]
async fn tally_fund(
    chain: &Chain,
    s: &Sending,
    c: &tj::TallyCopy,
    me: Address,
    amount: U256,
    target: Option<(Address, U256)>,
    head: chain::Head,
    out: &mut (dyn std::io::Write + Send),
) -> Result<()> {
    let block = BlockId::number(head.number);
    let token = c.token;
    let have = chain.view_at(token, IERC20::balanceOfCall { owner: me }, block).await?;
    let allowed = chain.view_at(token, IERC20::allowanceCall { owner: me, spender: c.address }, block).await?;
    let share = match target {
        Some((pools, id)) => {
            chain.view_at(c.address, IBundleJudgeV3::forwardFundOfCall { pools, id, funder: me }, block).await?
        }
        None => chain.view_at(c.address, IBundleJudgeV3::fundOfCall { funder: me }, block).await?,
    };
    writeln!(out, "token {token}: balance of {me} {have}, allowance to the copy {allowed}")?;
    if allowed < amount {
        writeln!(out, "approve is due first: the allowance is less than the amount")?;
        let data: Bytes = IERC20::approveCall { spender: c.address, amount }.abi_encode().into();
        let approved = tx::run(chain, s, token, data, None).await?;
        print_outcome(&approved, None, Some(me));
        if !s.send {
            writeln!(out, "the deposit is simulated after approve is sent")?;
            return Ok(());
        }
        // The copy is read again, with the checks of STEPS.md section 13.11,
        // before the send of the deposit.
        let latest = chain.head().await?;
        tj::read_copy(chain, c.factory, c.address, BlockId::number(latest.number), c.found).await?;
        writeln!(out, "the copy is read again at block {} with its checks, before the deposit", latest.number)?;
    }
    // The selectors of fund and fundForward of a copy are those of a
    // BundleJudgeV3.
    let data: Bytes = match target {
        Some((pools, id)) => {
            writeln!(
                out,
                "deposit into the forward fund of pool {id} on {pools} (fund id {:#x})",
                parts::fund_id(pools, id)
            )?;
            IBundleJudgeV3::fundForwardCall { pools, id, amount }.abi_encode().into()
        }
        None => {
            writeln!(out, "deposit into the step fund")?;
            // The size of the first step call that the step fund pays
            // (STEPS.md section 13.11, "Sizing or funding a copy's calls").
            if c.phase == 0 && !c.begun() {
                let frozen_words =
                    match (c.progress.frozen, c.rule_set.mode) {
                        (false, _) => None,
                        (true, ::tally::Mode::Listed) => Some(0),
                        (true, _) => {
                            let counts = chain.view_at(c.address, ITallyJudge::tallyCall {}, block).await?;
                            Some(::tally::answer_words(&c.rule_set, &c.args.argument, &counts).map_err(|e| {
                                anyhow!("the counters of the copy {} give no answer table: {e}", c.address)
                            })?)
                        }
                    };
                let cap = s.sizing_cap(chain.transaction_gas(&head).await?)?;
                for line in first_step_lines(c, frozen_words, tally_parts_count(c), cap) {
                    writeln!(out, "{line}")?;
                }
            }
            IBundleJudgeV3::fundCall { amount }.abi_encode().into()
        }
    };
    if share > U256::ZERO {
        writeln!(out, "{}", earlier_share_line(me, share))?;
    }
    let deposit = tx::run(chain, s, c.address, data, None).await?;
    print_outcome(&deposit, Some(c.address), Some(me));
    Ok(())
}

/// `rules withdraw` on a copy (STEPS.md section 13.12): checks 1 to 4 of
/// STEPS.md section 13.11 at the block `head`, and no other check of the
/// copy, because a call of withdraw or withdrawForward reads no rule set and
/// calls no evaluator and no memo. The share is read at that block.
async fn tally_withdraw(
    chain: &Chain,
    s: &Sending,
    factory: Address,
    inst: Address,
    me: Address,
    target: Option<(Address, U256)>,
    head: chain::Head,
) -> Result<()> {
    let block = BlockId::number(head.number);
    tj::check_copy(chain, factory, inst, block).await?;
    println!(
        "copy {inst} of the tally factory {factory}: checks 1 to 4 of STEPS.md section 13.11 pass at block {}",
        head.number
    );
    let (share, data): (U256, Bytes) = match target {
        Some((pools, id)) => (
            chain.view_at(inst, IBundleJudgeV3::forwardFundOfCall { pools, id, funder: me }, block).await?,
            IBundleJudgeV3::withdrawForwardCall { pools, id }.abi_encode().into(),
        ),
        None => (
            chain.view_at(inst, IBundleJudgeV3::fundOfCall { funder: me }, block).await?,
            IBundleJudgeV3::withdrawCall {}.abi_encode().into(),
        ),
    };
    println!("unspent share of {me}: {share}");
    let out = tx::run(chain, s, inst, data, None).await?;
    print_outcome(&out, Some(inst), Some(me));
    Ok(())
}

/// `rules parts` when `inst` is a copy of the tally factory of
/// `--tally-factory`: the parts file on `out` (the standard output) when no
/// `--out` is given, and every other line on `err` (the standard error),
/// also the line on the size of the rule set's code, so that `out` holds
/// only the parts file. False when `inst` is not a copy.
async fn copy_parts(
    chain: &Chain,
    a: &PartsArgs,
    inst: Address,
    out: &mut (dyn std::io::Write + Send),
    err: &mut (dyn std::io::Write + Send),
) -> Result<bool> {
    let Some((c, r, head)) =
        tally_copy(chain, a.tally.tally_factory.as_deref(), a.tally.code_cap, inst, &a.range, &mut *err).await?
    else {
        return Ok(false);
    };
    tally_parts(chain, a, &c, r, head, out, err).await?;
    Ok(true)
}

/// `rules parts` on a copy (STEPS.md section 13.12): the parts file of its
/// published parts, from its PartsPublished logs in the block range, on
/// `out` or in the file of `--out`, and the other lines on `err`.
async fn tally_parts(
    chain: &Chain,
    a: &PartsArgs,
    c: &tj::TallyCopy,
    r: Range,
    head: chain::Head,
    out: &mut (dyn std::io::Write + Send),
    err: &mut (dyn std::io::Write + Send),
) -> Result<()> {
    let packed = tj::published(chain, c, r).await?;
    let doc = tj::parts_file(c, &packed)?;
    if !packed.whole {
        writeln!(
            err,
            "{} published; the rest of the list is not published yet, so the file has no partsHead",
            counted(packed.len(), "part is", "parts are")
        )?;
    }
    let text = serde_json::to_string_pretty(&doc)?;
    match &a.out {
        Some(p) => std::fs::write(p, text + "\n").with_context(|| format!("writing {}", p.display()))?,
        None => writeln!(out, "{text}")?,
    }
    // On the standard error, so that the standard output holds only the
    // parts file.
    if !a.no_pools {
        for line in tally_pool_lines(chain, c, &packed, head.number).await? {
            writeln!(err, "{line}")?;
        }
    }
    Ok(())
}

/// [`pool_lines`] for the packed parts of a copy: the pool that each part
/// names, at the block `block`.
async fn tally_pool_lines(chain: &Chain, c: &tj::TallyCopy, packed: &tj::Packed, block: u64) -> Result<Vec<String>> {
    if packed.is_empty() {
        return Ok(vec!["no part is known, so no pool is read".to_string()]);
    }
    // Only the pools, the ids and the claims are read for these lines.
    let list: Vec<abi::Part> = tj::unpacked_pools(c, packed)?
        .into_iter()
        .map(|(pools, id, claim)| abi::Part { pools, id, claim, kind: B256::ZERO, qualifier: B256::ZERO })
        .collect();
    let got = pools::part_pools(chain, &list, BlockId::number(block)).await;
    let mut lines = vec![part_pools_head(list.len(), block)];
    lines.extend(pools::part_pool_lines(&list, &got, c.address));
    Ok(lines)
}

/// The line of `rules eval` before the freeze, with `read` parts counted.
fn list_so_far_text(read: impl std::fmt::Display) -> String {
    let parts = counted(read, "part", "parts");
    let the = if parts == "1 part" { "" } else { "the " };
    format!("the tally is not frozen: the list is that of {the}{parts} counted so far")
}

/// `rules eval --instance` on a copy (STEPS.md section 13.12): the
/// reference evaluator on the presented list once the tally is frozen, and
/// on the list of the parts counted so far before the freeze.
async fn tally_eval(chain: &Chain, c: &tj::TallyCopy, r: Range, head: chain::Head, steps: &str) -> Result<()> {
    let block = BlockId::number(head.number);
    let p = &c.progress;
    if (1..=4).contains(&p.cause) {
        println!(
            "a part ended the run: cause {} at part {}; no reference is run",
            abi::name_of(&abi::END_CAUSES, p.cause),
            p.causeIndex
        );
        return Ok(());
    }
    let list = if p.frozen {
        tj::presented(chain, c, block).await?.list
    } else {
        println!("{}", list_so_far_text(p.read));
        tj::list_so_far(chain, c, r, block).await?
    };
    let done: u64 = u64::try_from(p.steps).map_err(|_| anyhow!("the step count is too large"))?;
    let bound =
        steps_flag(steps)?.map(|n| done.checked_add(n).ok_or_else(|| anyhow!("--steps is too large"))).transpose()?;
    let run = tj::Run::load(chain, c, block).await?;
    let reference = run.reference(&list, bound)?;
    println!("list {}", counted(list.len(), "entry", "entries"));
    println!("status {}", reference.status);
    println!(
        "result {}",
        if reference.status == eval::Status::Value { hex32(&reference.result) } else { "none".to_string() }
    );
    if reference.finished() {
        println!("the run makes the copy {}", end_text(tj::end_of_reference(&c.rule_set, &reference)));
    } else {
        println!("the run is not finished after {}", counted(reference.steps, "step", "steps"));
    }
    println!("steps {} (the copy has run {})", reference.steps, p.steps);
    Ok(())
}

/// The line that states why `inst` is not a copy of the address `factory`
/// of `--tally-factory`, and that it is read as a BundleJudgeV3.
fn not_a_copy_text(inst: Address, factory: Address, why: tj::NotFound) -> String {
    let reason = match why {
        tj::NotFound::NoFactory => format!("no contract is at the address {factory} of --tally-factory"),
        tj::NotFound::NoImplementation => format!(
            "implementation() at the address {factory} of --tally-factory reverts or does not return an address"
        ),
        tj::NotFound::NotACopy => "the CREATE2 address of its argument bytes is another address, and no Created event of the factory in the block range names it".to_string(),
    };
    format!("{inst} is not a copy of the tally factory {factory}: {reason}; it is read as a BundleJudgeV3")
}

/// The Pools contracts of the flag `--pools`.
fn pools_flags(list: &[String]) -> Result<Vec<Address>> {
    list.iter().map(|p| address_flag(p, "--pools")).collect()
}

/// The parent pools of the copy on each Pools contract of `pools`, from
/// their `PoolOpened` logs in `r`, each read at the block `head`.
async fn tally_parents(
    chain: &Chain,
    copy: &tj::TallyCopy,
    pools: &[Address],
    r: Range,
    head: chain::Head,
) -> Result<Vec<pools::ParentPool>> {
    let mut out = Vec::new();
    for p in pools {
        out.extend(pools::parent_pools(chain, *p, copy.address, copy.content(), r, head).await?);
    }
    Ok(out)
}

fn print_tally(c: &tj::TallyCopy, out: &mut (dyn std::io::Write + Send)) -> Result<()> {
    let p = &c.progress;
    let rs = &c.rule_set;
    let (k, q, v) = rs.lengths();
    writeln!(out, "copy {}", c.address)?;
    let how = match c.found {
        tj::Found::Address => "the CREATE2 address of its argument bytes",
        tj::Found::Created => "a Created event of the factory",
    };
    writeln!(out, "judge: the tally judge, a copy of the factory {} (found from {how})", c.factory)?;
    writeln!(
        out,
        "the checks of STEPS.md section 13.11 pass: the proxy, argsHash(), addressOf(args), isRuleSet, the evaluator's code hash and memo()"
    )?;
    writeln!(out, "implementation {}", c.implementation)?;
    writeln!(out, "phase {}", abi::name_of(&abi::PHASES, c.phase))?;
    writeln!(out, "args hash {:#x}", c.args_hash)?;
    writeln!(out, "token {}", c.token)?;
    writeln!(out, "rule set {}", c.rule_set_address())?;
    match rs.mode {
        ::tally::Mode::Capped => writeln!(out, "mode Capped, cap {}", U256::from_be_bytes(rs.cap.0))?,
        m => writeln!(out, "mode {}", m.name())?,
    }
    if rs.declaration == [0u8; 32] {
        writeln!(out, "declaration key: none (a listed rule set)")?;
    } else {
        writeln!(out, "declaration key {}", hex32(&rs.declaration))?;
    }
    writeln!(out, "entry key {}", hex32(&rs.entry_key))?;
    if rs.mode == ::tally::Mode::BinaryCounts {
        writeln!(out, "counts key {}", hex32(&rs.counts_key))?;
    }
    writeln!(out, "keep kind {}, keep qualifier {}", rs.keep_kind, rs.keep_qualifier)?;
    writeln!(
        out,
        "lists: {}, {}, {}",
        counted(k, "kind", "kinds"),
        counted(q, "qualifier", "qualifiers"),
        counted(v, "verdict", "verdicts")
    )?;
    writeln!(
        out,
        "evaluator {} (the keccak256 of its code is the evaluatorCodeHash {})",
        c.evaluator(),
        hex32(&rs.evaluator_code_hash)
    )?;
    writeln!(out, "memo {}", c.memo)?;
    writeln!(out, "content {:#x}", c.content())?;
    writeln!(out, "parts head {}", hex32(&c.args.parts_head))?;
    writeln!(out, "argument {}", U256::from_be_bytes(c.args.argument.0))?;
    writeln!(out, "pool id width {}", counted(c.args.id_width, "byte", "bytes"))?;
    writeln!(out, "price per gas {} (the token's smallest units for one gas, times 10^18)", c.price())?;
    for (name, value) in ::tally::GasTable::NAMES.iter().zip(c.gas().fields()) {
        writeln!(out, "gas table {name} {value}")?;
    }
    writeln!(out, "published {} (publish cursor hash {:#x})", p.published, p.publishCursor)?;
    writeln!(out, "read {} (read cursor hash {:#x})", p.read, p.readCursor)?;
    writeln!(out, "frozen {}", p.frozen)?;
    writeln!(out, "presented list m {}", p.m)?;
    writeln!(out, "route {}", abi::name_of(&abi::TALLY_ROUTES, p.route))?;
    writeln!(out, "run {}", abi::name_of(&abi::RUN_STATUSES, p.run))?;
    writeln!(out, "evaluator steps {}", p.steps)?;
    writeln!(out, "cause {} (index {})", abi::name_of(&abi::END_CAUSES, p.cause), p.causeIndex)?;
    writeln!(out, "snapshot hash {:#x}", c.snapshot_hash)?;
    if c.phase == abi::PHASE_FINAL {
        writeln!(out, "verdict {}", c.verdict)?;
        writeln!(out, "reasons {:#x}", c.reasons)?;
        writeln!(out, "fee to {}", c.fee_to)?;
    }
    writeln!(out, "{}", step_fund_line(c.fund_balance))?;
    Ok(())
}

/// The lines on the size of the first step call of the copy `c`, for a
/// command that sizes or funds the calls of a copy (`STEPS.md` section
/// 13.11, "The size of the first step call", "When F_1 is a bound and when
/// it exceeds the gas cap" and "Sizing or funding a copy's calls"). None
/// once `begin` has run or outside the phase None. `frozen_words` is the
/// tally's `w` once the tally is frozen; `parts` is the number of the copy's
/// parts when the command has all of them. `F_1` comes from the copy's gas
/// table: once frozen, with that `w` and `m'` of `m` (section 13.10); before
/// the freeze, with `w_max` and `m'` equal to `memoCheckMaxEntries`. The
/// command has no figures measured on the rule set, so `F_1` is stated with
/// the line that it is not a bound. The lines refuse nothing.
fn first_step_lines(c: &tj::TallyCopy, frozen_words: Option<u128>, parts: Option<u64>, gas_cap: u64) -> Vec<String> {
    if c.phase != 0 || c.begun() {
        return vec![];
    }
    let g = c.gas();
    let rs = &c.rule_set;
    let w_max = ::tally::answer_words_max(rs, ::tally::WordsOf::Copy { argument: &c.args.argument, parts });
    let mut lines = vec![match parts {
        Some(n) => format!(
            "w_max of the copy: {} of the answer table (C_r {}, {}; STEPS.md section 13.11)",
            counted(w_max, "word", "words"),
            ::tally::reading_classes(rs),
            counted(n, "part", "parts")
        ),
        None => format!(
            "w_max of the copy: {} of the answer table (C_r {}, without the parts of the copy; STEPS.md section 13.11)",
            counted(w_max, "word", "words"),
            ::tally::reading_classes(rs)
        ),
    }];
    let (w, checked, of) = match frozen_words {
        Some(w) => {
            let m = ::tally::U256(c.progress.m.to_be_bytes::<32>());
            (w, ::tally::checked_entries(g, &m), "the first step call of the copy".to_string())
        }
        None => (
            w_max,
            g.memo_check_max_entries,
            format!("a first step call with w_max {}", counted(w_max, "word", "words")),
        ),
    };
    let f1 = U256::from_be_bytes(::tally::first_step_gas(g, w, checked).0);
    lines.push(format!(
        "F_1 = {f1} gas: begin + answerWord x {} + stepCall + memoCheckEntry x {}, from the gas table of the copy (STEPS.md section 13.10)",
        counted(w, "word", "words"),
        counted(checked, "entry", "entries")
    ));
    lines.push(
        "F_1 is not a bound on the gas of the first step call: the command does not have the figures measured on the rule set of the copy (STEPS.md section 13.11)"
            .to_string(),
    );
    if f1 > U256::from(gas_cap) {
        lines.push(format!(
            "F_1 is more than the gas cap {gas_cap}: {of} can fail to fit under this gas cap. A tally whose first step call does not fit under the transaction gas limit has no stepped route: settle can still end the phase, and when settle with no parent does not fit either, the copy stays in the phase None and the Pools contract pays back the stakes of each pool that names the copy as its judge on claim from the pool's ruleBy, or from its lock when a side of the pool is empty (STEPS.md section 13.7). F_1 above the gas cap does not show that the call fails to fit, and the command refuses nothing because of F_1"
        ));
    }
    lines
}

/// The number of the parts of the copy `c` when every part is published
/// (the publish cursor's hash is 0, `STEPS.md` section 7.5), else `None`.
fn tally_parts_count(c: &tj::TallyCopy) -> Option<u64> {
    if c.progress.publishCursor == B256::ZERO { u64::try_from(c.progress.published).ok() } else { None }
}

/// The line of a forward fund of a copy: its balance and what a
/// forward on its own and a forward in a settling call are paid from it.
fn tally_forward_fund_line(c: &tj::TallyCopy, pools: Address, id: U256, balance: U256) -> String {
    let one = U256::from(1u8);
    format!(
        "forward fund of pool {id} on {pools}: balance {balance}, fund id {:#x}; a forward on its own is paid {}, and a forward in a settling call {}",
        parts::fund_id(pools, id),
        tj::amount(c.price(), U256::from(c.gas().forward), one, balance),
        tj::amount(c.price(), U256::from(c.gas().forward_in_call), one, balance)
    )
}

/// `rules status` when `inst` is a copy of the tally factory of
/// `--tally-factory`: the line on the size of the rule set's code and the
/// lines of [`tally_status`], on `out`. False when `inst` is not a copy.
async fn copy_status(
    chain: &Chain,
    a: &StatusArgs,
    inst: Address,
    out: &mut (dyn std::io::Write + Send),
) -> Result<bool> {
    let Some((c, r, head)) =
        tally_copy(chain, a.tally.tally_factory.as_deref(), a.tally.code_cap, inst, &a.range, &mut *out).await?
    else {
        return Ok(false);
    };
    tally_status(chain, a, &c, r, head, out).await?;
    Ok(true)
}

async fn tally_status(
    chain: &Chain,
    a: &StatusArgs,
    c: &tj::TallyCopy,
    r: Range,
    head: chain::Head,
    out: &mut (dyn std::io::Write + Send),
) -> Result<()> {
    let block = BlockId::number(head.number);
    print_tally(c, &mut *out)?;
    let mut frozen_words = c.progress.frozen.then_some(0u128);
    if c.rule_set.mode == ::tally::Mode::Listed {
        writeln!(out, "tally: no counters in the mode Listed (the copy stores each part that it reads)")?;
    } else {
        let counts = chain.view_at(c.address, ITallyJudge::tallyCall {}, block).await?;
        let (_, q, v) = c.rule_set.lengths();
        let not_zero: Vec<(usize, u64)> = counts.iter().copied().enumerate().filter(|(_, n)| *n > 0).collect();
        writeln!(out, "tally: {}, {} of them not 0", counted(counts.len(), "counter", "counters"), not_zero.len())?;
        for (i, n) in not_zero {
            let (kk, qq, vv) = tj::class_places(i, q, v);
            writeln!(out, "  class {i} (kind place {kk}, qualifier place {qq}, verdict place {vv}): {n}")?;
        }
        if c.progress.frozen && c.phase == 0 && !c.begun() {
            let w = ::tally::answer_words(&c.rule_set, &c.args.argument, &counts)
                .map_err(|e| anyhow!("the counters of the copy {} give no answer table: {e}", c.address))?;
            frozen_words = Some(w);
        }
    }
    if c.phase == 0 && !c.begun() {
        let cap = chain.transaction_gas(&head).await?;
        for line in first_step_lines(c, frozen_words, tally_parts_count(c), cap) {
            writeln!(out, "{line}")?;
        }
    }
    let funder = a.funder.as_deref().map(|f| address_flag(f, "--funder")).transpose()?;
    if let Some(f) = funder {
        let share = chain.view_at(c.address, IBundleJudgeV3::fundOfCall { funder: f }, block).await?;
        writeln!(out, "step fund share of {f}: {share} (the amount that withdraw returns now)")?;
    }
    for pair in &a.forward {
        let (pools, id) = pool_pair(pair)?;
        let balance = chain.view_at(c.address, IBundleJudgeV3::forwardBalanceCall { pools, id }, block).await?;
        writeln!(out, "{}", tally_forward_fund_line(c, pools, id, balance))?;
        if let Some(f) = funder {
            let share =
                chain.view_at(c.address, IBundleJudgeV3::forwardFundOfCall { pools, id, funder: f }, block).await?;
            writeln!(
                out,
                "  share of {f}: {share} (the amount that withdraw --pools {pools} --pool {id} returns now)"
            )?;
        }
    }
    let pools = pools_flags(&a.pools)?;
    for pp in tally_parents(chain, c, &pools, r, head).await? {
        writeln!(out, "{}", parent_pool_status_line(&pp))?;
        writeln!(out, "  {}", tally_forward_fund_line(c, pp.pools, pp.id, pp.balance))?;
    }
    Ok(())
}

/// The line of `rules status` for a parent pool of a copy: its outcome,
/// `lock` and `ruleBy`, and whether its forward window (`STEPS.md`, section
/// 8) is open at the time of the block of the state.
fn parent_pool_status_line(pp: &pools::ParentPool) -> String {
    format!(
        "parent pool {} on {}: outcome {}, lock {}, rule by {}, forward window {}",
        pp.id,
        pp.pools,
        abi::name_of(&abi::OUTCOMES, pp.pool.outcome),
        pp.pool.lock,
        pp.pool.ruleBy,
        if pp.open { "open" } else { "closed" }
    )
}

/// The lines of a Final copy, and its parent pools on each Pools contract
/// of `pools`, each read at the block `head`.
async fn tally_final(chain: &Chain, c: &tj::TallyCopy, pools: &[Address], r: Range, head: chain::Head) -> Result<()> {
    let outcome = usize::try_from(c.verdict).ok().and_then(|j| c.rule_set.maps.outcome_of.get(j).copied());
    println!(
        "the copy is Final: verdict {}, outcome {}, reasons {:#x}, fee to {}",
        c.verdict,
        outcome.map_or_else(|| "none".to_string(), |o| abi::name_of(&abi::OUTCOMES, o)),
        c.reasons,
        c.fee_to
    );
    if pools.is_empty() {
        println!(
            "forward is due on each parent pool that the settling call did not rule; give --pools to find them, and send it with rules forward --tally-factory"
        );
        return Ok(());
    }
    let found = tally_parents(chain, c, pools, r, head).await?;
    if found.is_empty() {
        println!("no parent pool on the --pools contracts in the block range");
    }
    for pp in found {
        println!(
            "parent pool {} on {}: outcome {}, lock {}, rule by {}, forward window {}, a forward is paid {}",
            pp.id,
            pp.pools,
            abi::name_of(&abi::OUTCOMES, pp.pool.outcome),
            pp.pool.lock,
            pp.pool.ruleBy,
            if pp.open { "open" } else { "closed" },
            tj::amount(c.price(), U256::from(c.gas().forward), U256::from(1u8), pp.balance)
        );
    }
    Ok(())
}

/// The lines of `rules step` on the size of the first step call of the
/// copy `c` before the freeze (STEPS.md section 13.11, "Sizing or funding a
/// copy's calls"), on `out`: [`first_step_lines`] with `w_max` of the copy,
/// with the number of the parts of `known` when `known` is the whole list,
/// else with the number of the published parts when every part is
/// published, else without the parts. No line once the tally is frozen: the
/// run states the size with the tally's `w`. The lines refuse nothing.
fn step_size_before_freeze(
    c: &tj::TallyCopy,
    known: &tj::Packed,
    cap: u64,
    out: &mut (dyn std::io::Write + Send),
) -> Result<()> {
    if c.progress.frozen {
        return Ok(());
    }
    let parts = if known.whole { Some(known.len() as u64) } else { tally_parts_count(c) };
    for line in first_step_lines(c, None, parts, cap) {
        writeln!(out, "{line}")?;
    }
    Ok(())
}

/// The lines of `rules step` on the size of the first step call of the
/// copy `c` once the tally is frozen (STEPS.md section 13.11, "Sizing or
/// funding a copy's calls"), on `out`: [`first_step_lines`] with the tally's
/// `w`, the `words` of the answer table of the presented list, and with the
/// number of the published parts when every part is published, else without
/// the parts. No line when settle is asked for. The lines refuse nothing.
fn step_size_once_frozen(
    c: &tj::TallyCopy,
    words: u128,
    settle_asked: bool,
    cap: u64,
    out: &mut (dyn std::io::Write + Send),
) -> Result<()> {
    if settle_asked {
        return Ok(());
    }
    for line in first_step_lines(c, Some(words), tally_parts_count(c), cap) {
        writeln!(out, "{line}")?;
    }
    Ok(())
}

async fn tally_step(
    chain: &Chain,
    s: &Sending,
    a: &StepArgs,
    copy: tj::TallyCopy,
    r: Range,
    head: chain::Head,
) -> Result<()> {
    let cap = s.sizing_cap(chain.transaction_gas(&head).await?)?;
    let file = a.parts.is_some();
    let known = match &a.parts {
        Some(p) => {
            let (list, given) = parts::read_list(p)?;
            tj::from_file(&list, given, &copy)?
        }
        None => tj::published(chain, &copy, r).await?,
    };
    let pools: Vec<Address> = a.pools.iter().map(|p| address_flag(p, "--pools")).collect::<Result<_>>()?;
    step_size_before_freeze(&copy, &known, cap, &mut std::io::stdout())?;
    match tj::due(&copy, &known, file)? {
        tj::Due::Undecided { cause, index } => println!(
            "the copy ended Undecided, cause {} (index {index}): nothing is due",
            abi::name_of(&abi::END_CAUSES, cause)
        ),
        tj::Due::Final => tally_final(chain, &copy, &pools, r, head).await?,
        tj::Due::Waiting { published } => println!(
            "waiting to be published: {} published and read, and the rest of the list is not published; give --parts with the whole list to publish it",
            counted(published, "part is", "parts are")
        ),
        tj::Due::Publish { from } => {
            let n = (known.len() - from) as u64;
            send_tally_chunk(chain, s, &copy, &known, true, from, n, cap, head.number).await?
        }
        tj::Due::Read { from } => {
            let remaining = (known.len() - from) as u64;
            let size = match tj::class_words_of(&copy.rule_set) {
                Some(words) => match tj::read_size(remaining, words, copy.gas(), cap) {
                    Some(size) => {
                        println!(
                            "call plan: {} in this read call, from the gas table of the copy, {} to read that the tool has, and the gas cap {cap}",
                            counted(size, "part", "parts"),
                            counted(remaining, "part", "parts")
                        );
                        size
                    }
                    None => {
                        eprintln!(
                            "the gas table of the copy gives no read call under the gas cap {cap} (readCall and the gas of the class words are more than the gas cap, or no part fits with them); the size comes from the node's estimates only"
                        );
                        remaining
                    }
                },
                None => remaining,
            };
            send_tally_chunk(chain, s, &copy, &known, false, from, size, cap, head.number).await?
        }
        tj::Due::Run => tally_run(chain, s, &copy, None, &pools, r, head, cap, false, &mut std::io::stderr()).await?,
    }
    Ok(())
}

/// Sends the next `publishParts` or `readParts` of a copy: from `n` parts
/// down by halves, the largest size that the node estimates within the gas
/// cap, on the state of the block `block`.
#[allow(clippy::too_many_arguments)]
async fn send_tally_chunk(
    chain: &Chain,
    s: &Sending,
    c: &tj::TallyCopy,
    known: &tj::Packed,
    publish: bool,
    from: usize,
    n: u64,
    gas_cap: u64,
    number: u64,
) -> Result<()> {
    let block = BlockId::number(number);
    let name = if publish { "publishParts" } else { "readParts" };
    let data_for = |size: u64| {
        let (chunk, tail) = known.chunk(from, from + size as usize);
        if publish { tj::publish_call(chunk, tail) } else { tj::read_call(chunk, tail) }
    };
    // The read cursor is at the last part (or the list has no part): the
    // estimate of the read call that freezes the tally, the chunk of the
    // last part alone (or the empty chunk) with the tail 0, settle false and
    // no parent (STEPS.md section 13.11).
    let freeze = !publish && known.whole && from + n as usize == known.len() && n <= 1;
    let (fit, refusal) = if freeze {
        let data = data_for(n);
        let answer = chain.estimate_answer_at(s.sender(), c.address, &data, block).await;
        match freeze_fit(&answer, s.sender(), c.address, gas_cap, number) {
            FreezeFit::Send(gas) => (Fit::Fits { size: n, gas, data }, None),
            FreezeFit::Stop { lines, error } => {
                for line in lines {
                    println!("{line}");
                }
                bail!("{error}");
            }
        }
    } else {
        instance::fit_with_refusal(chain, s.sender(), c.address, n, gas_cap, block, &data_for).await?
    };
    match fit {
        Fit::Fails { size, failed, gas, refused } => {
            let why = fails_why(failed, gas, refused, gas_cap);
            let also = refusal.filter(|(r, _)| *r != size).map(|(r, m)| refused_text(&chunk_text(name, r, from), &m));
            bail!("{}", fails_text(&chunk_text(name, size, from), &why, also.as_deref()));
        }
        Fit::Fits { size, gas, data } => {
            if let Some((refused, m)) = refusal {
                eprintln!("{}", refused_text(&chunk_text(name, refused, from), &m));
            }
            let to = from + size as usize;
            println!("due: {name} of parts {from} to {to} ({size} of {n}), gas estimate {gas}");
            if !publish {
                let g = c.gas();
                let last = known.whole && to == known.len();
                let paid_call = tj::read_is_paid(size, last, g);
                let mut items = vec![(U256::from(g.read_part), U256::from(size))];
                if paid_call {
                    items.push((U256::from(g.read_call), U256::from(1u8)));
                }
                let pay = tj::paid_in_order(c.price(), c.fund_balance, &items);
                println!("{}", read_payment_text(c.rule_set.mode == ::tally::Mode::Listed, paid_call, pay));
                if !paid_call {
                    println!("{}", read_call_unpaid_text(g.read_call_min_parts));
                }
                if last {
                    println!("this read call reads the last part: it freezes the tally, and then the run is due");
                }
            }
            let out = tx::run(chain, s, c.address, data, Some(gas)).await?;
            print_outcome(&out, Some(c.address), s.sender());
        }
    }
    Ok(())
}

/// The line of the payment `pay` of a read call from the step fund, for
/// `PartsRead` and, when the call is paid it (`paid_call`), `ReadCall`, at
/// the size that the search gives (`STEPS.md`, section 13.12). Outside the mode
/// `Listed` (`listed` false), the call is also paid `ClassWordFirst`, and
/// `ClassWordTouched` when it is paid `ReadCall`; these depend on the
/// counters and the outcomes of the parts at the block of the call, and the
/// figure does not include them. In the mode `Listed`, a read call is paid
/// neither (section 13.10).
fn read_payment_text(listed: bool, paid_call: bool, pay: U256) -> String {
    let what = if paid_call { " and the fixed gas of a read call" } else { "" };
    let counters = match (listed, paid_call) {
        (true, _) => "; this is the whole payment of the call when no part in the chunk ends the run",
        (false, true) => {
            "; the call is also paid ClassWordTouched and ClassWordFirst for the counter words that it changes, which this figure does not include"
        }
        (false, false) => {
            "; the call is also paid ClassWordFirst for each counter word that it changes from 0, which this figure does not include"
        }
    };
    let ends = if paid_call {
        "less when a part in the chunk ends the run, because fewer parts are then paid"
    } else {
        "when a part in the chunk ends the run, fewer parts are paid and the call is paid ReadCall, so it can be paid more"
    };
    format!("payment from the step fund for this size: {pay} for the parts read{what}{counters}; {ends}")
}

/// The line printed when a read call, at the size that the search gives,
/// reads fewer than `readCallMinParts` (`min_parts`) parts and does not
/// read the last part (`STEPS.md`, section 13.12). Such a call is paid no
/// `ReadCall` and no `ClassWordTouched` unless a part ends the run
/// (section 13.10).
fn read_call_unpaid_text(min_parts: u64) -> String {
    format!(
        "this read call, at the size that the search gives, reads fewer than readCallMinParts ({min_parts}) parts and does not read the last part: such a call is paid no ReadCall and no ClassWordTouched unless a part ends the run"
    )
}

/// The text of an end of the run.
fn end_text(end: tj::End) -> String {
    match end {
        tj::End::Final { verdict, outcome } => {
            format!("Final with verdict {verdict} (outcome {})", abi::name_of(&abi::OUTCOMES, outcome))
        }
        tj::End::Undecided { cause } => format!("Undecided ({})", abi::name_of(&abi::END_CAUSES, cause)),
    }
}

/// The line that the route of the run prints before `begin` with no memo
/// record when the copy's `step` is 0 (`STEPS.md`, section 13.12, the route
/// of the run, item 4).
const STEP_0_ROUTE: &str = "the gas table of the copy pays no gas for a step, so the steps of the route step are paid nothing (STEPS.md section 13.10, the step figures): the route is settle, as when A is at most B, and step is sent only when settle with no parent pool does not fit under the gas cap";

/// The line printed before `step` is sent in the place of `settle` when the
/// copy's `step` is 0 (`STEPS.md`, section 13.12, the route of the run).
const STEPS_PAID_NOTHING: &str =
    "the copy's step is 0: the steps of the run are paid nothing (STEPS.md section 13.10, the step figures)";

/// The run of a frozen copy: the presented list, the memo's record of it,
/// the reference run, the route of the run (`STEPS.md`, section 13.12),
/// and the parent pools of a settling call. `rules step` (`settle_asked`
/// false) sends `settle` on the route Evaluate and `step` on the route
/// Steps. The settling call names the first parent pools that fit under the
/// gas cap ([`tj::settle_fit`]); if the settling call ends the run and the
/// copy is Final, each other parent pool can be ruled by the verdict only
/// with a `forward` call (`rules forward` sends one), in the forward window
/// of that pool (before its `ruleBy`). When `settle` with no parent pool
/// does not fit under the gas cap, `rules step` sends `step` when the memo
/// has no record, and stops with an error when it has one. `rules settle`
/// (`settle_asked` true) sends `settle` on either route, states what that
/// route is paid, and stops with an error when `settle` with no parent pool
/// does not fit. When the node answers the estimate of `settle` with no
/// parent pool with an error that is not a call failure, each command stops
/// with an error and sends nothing ([`settle_next`]). When the node refused
/// the estimate of `settle` with more parent pools than the settling call
/// names, the command writes the line of [`refused_text`] to `err`, the
/// standard error.
#[allow(clippy::too_many_arguments)]
async fn tally_run(
    chain: &Chain,
    s: &Sending,
    c: &tj::TallyCopy,
    given: Option<Vec<(Address, U256)>>,
    pools: &[Address],
    r: Range,
    head: chain::Head,
    cap: u64,
    settle_asked: bool,
    err: &mut (dyn std::io::Write + Send),
) -> Result<()> {
    // The delegation check of check 5 of STEPS.md section 13.11: each send
    // on this path is settle or step, so rules step makes it when the run is
    // due, before it selects the route, and rules settle once the tally is
    // frozen, before it reads the memo or runs the reference evaluator.
    tj::check_evaluator_not_delegated(c)?;
    let block = BlockId::number(head.number);
    let g = c.gas();
    let presented = tj::presented(chain, c, block).await?;
    let m = c.progress.m;
    let key = tj::memo_key_of(c, &presented.list);
    let record = tj::memo_record(chain, c, key, block).await?;
    println!(
        "presented list: {}, {} of the answer table, memo key {key:#x}",
        counted(presented.list.len(), "entry", "entries"),
        counted(presented.answer_words, "word", "words")
    );
    let run = tj::Run::load(chain, c, block).await?;
    let (end, steps) = if record.recorded {
        println!(
            "the memo {} holds a record of this list: status {}, result {:#x}, {}",
            c.memo,
            abi::name_of(&abi::RUN_STATUSES, record.status),
            record.result,
            counted(record.steps, "step", "steps")
        );
        (tj::end_of_record(&c.rule_set, &record), None)
    } else {
        let whole = run.reference(&presented.list, None)?;
        println!(
            "the memo holds no record of this list; the reference evaluator runs it in {}",
            counted(whole.steps, "step", "steps")
        );
        (tj::end_of_reference(&c.rule_set, &whole), Some(whole.steps))
    };
    println!("the run makes the copy {}", end_text(end));
    let begun = c.begun();
    step_size_once_frozen(c, presented.answer_words, settle_asked, cap, &mut std::io::stdout())?;
    let route =
        tj::select_route(g, record.recorded, begun, c.first_step_found, steps.unwrap_or(0), presented.answer_words, m);
    let a_gas = steps.map(|n| tj::evaluate_gas(g, n));
    let b_gas = steps.map(|n| tj::stepped_gas(g, n, presented.answer_words, m));
    if let (Some(a_gas), Some(b_gas)) = (a_gas, b_gas) {
        println!("{}", run_gas_line(a_gas, b_gas));
    }
    let why = if begun && !c.first_step_found {
        "begin has run and the first step call found no memo record, so the run by evaluate is paid nothing for the run (also for a record the memo holds now)".to_string()
    } else if begun {
        "the first step call found the memo record, so the run in steps is paid nothing for the run".to_string()
    } else if record.recorded {
        "the memo holds a record of the list".to_string()
    } else if g.step == 0 {
        println!("{STEP_0_ROUTE}");
        "the copy's step is 0".to_string()
    } else if route == tj::Route::Evaluate {
        "A is at most B".to_string()
    } else {
        "A is more than B".to_string()
    };
    println!(
        "route: {} ({why})",
        match route {
            tj::Route::Evaluate => "settle, the run by evaluate",
            tj::Route::Steps => "step, the run in steps",
        }
    );
    if route == tj::Route::Steps && !settle_asked {
        let sent = send_tally_steps(chain, s, c, &presented, &run, head, cap, &mut std::io::stdout()).await?;
        print_outcome(&sent, Some(c.address), s.sender());
        return Ok(());
    }
    if settle_asked && route == tj::Route::Steps {
        println!("{}", settle_asked_line(begun, b_gas.unwrap_or_default()));
    }
    // The parents.
    let found = if given.is_none() { tally_parents(chain, c, pools, r, head).await? } else { vec![] };
    let named_before = given.as_ref().map_or(found.len(), Vec::len);
    let parents = tj::settle_parents(given.as_deref(), &found, c.address, c.content(), head.timestamp, end);
    if end.undecided() && named_before > 0 {
        println!(
            "the run ends Undecided: the settling call names no parent pool, because the copy skips each named parent (ForwardSkipped, NotFinal) and no unit pays its gas"
        );
    }
    // The parent pools that fit under the gas cap (STEPS.md section 13.12,
    // the route of the run).
    let n = parents.len();
    let fit = tj::settle_fit(chain, s.sender(), c, &parents, cap, block).await?;
    let (k, gas) = match settle_next(fit, n, settle_asked, record.recorded, head.number) {
        SettleNext::Settle { k, gas, refused } => {
            if let Some(line) = refused {
                writeln!(err, "{line}")?;
            }
            (k, gas)
        }
        SettleNext::Steps { why } => {
            println!("{}", settle_in_steps_line(&why));
            if g.step == 0 {
                println!("{STEPS_PAID_NOTHING}");
            }
            let sent = send_tally_steps(chain, s, c, &presented, &run, head, cap, &mut std::io::stdout()).await?;
            print_outcome(&sent, Some(c.address), s.sender());
            return Ok(());
        }
        SettleNext::Stop(error) => bail!("{error}"),
    };
    let shape = tj::SettleCallShape {
        begun,
        first_step_found: c.first_step_found,
        recorded: record.recorded,
        steps: steps.unwrap_or(0),
        answer_words: presented.answer_words,
        m,
        parents: k,
    };
    let no_parent = no_parent_left(given.as_deref(), end);
    let out =
        send_settle(chain, s, c, &shape, &parents, no_parent, gas, key, head.number, &mut std::io::stdout()).await?;
    print_outcome(&out, Some(c.address), s.sender());
    Ok(())
}

/// What the command does after the search of the settling call
/// ([`tj::settle_fit`]; `STEPS.md`, section 13.12, the route `settle`).
/// Nothing is sent before this point.
#[derive(Clone, Debug, PartialEq, Eq)]
enum SettleNext {
    /// Send `settle` that names the first `k` parent pools, with the
    /// estimate `gas`. `refused` is the line of [`refused_text`] for the
    /// smallest number of parent pools whose estimate the node refused, when
    /// there is one.
    Settle { k: usize, gas: u64, refused: Option<String> },
    /// Send `step` in the place of `settle`: `settle` with no parent pool
    /// does not fit, for this reason.
    Steps { why: String },
    /// Stop with this error and send nothing.
    Stop(String),
}

/// [`SettleNext`] of the search `fit` of a settling call with `n` parent
/// pools, for `rules step` (`settle_asked` false) or `rules settle`
/// (`settle_asked` true), with `recorded` true when the memo has a record of
/// the key, at the block `number`. When `settle` with no parent pool does not
/// fit, `rules step` sends `step` in its place when the memo has no record,
/// and the command stops otherwise. When whether it fits is not known, the
/// command stops ([`settle_not_known`]): the route does not change.
fn settle_next(fit: tj::SettleFit, n: usize, settle_asked: bool, recorded: bool, number: u64) -> SettleNext {
    match fit {
        tj::SettleFit::All { gas } => SettleNext::Settle { k: n, gas, refused: None },
        tj::SettleFit::First { k, gas, refused } => {
            let refused = refused.map(|(count, m)| refused_text(&settle_text(count), &m));
            SettleNext::Settle { k, gas, refused }
        }
        tj::SettleFit::NoneFits { why } if !settle_asked && !recorded => SettleNext::Steps { why },
        tj::SettleFit::NoneFits { why } => SettleNext::Stop(format!("settle with no parent pool does not pass: {why}")),
        tj::SettleFit::NotKnown { message } => SettleNext::Stop(settle_not_known(number, &message, settle_asked)),
    }
}

/// The line of `rules step` before it sends `step` in the place of `settle`,
/// because `settle` with no parent pool does not fit for the reason `why`.
fn settle_in_steps_line(why: &str) -> String {
    format!("settle with no parent pool does not pass under the gas cap ({why}): the run goes on in steps")
}

/// The error with which the command stops when the node answers the
/// estimate of `settle` with no parent pool at the block `number` with an
/// error that is not a call failure (`message`, the node's message, with
/// the URL shown only as its origin): `STEPS.md`, section 13.12, the route
/// `settle`. For `rules step` (`settle_asked` false), the error also states
/// that no `step` is sent in the place of `settle`; `rules settle` sends no
/// `step` in any case.
fn settle_not_known(number: u64, message: &str, settle_asked: bool) -> String {
    let no_step = if settle_asked { "" } else { " no step is sent in its place," };
    format!(
        "the node answered the estimate of settle with no parent pool at block {number} with an error that is not a call failure: {message}; it is not known whether settle with no parent pool fits under the gas cap at that block, so the route does not change,{no_step} and nothing is sent"
    )
}

/// Whether a settling call with the parent pools `given` leaves every parent
/// pool to `rules forward`: `--no-parent` (the only way to give an empty
/// list) when the run does not end Undecided (`end`). After an Undecided
/// end, no `forward` is due.
fn no_parent_left(given: Option<&[(Address, U256)]>, end: tj::End) -> bool {
    given.is_some_and(<[_]>::is_empty) && !end.undecided()
}

/// The forward fund of a parent pool of a settling call: the pool, its id,
/// and the balance of its forward fund, or the error of the read of that
/// balance.
type ForwardFund = (Address, U256, std::result::Result<U256, String>);

/// The forward funds of the parent pools `named` of a settling call: each
/// pool with the balance of its forward fund at the block `number`. A read
/// that fails gives its error for that pool and does not stop the send
/// (`STEPS.md`, section 13.12, "The payment of a settling call").
async fn forward_balances(
    chain: &Chain,
    c: &tj::TallyCopy,
    named: &[(Address, U256)],
    number: u64,
) -> Vec<ForwardFund> {
    let mut funds = Vec::with_capacity(named.len());
    for (pools, id) in named {
        let balance = chain
            .view_at(c.address, IBundleJudgeV3::forwardBalanceCall { pools: *pools, id: *id }, BlockId::number(number))
            .await
            .map_err(|e| format!("{e:#}"));
        funds.push((*pools, *id, balance));
    }
    funds
}

/// The line of `A` and `B` of the run by `evaluate` of a list (`STEPS.md`,
/// section 13.10): `a` and `b` at the copy's gas table.
fn run_gas_line(a: U256, b: U256) -> String {
    format!(
        "A = evaluateFixed + evaluateStep x s = {a}; B = begin + answerWord x w + memoCheckEntry x m' + stepCall x ceil(s / d) + step x s = {b} (STEPS.md section 13.10)"
    )
}

/// The line that `rules settle` prints when it sends `settle` on the route
/// `step`: once `begin` has run (`begun`), the call is paid nothing for the
/// run; else the run is paid the gas `b` (`STEPS.md`, section 13.10).
fn settle_asked_line(begun: bool, b: U256) -> String {
    if begun {
        "settle is sent because rules settle asks for it: the call is paid nothing for the run".to_string()
    } else {
        format!(
            "settle is sent because rules settle asks for it: the run is paid the gas B = {b}, which can be less than the gas of the run"
        )
    }
}

/// The line that a tool prints before it sends `settle` when `begin` has
/// not run and the memo has no record of the key `key` (`STEPS.md`, section
/// 13.12, "The payment of a settling call"). A first step call at an `m` at
/// most `memoCheckMaxEntries` that finds such a record makes
/// `firstStepFound()` true, and a settling call after it is then paid
/// `MemoHit` and `MemoCheck` (section 13.10, "The run is paid on one route
/// only"). The condition on the phase None holds for both cases, and only
/// the units of the run change: the `ForwardInCall` units of the named
/// parent pools stay as printed.
fn settle_record_line(key: B256) -> String {
    format!(
        "if another call writes a record of the key {key} before this settling call runs, and the copy is still in the phase None when this call runs, the run is paid MemoHit and MemoCheck in place of the printed units of the run when begin has still not run, or when a first step call runs begin before this settling call and finds that record with m at most memoCheckMaxEntries"
    )
}

/// The line that a tool prints before it sends `settle` when `begin` has
/// not run, and the memo has no record of the key `key` or `m` is above
/// `memoCheckMaxEntries` (`STEPS.md`, section 13.12, "The payment of a
/// settling call"). A first step call leaves `firstStepFound()` false when
/// the memo has no record of the key at the time that call runs, or when
/// `m` is above `memoCheckMaxEntries` (the call then makes no check of the
/// memo). When such a call runs before the settling call, the run is paid
/// on the route `step`, and the settling call is paid nothing for the run
/// (section 13.10, "The run is paid on one route only").
fn settle_first_step_line(key: B256) -> String {
    format!(
        "a first step call that runs begin before the settling call runs makes the settling call paid nothing for the run, when the memo has no record of the key {key} at the time that the first step call runs, or when m is above memoCheckMaxEntries, and the copy is still in the phase None at the time that the settling call runs"
    )
}

/// The line that a tool prints before it sends `settle`, whether or not
/// `begin` has run (`STEPS.md`, section 13.12, "The payment of a settling
/// call"). `settle` runs only in the phase None. A settling call, or a step
/// call that ends the run, ends the phase None, so a settling call after it
/// reverts, and a reverted call is paid nothing from the step fund or from a
/// forward fund.
const SETTLE_REVERT_LINE: &str =
    "if a step call or a settling call runs before this call and ends the run, this call reverts and is paid nothing";

/// The lines that a tool prints after the payment lines of a settling call
/// of the shape `shape`, at the copy's `memoCheckMaxEntries` `max_entries`,
/// on the key `key` (`STEPS.md`, section 13.12): first, whether or not
/// `begin` has run, [`SETTLE_REVERT_LINE`]; then, only before `begin` has run,
/// [`settle_record_line`] when the memo has no record of the key, and
/// [`settle_first_step_line`] when the memo has no record of the key or `m`
/// is above `max_entries`.
fn settle_before_lines(shape: &tj::SettleCallShape, max_entries: u64, key: B256) -> Vec<String> {
    let mut lines = vec![SETTLE_REVERT_LINE.to_string()];
    if shape.begun {
        return lines;
    }
    if !shape.recorded {
        lines.push(settle_record_line(key));
    }
    if !shape.recorded || shape.m > U256::from(max_entries) {
        lines.push(settle_first_step_line(key));
    }
    lines
}

/// The lines of the payment of a settling call to the copy `c` (`STEPS.md`,
/// section 13.12, "The payment of a settling call"): the units of the call
/// with their figures, the gas that those units pay at the copy's gas
/// table, the token payment from the forward fund of each named parent pool
/// (`forwards`: the pool, its id and the balance of its forward fund, or
/// the error of the read of that balance) and from the step fund, each at
/// `pricePerGas` and the fund's balance, and, when that gas is less than the
/// estimate, each cause that applies. The command reads no price of the
/// token, and no line stops the send.
fn settle_payment_lines(c: &tj::TallyCopy, payment: &tj::SettleCallPayment, forwards: &[ForwardFund]) -> Vec<String> {
    let listed = if payment.units.is_empty() {
        "no unit".to_string()
    } else {
        payment
            .units
            .iter()
            .map(|(unit, figure, count)| format!("{} {count} at {figure} gas", unit.name()))
            .collect::<Vec<_>>()
            .join(", ")
    };
    let mut lines = vec![format!(
        "units of the call: {listed}; the gas that these units pay at the copy's gas table: {}",
        payment.gas
    )];
    let forward_figure =
        payment.units.iter().find(|(unit, _, _)| *unit == tj::SettleUnit::ForwardInCall).map(|(_, figure, _)| *figure);
    if let Some(figure) = forward_figure {
        for (pools, id, balance) in forwards {
            lines.push(match balance {
                Ok(balance) => format!(
                    "payment from the forward fund of parent pool {id} on {pools}: {}, paid only for a forward that succeeds; at pricePerGas {} and the balance {balance} of that forward fund",
                    tj::amount(c.price(), figure, U256::from(1u8), *balance),
                    c.price()
                ),
                Err(e) => format!(
                    "payment from the forward fund of parent pool {id} on {pools}: the balance of that forward fund is not read ({e})"
                ),
            });
        }
    }
    let items: Vec<(U256, U256)> = payment
        .units
        .iter()
        .filter(|(unit, _, _)| unit.from_step_fund())
        .map(|(_, figure, count)| (*figure, *count))
        .collect();
    lines.push(format!(
        "payment from the step fund: {}; at pricePerGas {} and the balance {} of the step fund",
        tj::paid_in_order(c.price(), c.fund_balance, &items),
        c.price(),
        c.fund_balance
    ));
    if let Some(short) = &payment.short {
        lines.push("the units of the call pay for less gas than the estimate of the call's gas".to_string());
        for cause in short {
            lines.push(format!("  {}", tj::settle_short_cause_text(cause)));
        }
    }
    lines
}

/// The line that a tool prints after the parent pools that a settling call
/// does not name, and with `--no-parent` when the run does not end
/// Undecided (`STEPS.md`, section 13.12, the route `settle`). The Pools
/// contract accepts `rule` only in the forward window of a pool (section
/// 8), and `forward` reverts when `rule` reverts. A settling call that ends
/// the run forwards only the pools that it names, so a pool that it does not
/// name and that no `forward` rules in that window is not ruled by the copy.
/// When another settling call ends the run first, that call can forward a
/// pool that this call does not name, so the line holds only when this call
/// ends the run.
const NOT_NAMED_WINDOW_LINE: &str = "if this settling call ends the run, any parent pool this call does not name is ruled only when a forward call on that pool is mined in that pool's forward window (before its ruleBy), and without such a forward call that pool is not ruled by the verdict";

/// Sends `settle` with the first `shape.parents` of the parent pools
/// `parents` of the copy `c`, at the gas limit `gas` (the estimate of that
/// call), after it prints the estimate, each parent pool that the call does
/// not name, [`NOT_NAMED_WINDOW_LINE`] after them (and, when `no_parent`
/// is true, after the estimate), and the payment of the settling call
/// (`STEPS.md`, section 13.12): `key` is the memo key of the presented list
/// and `number` the block of the state. `no_parent` is true for
/// `--no-parent` when the run does not end Undecided. The command has no
/// figures measured on the rule set. No line stops the send.
#[allow(clippy::too_many_arguments)]
async fn send_settle(
    chain: &Chain,
    s: &Sending,
    c: &tj::TallyCopy,
    shape: &tj::SettleCallShape,
    parents: &[(Address, U256)],
    no_parent: bool,
    gas: u64,
    key: B256,
    number: u64,
    out: &mut (dyn std::io::Write + Send),
) -> Result<Outcome> {
    let (k, n) = (shape.parents, parents.len());
    let (named, not_named) = parents.split_at(k);
    if k < n {
        writeln!(out, "due: settle with {k} of {}, gas estimate {gas}", counted(n, "parent pool", "parent pools"))?;
        for (pools, id) in not_named {
            writeln!(out, "  parent pool {id} on {pools}: not named")?;
        }
        writeln!(out, "{NOT_NAMED_WINDOW_LINE}")?;
    } else {
        writeln!(out, "due: {}, gas estimate {gas}", settle_text(n))?;
        if no_parent {
            writeln!(out, "{NOT_NAMED_WINDOW_LINE}")?;
        }
    }
    let forwards = forward_balances(chain, c, named, number).await;
    let payment = tj::settle_call_payment(c.gas(), shape, None, gas);
    for line in settle_payment_lines(c, &payment, &forwards) {
        writeln!(out, "{line}")?;
    }
    for line in settle_before_lines(shape, c.gas().memo_check_max_entries, key) {
        writeln!(out, "{line}")?;
    }
    tx::run(chain, s, c.address, tj::settle_call(named), Some(gas)).await
}

/// What `rules step` does with the estimate of the read call that freezes
/// the tally (`STEPS.md`, section 13.11, the counter words and the read call
/// that freezes the tally).
#[derive(Clone, Debug, PartialEq, Eq)]
enum FreezeFit {
    /// The estimate fits under the gas cap: the read call is sent with this
    /// estimate.
    Send(u64),
    /// The estimate does not fit, or fails: the lines to print, and the
    /// error with which the command stops. Nothing is sent.
    Stop { lines: Vec<String>, error: String },
}

/// [`FreezeFit`] of the answer to the estimate of the read call that
/// freezes the tally of the copy at `copy` (the chunk of the last part
/// alone, or the empty chunk for a list of no part, with the tail 0,
/// `settle` false and no parent), from `sender` (the address of
/// `--key-file`, else of `--from`, else none), at the block `number`, under
/// the gas cap `gas_cap`:
///
/// - An estimate at most `gas_cap`: [`FreezeFit::Send`].
/// - An estimate above `gas_cap`, or a report of the node that the call runs
///   out of gas: that the copy cannot freeze its tally for that address (or,
///   with no sender address, for the node's default sender) at this gas cap
///   at that block, and that no read call with the tail 0 is sent.
/// - Another revert, another error answer of the node, or no JSON-RPC
///   answer: that revert, the node's message, or that the node gave no
///   answer. The lines state neither that the copy can freeze its tally nor
///   that it cannot.
fn freeze_fit(
    answer: &chain::EstimateAnswer,
    sender: Option<Address>,
    copy: Address,
    gas_cap: u64,
    number: u64,
) -> FreezeFit {
    use chain::EstimateAnswer as E;
    let neither = "this states neither that the copy can freeze its tally nor that it cannot";
    let does_not_fit = match answer {
        E::Gas(g) if *g <= gas_cap => return FreezeFit::Send(*g),
        E::Gas(g) => format!(
            "the estimate of the read call that freezes the tally at block {number} is {g}, more than the gas cap {gas_cap}"
        ),
        E::OutOfGas(m) => {
            format!("the node reports that the read call that freezes the tally at block {number} runs out of gas: {m}")
        }
        E::Failed { revert, message } => {
            let data = if revert.is_empty() { "no revert data".to_string() } else { tx::describe(revert) };
            return FreezeFit::Stop {
                lines: vec![format!(
                    "the estimate of the read call that freezes the tally at block {number} reverted: {data}; the node's message: {message}; {neither}"
                )],
                error: "the estimate of the read call that freezes the tally reverted: nothing is sent".to_string(),
            };
        }
        E::Error(m) => {
            return FreezeFit::Stop {
                lines: vec![format!(
                    "the node answered the estimate of the read call that freezes the tally at block {number} with an error: {m}; {neither}"
                )],
                error: "the node answered the estimate of the read call that freezes the tally with an error: nothing is sent"
                    .to_string(),
            };
        }
        E::NoAnswer(m) => {
            return FreezeFit::Stop {
                lines: vec![format!(
                    "the node gave no answer to the estimate of the read call that freezes the tally at block {number}: {m}; {neither}"
                )],
                error:
                    "the node gave no answer to the estimate of the read call that freezes the tally: nothing is sent"
                        .to_string(),
            };
        }
    };
    let mut lines = vec![does_not_fit];
    match sender {
        Some(a) => lines.push(format!(
            "the copy at {copy} cannot freeze its tally for the address {a} at the gas cap {gas_cap} at block {number} (STEPS.md section 13.7)"
        )),
        None => lines.push(format!(
            "the estimate named no sender address (no --key-file and no --from): the copy at {copy} cannot freeze its tally for the node's default sender at the gas cap {gas_cap} at block {number} (STEPS.md section 13.7)"
        )),
    }
    FreezeFit::Stop {
        lines,
        error: "the read call that freezes the tally does not fit under the gas cap: no read call with the tail 0 is sent, and nothing is sent".to_string(),
    }
}

/// What `rules step` does with the estimate of `step(0)` (`STEPS.md`,
/// section 13.12, the route of the run).
#[derive(Clone, Debug, PartialEq, Eq)]
enum ZeroStep {
    /// The estimate fits under the gas cap: `step(0)` is the first step
    /// call, with this estimate.
    Send(u64),
    /// The estimate does not fit, or fails: the lines to print, and the
    /// error with which the command stops. Nothing is sent.
    Stop { lines: Vec<String>, error: String },
}

/// [`ZeroStep`] of the answer to the estimate of `step(0)` on the copy at
/// `copy`, from `sender` (the address of `--key-file`, else of `--from`,
/// else none), at the block `number`, under the gas cap `gas_cap`:
///
/// - An estimate at most `gas_cap`: [`ZeroStep::Send`].
/// - An estimate above `gas_cap`, or a report of the node that the call runs
///   out of gas: the sender address and that the copy has no stepped route
///   for that address at this gas cap at that block, or, with no sender
///   address, that the estimate named none and that a first step call from
///   the node's default sender does not fit; then, in either case, that the
///   gas of a first step call changes with the token balance of the sender
///   and the balance of the step fund, and that `rules settle` sends
///   `settle` when `settle` with no parent pool fits.
/// - Another revert, another error answer of the node, or no JSON-RPC
///   answer: that revert, the node's message, or that the node gave no
///   answer. The lines state neither that the copy has a stepped route nor
///   that it has none.
fn zero_step(
    answer: &chain::EstimateAnswer,
    sender: Option<Address>,
    copy: Address,
    gas_cap: u64,
    number: u64,
) -> ZeroStep {
    use chain::EstimateAnswer as E;
    let does_not_fit = match answer {
        E::Gas(g) if *g <= gas_cap => return ZeroStep::Send(*g),
        E::Gas(g) => format!("the estimate of step(0) at block {number} is {g}, more than the gas cap {gas_cap}"),
        E::OutOfGas(m) => format!("the node reports that step(0) at block {number} runs out of gas: {m}"),
        E::Failed { revert, message } => {
            let data = if revert.is_empty() { "no revert data".to_string() } else { tx::describe(revert) };
            return ZeroStep::Stop {
                lines: vec![format!(
                    "the estimate of step(0) at block {number} reverted: {data}; the node's message: {message}"
                )],
                error: "the estimate of step(0) reverted: step(0) is not sent, and nothing is sent".to_string(),
            };
        }
        E::Error(m) => {
            return ZeroStep::Stop {
                lines: vec![format!("the node answered the estimate of step(0) at block {number} with an error: {m}")],
                error:
                    "the node answered the estimate of step(0) with an error: step(0) is not sent, and nothing is sent"
                        .to_string(),
            };
        }
        E::NoAnswer(m) => {
            return ZeroStep::Stop {
                lines: vec![format!("the node gave no answer to the estimate of step(0) at block {number}: {m}")],
                error: "the node gave no answer to the estimate of step(0): step(0) is not sent, and nothing is sent"
                    .to_string(),
            };
        }
    };
    let mut lines = vec![does_not_fit];
    match sender {
        Some(a) => {
            lines.push(format!("the sender address of the estimate: {a}"));
            lines.push(format!(
                "the copy at {copy} has no stepped route for the address {a} at the gas cap {gas_cap} at block {number}"
            ));
        }
        None => lines.push(format!(
            "the estimate named no sender address (no --key-file and no --from): a first step call from the node's default sender does not fit under the gas cap {gas_cap} at block {number}"
        )),
    }
    lines.push(
        "the gas of a first step call changes with the token balance of the sender and the balance of the step fund (STEPS.md section 13.7)"
            .to_string(),
    );
    lines.push(format!(
        "rules settle sends settle on the copy at {copy} when settle with no parent pool fits under the gas cap"
    ));
    ZeroStep::Stop { lines, error: "the first step call does not fit under the gas cap: nothing is sent".to_string() }
}

/// The line that `rules step` prints before it sends a first step call at
/// an `m` at most `memoCheckMaxEntries` (`STEPS.md`, section 13.12): the
/// read of the memo's `recordOf(key)` at the block `number` does not show a
/// record that another sender's call writes after that block and before the
/// first step call, and the first step call is paid nothing when the memo
/// has a record of the key at the time that the call runs.
fn memo_record_line(key: B256, number: u64) -> String {
    format!(
        "the first step call is paid nothing when the memo has a record of the key {key} at the time that the call runs: the read of recordOf at block {number} does not show a record that another sender's call writes after that block, in the block of the first step call or in a block before it"
    )
}

/// The line that `rules step` prints before it sends a first step call
/// (`STEPS.md`, section 13.12, "The payment of a step call"): the call
/// reverts with `WrongPhase` when a step call or a settling call that runs
/// before it ends the run (each ends the phase None); else a step call that
/// runs `begin` first leaves this call with `so.first` false, so the copy
/// pays it as a later step call (section 13.10). When the call checks the
/// memo (`checked`: `m` at most `memoCheckMaxEntries`), the line also states
/// that the call is paid nothing when that call found a record of the key
/// `key` (`firstStepFound()` true). Above `memoCheckMaxEntries`, `begin`
/// makes no check of the memo, so `firstStepFound()` stays false and the
/// line leaves the record out.
fn step_start_line(checked: bool, key: B256) -> String {
    let opening = "if a step call or a settling call runs before this call and ends the run, this call reverts and is paid nothing. Otherwise, if another step call runs begin before this call, this call runs as a later step call and does not do the work of the first step call. As a later step call, it is paid no Begin, AnswerWords or MemoCheck.";
    if checked {
        format!(
            "{opening} If the step call that ran begin found a record of the key {key}, this call is paid nothing for the run. If that earlier call did not find a record, this call is paid EvalSteps for the steps it runs, and StepCall when it ends the run or runs at least 1 step and at least stepCallMinSteps steps"
        )
    } else {
        format!(
            "{opening} Instead, it is paid EvalSteps for the steps it runs, and StepCall when it ends the run or runs at least 1 step and at least stepCallMinSteps steps"
        )
    }
}

/// The line that `rules step` prints before it sends a step call after the
/// first, of `size` steps (`STEPS.md`, section 13.12, "The payment of a step
/// call"): the call reverts with `WrongPhase` when a step call or a settling
/// call that runs before it ends the run (each ends the phase None); else
/// another step call that runs first leaves the steps of the run after it;
/// when those are at most `size` and the call does not run out of its gas
/// limit (the estimate, read before that other call), the copy's evaluator
/// runs them and the run ends, so the call is paid `EvalSteps` for them and
/// `StepCall` (section 13.10). The gas limit must cover the steps, the end of
/// the run and the payments that `step` makes after the run ends (`StepCall`
/// among them); a call that runs out of its gas limit reverts and is paid
/// nothing (section 11).
fn later_step_line(size: u64) -> String {
    format!(
        "if a step call or a settling call runs before this call and ends the run, this call reverts and is paid nothing. Otherwise, another step call that runs before this call can leave fewer steps of the run. When the remaining steps are at most {size}, the size of this call, and this call does not run out of its gas limit, this call runs those steps and ends the run. It is then paid EvalSteps for those steps and StepCall"
    )
}

/// The lines that `rules step` prints after the payment lines of a step
/// call of `size` steps, on the key `key` read at the block `number`
/// (`STEPS.md`, section 13.12, "The payment of a step call"): on a first
/// step call, [`memo_record_line`] when the call checks the memo
/// (`checked`: `m` at most `memoCheckMaxEntries`), and [`step_start_line`]
/// in the form for `checked`; on a step call after the first,
/// [`later_step_line`].
fn step_before_lines(first_call: bool, checked: bool, size: u64, key: B256, number: u64) -> Vec<String> {
    let mut lines = Vec::new();
    if first_call {
        if checked {
            lines.push(memo_record_line(key, number));
        }
        lines.push(step_start_line(checked, key));
    } else {
        lines.push(later_step_line(size));
    }
    lines
}

/// The lines of the payment of a step call to the copy `c` (`STEPS.md`,
/// section 13.12, "The payment of a step call"): that the step fund pays the
/// call nothing for the run; or the units of the call with their figures,
/// the gas that those units pay at the copy's gas table, the token payment
/// at `pricePerGas` and the balance of the step fund, and, when that gas is
/// less than the estimate, each cause that applies. The command reads no
/// price of the token, and no line stops the send.
fn step_payment_lines(c: &tj::TallyCopy, payment: &tj::StepCallPayment, first_call: bool) -> Vec<String> {
    let (units, gas, short) = match payment {
        tj::StepCallPayment::Unpaid => {
            return vec![
                "payment from the step fund: 0; the step fund pays the call nothing for the run (STEPS.md section 13.10, the run is paid on one route only)"
                    .to_string(),
            ];
        }
        tj::StepCallPayment::Paid { units, gas, short } => (units, gas, short),
    };
    let items: Vec<(U256, U256)> = units.iter().map(|(_, figure, count)| (U256::from(*figure), *count)).collect();
    let listed = units
        .iter()
        .map(|(unit, figure, count)| format!("{} {count} at {figure} gas", unit.name()))
        .collect::<Vec<_>>()
        .join(", ");
    let mut lines = vec![
        format!("units of the call: {listed}; the gas that these units pay at the copy's gas table: {gas}"),
        format!(
            "payment from the step fund: {}{}; at pricePerGas {} and the balance {} of the step fund",
            tj::paid_in_order(c.price(), c.fund_balance, &items),
            if first_call && c.rule_set.mode != ::tally::Mode::Listed {
                " (this is the first step call: it runs begin and seal and writes the answer table)"
            } else if first_call {
                // In the mode Listed, the copy writes no answer table
                // (STEPS.md section 13.10, w = 0).
                " (this is the first step call: it runs begin and seal)"
            } else {
                ""
            },
            c.price(),
            c.fund_balance
        ),
    ];
    if let Some(short) = short {
        lines.push("the units of the call pay for less gas than the estimate of the call's gas".to_string());
        for cause in short {
            lines.push(format!("  {}", tj::short_cause_text(cause)));
        }
    }
    lines
}

/// An error when the copy `c`, read again at the block `number`, is no
/// longer in the phase None with its tally frozen, or when the route of the
/// run at that block is `settle` (`STEPS.md`, section 13.12, the route of
/// the run): `begin` has run and `firstStepFound()` is true (item 1), or
/// `begin` has not run and the memo's `recordOf(key)`, read again at that
/// block, is a record (item 3). Then no step is sent, and nothing is sent.
/// A later `rules step` sends `settle` only when `settle` with no parent
/// pool fits under the gas cap at its block, and else stops with an error
/// (section 13.12, the route `settle`).
async fn tally_step_still_due(chain: &Chain, c: &tj::TallyCopy, key: B256, number: u64) -> Result<()> {
    if c.phase != 0 || !c.progress.frozen {
        bail!(
            "the copy at {} is now in the phase {} with the run {}: step is not due, and nothing is sent; run rules step again to see what is due",
            c.address,
            abi::name_of(&abi::PHASES, c.phase),
            abi::name_of(&abi::RUN_STATUSES, c.progress.run)
        );
    }
    if c.begun() {
        if c.first_step_found {
            bail!(
                "at block {number}, begin has run on the copy at {} and firstStepFound() is true, so the route of the run is settle (STEPS.md section 13.12): no step is sent, and nothing is sent; a later rules step sends settle when settle with no parent pool fits under the gas cap, and otherwise stops with an error and sends nothing",
                c.address
            );
        }
        return Ok(());
    }
    if tj::memo_record(chain, c, key, BlockId::number(number)).await?.recorded {
        bail!(
            "at block {number}, begin has not run on the copy at {} and the memo {} has a record of the presented list, so the route of the run is settle (STEPS.md section 13.12): no step is sent, and nothing is sent; a later rules step sends settle when settle with no parent pool fits under the gas cap, and otherwise stops with an error and sends nothing",
            c.address,
            c.memo
        );
    }
    Ok(())
}

/// The copy read again at a new latest block, with the checks of STEPS.md
/// section 13.11, the gas cap at that block, and that block. Each caller
/// reads the copy again before a send of step, so the delegation check of
/// check 5 is made here too.
async fn tally_read_again(chain: &Chain, c: &tj::TallyCopy, s: &Sending) -> Result<(tj::TallyCopy, chain::Head, u64)> {
    let head = chain.head().await?;
    let again = tj::read_copy(chain, c.factory, c.address, BlockId::number(head.number), c.found).await?;
    tj::check_evaluator_not_delegated(&again)?;
    let cap = s.sizing_cap(chain.transaction_gas(&head).await?)?;
    Ok((again, head, cap))
}

/// Sends the next `step` of a copy, sized as `rules step` sizes the step of
/// a BundleJudgeV3 (STEPS.md section 11, item 2), with the reference run on
/// the presented list. Before the simulation and the send it reads a new
/// latest block: when the run moved, the copy is read again with its checks
/// and the step is sized again. After a mined step that ran out of gas, the
/// step is sized again with at most half the steps, down to one step. After
/// each read again, [`tally_step_still_due`] stops the command with an error
/// when the route of the run at that block is `settle`. When `begin` has not
/// run and the search stops because one step does not fit, the command
/// estimates `step(0)` and does what [`zero_step`] gives (`STEPS.md`,
/// section 13.12, the route of the run). The lines go to `out`, and the
/// outcome of the simulation or the send is returned for the caller to
/// print.
#[allow(clippy::too_many_arguments)]
async fn send_tally_steps(
    chain: &Chain,
    s: &Sending,
    first: &tj::TallyCopy,
    presented: &tj::Presented,
    run: &tj::Run,
    head: chain::Head,
    gas_cap: u64,
    out: &mut (dyn std::io::Write + Send),
) -> Result<Outcome> {
    let list = &presented.list;
    let key = tj::memo_key_of(first, list);
    let mut c = first.clone();
    let mut head = head;
    let mut gas_cap = gas_cap;
    let mut bound: Option<u64> = None;
    loop {
        let (size, gas, data) = loop {
            let block = BlockId::number(head.number);
            let done: u64 = u64::try_from(c.progress.steps).map_err(|_| anyhow!("the step count is too large"))?;
            let mut search = instance::StepSearch::up_to(bound);
            let checked = loop {
                instance::drive_step_search(chain, s.sender(), c.address, gas_cap, block, &mut search).await?;
                let Some(lo) = search.leveled() else {
                    break None;
                };
                let upto =
                    done.checked_add(lo).ok_or_else(|| anyhow!("the step count and the step size are too large"))?;
                let r_lo = run.reference(list, Some(upto))?;
                if r_lo.finished() {
                    break Some(r_lo);
                }
                search.not_finished();
            };
            let refusal = search.refusal().cloned();
            let (size, gas, data) = match search.result() {
                Fit::Fails { size, failed, gas, refused } => {
                    let why = fails_why(failed, gas, refused, gas_cap);
                    let also = refusal.filter(|(r, _)| *r != size).map(|(r, m)| refused_text(&step_text(r), &m));
                    let text = fails_text(&step_text(size), &why, also.as_deref());
                    if c.begun() {
                        bail!("{text}");
                    }
                    // begin has not run: the command estimates step(0)
                    // (STEPS.md section 13.12, the route of the run).
                    writeln!(out, "{text}; begin has not run, so step(0) is estimated")?;
                    let answer = chain.estimate_answer_at(s.sender(), c.address, &instance::step_call(0), block).await;
                    match zero_step(&answer, s.sender(), c.address, gas_cap, head.number) {
                        ZeroStep::Send(gas) => (0, gas, instance::step_call(0)),
                        ZeroStep::Stop { lines, error } => {
                            for line in lines {
                                writeln!(out, "{line}")?;
                            }
                            bail!("{error}");
                        }
                    }
                }
                Fit::Fits { size, gas, data } => {
                    if let Some((refused, m)) = refusal {
                        eprintln!("{}", refused_text(&step_text(refused), &m));
                    }
                    (size, gas, data)
                }
            };
            writeln!(out, "due: step({size}), gas estimate {gas}")?;
            let (does, finishes) = if size == 0 {
                writeln!(
                    out,
                    "step(0) does the work of the first step call (begin, seal and the answer table) and runs no step of the run; a later rules step sizes the next step call with the search of STEPS.md section 11, item 2"
                )?;
                (0, false)
            } else {
                let upto =
                    done.checked_add(size).ok_or_else(|| anyhow!("the step count and the step size are too large"))?;
                let reference = match checked {
                    Some(r_lo) => r_lo,
                    None => run.reference(list, Some(upto))?,
                };
                if reference.finished() && reference.steps <= done {
                    bail!(
                        "the reference evaluator finds {} in the whole run, and the copy has run {done} and is still running: the stored definitions or the presented list differ from the reference's",
                        counted(reference.steps, "step", "steps")
                    );
                }
                let does = if reference.finished() { reference.steps - done } else { size };
                if reference.finished() {
                    writeln!(
                        out,
                        "this step does the last {} of the run, {} in all: the copy becomes {}",
                        counted_after_the(does, "step", "steps"),
                        reference.steps,
                        end_text(tj::end_of_reference(&c.rule_set, &reference))
                    )?;
                } else {
                    writeln!(
                        out,
                        "the run goes on after this step: the reference is not finished after {}",
                        counted(upto, "step", "steps")
                    )?;
                }
                (does, reference.finished())
            };
            let g = c.gas();
            let first_call = !c.begun();
            let shape = tj::StepCallShape {
                first: first_call,
                ends: finishes,
                steps: does,
                answer_words: presented.answer_words,
                m: c.progress.m,
            };
            // The command sends step only on the route step: firstStepFound()
            // is false once begin has run, and before begin the memo's
            // recordOf at this block shows no record (tally_run and
            // tally_step_still_due stop the command otherwise). The command
            // has no figures measured on the rule set.
            let payment = tj::step_call_payment(g, &shape, c.first_step_found, false, None, gas);
            for line in step_payment_lines(&c, &payment, first_call) {
                writeln!(out, "{line}")?;
            }
            let checked = c.progress.m <= U256::from(g.memo_check_max_entries);
            for line in step_before_lines(first_call, checked, size, key, head.number) {
                writeln!(out, "{line}")?;
            }
            let latest = chain.head().await?;
            if !tj::progress_moved(chain, &c, BlockId::number(latest.number)).await? {
                break (size, gas, data);
            }
            let (again, again_head, again_cap) = tally_read_again(chain, &c, s).await?;
            writeln!(
                out,
                "the run moved from step {} ({}) to step {} ({}) while this command ran, because a transaction of another sender was mined first: the step is sized and estimated again",
                c.progress.steps,
                abi::name_of(&abi::RUN_STATUSES, c.progress.run),
                again.progress.steps,
                abi::name_of(&abi::RUN_STATUSES, again.progress.run)
            )?;
            (c, head, gas_cap) = (again, again_head, again_cap);
            tally_step_still_due(chain, &c, key, head.number).await?;
        };
        let e = match tx::run(chain, s, c.address, data, Some(gas)).await {
            Ok(sent) => return Ok(sent),
            Err(e) => e,
        };
        let Some(next) = halved_after(&e, size) else {
            bail!("{}", step_failed_text(&e));
        };
        eprintln!("{e:#}");
        writeln!(out, "{}", halved_text(size, next))?;
        bound = Some(next);
        (c, head, gas_cap) = tally_read_again(chain, &c, s).await?;
        tally_step_still_due(chain, &c, key, head.number).await?;
    }
}

async fn settle(a: SettleArgs) -> Result<()> {
    let s = sending(&a.sending)?;
    let chain = chain::connect(&a.rpc).await?;
    let inst = address_flag(&a.instance, "--instance")?;
    let given = if a.parent.is_empty() {
        None
    } else {
        Some(a.parent.iter().map(|p| parse_pool_pair(p, "--parent")).collect::<Result<Vec<_>>>()?)
    };
    let pools = pools_flags(&a.pools)?;
    let given = match (given, a.no_parent) {
        (Some(g), _) => Some(g),
        (None, true) => Some(vec![]),
        (None, false) if pools.is_empty() => bail!(
            "give --pools to find the parent pools whose forward window is open, --parent to name parent pools, or --no-parent to name none"
        ),
        (None, false) => None,
    };
    let Some((c, r, head)) =
        tally_copy(&chain, Some(a.tally_factory.as_str()), a.code_cap, inst, &a.range, &mut std::io::stdout()).await?
    else {
        bail!("{inst} is not a copy of the tally factory {}: nothing is sent", a.tally_factory);
    };
    match c.phase {
        0 => {}
        p => {
            bail!("the copy is in the phase {}: settle is not due, and nothing is sent", abi::name_of(&abi::PHASES, p))
        }
    }
    if !c.progress.frozen {
        bail!(
            "the tally of the copy is not frozen ({} read): settle is not due, and nothing is sent; rules step reads the parts",
            counted(c.progress.read, "part", "parts")
        );
    }
    let cap = s.sizing_cap(chain.transaction_gas(&head).await?)?;
    tally_run(&chain, &s, &c, given, &pools, r, head, cap, true, &mut std::io::stderr()).await
}

async fn tally_forward(
    chain: &Chain,
    s: &Sending,
    a: &ForwardArgs,
    c: &tj::TallyCopy,
    head: chain::Head,
) -> Result<()> {
    let pools = address_flag(&a.pools, "--pools")?;
    let id = u256_flag(&a.pool, "--pool")?;
    let block = BlockId::number(head.number);
    let pool = chain.view_at(pools, IPools::poolCall { id }, block).await?;
    let balance = chain.view_at(c.address, IBundleJudgeV3::forwardBalanceCall { pools, id }, block).await?;
    if !pools::is_parent(&pool, c.address, c.content()) {
        println!("warning: pool {id} on {pools} is not a parent pool of the copy (its judge or content differs)");
    }
    println!(
        "phase {}, forward window {}",
        abi::name_of(&abi::PHASES, c.phase),
        if pools::window_open(&pool, head.timestamp) { "open" } else { "closed" }
    );
    println!(
        "payment from the forward fund: {}",
        tj::amount(c.price(), U256::from(c.gas().forward), U256::from(1u8), balance)
    );
    let data: Bytes = IBundleJudgeV3::forwardCall { pools, id }.abi_encode().into();
    let out = tx::run(chain, s, c.address, data, None).await?;
    print_outcome(&out, Some(c.address), s.sender());
    Ok(())
}

/// The stand-in node of the library's tests, for the tests of the commands.
/// Its paths `crate::chain` and `crate::config` are the library's modules,
/// imported at the top of this file.
#[cfg(test)]
#[allow(dead_code)]
#[path = "mock.rs"]
mod mock;

#[cfg(test)]
mod tests {
    use super::*;
    use clap::CommandFactory;

    #[test]
    fn the_lines_on_the_known_parts_at_a_count_of_1() {
        assert_eq!(part_pools_head(1, 7), "the pool of the known part, at block 7:");
        assert_eq!(part_pools_head(2, 7), "the pools of the 2 known parts, at block 7:");
        assert_eq!(list_so_far_text(0), "the tally is not frozen: the list is that of the 0 parts counted so far");
        assert_eq!(list_so_far_text(1), "the tally is not frozen: the list is that of 1 part counted so far");
        assert_eq!(list_so_far_text(11), "the tally is not frozen: the list is that of the 11 parts counted so far");
    }

    /// The long help of a command, with every run of white space made one
    /// space, so that a sentence can be found whatever the line width.
    fn help(name: &str) -> String {
        let mut cli = Cli::command();
        let text = cli.find_subcommand_mut(name).expect("the command exists").render_long_help().to_string();
        text.split_whitespace().collect::<Vec<_>>().join(" ")
    }

    #[test]
    fn the_commands_of_a_copy_take_the_tally_factory_and_the_range() {
        for name in ["fund", "withdraw", "parts", "eval", "step", "status", "forward", "settle"] {
            let text = help(name);
            assert!(text.contains("--tally-factory"), "{name}: {text}");
            assert!(text.contains("--from-block") && text.contains("--window"), "{name}: {text}");
            // The shared flag's help names the checks that rules withdraw
            // makes. settle has its own required flag, and is not a
            // withdraw path.
            if name != "settle" {
                assert!(text.contains("(rules withdraw makes checks 1 to 4 only)"), "{name}: {text}");
            }
        }
        // eval takes --tally-factory only with --instance.
        let factory = "0x00000000000000000000000000000000000000fa";
        let Command::Eval(a) = Cli::try_parse_from(["rules", "eval", "--tally-factory", factory]).unwrap().command
        else {
            unreachable!("the command is eval")
        };
        let e = eval_command(a).unwrap_err().to_string();
        assert!(e.contains("--tally-factory goes with --instance"), "{e}");
        // rules step names the four routes after begin and before it.
        let step = help("step");
        assert!(
            step.contains(
                "When begin has run and firstStepFound() is false, it selects step, also when the memo holds a record of the presented list."
            ),
            "{step}"
        );
        assert!(!step.contains("it sends step, also when the memo holds a record"), "{step}");
        assert!(step.contains("EIP-7702 delegation designator"), "{step}");
        assert!(
            step.contains("the run is paid MemoHit and MemoCheck in place of the printed units of the run"),
            "{step}"
        );
        assert!(step.contains("A of STEPS.md section 13.10 (evaluateFixed + evaluateStep x s) is at most B"), "{step}");
        assert!(
            step.contains(
                "is at most B (begin + answerWord x w + memoCheckEntry x m' + stepCall x ceil(s / d) + step x s), each at the copy's gas table, and step when it is more"
            ),
            "{step}"
        );
        assert!(!step.contains("the amount of the run in steps"), "{step}");
        // The route settle, in each of its states: settle when settle with no
        // parent pool fits; else step when the memo has no record of the key,
        // and no send when it has one.
        assert!(
            step.contains(
                "and step when it is more. On the route step, it sizes and sends step. On the route settle, it sends settle when settle with no parent pool fits under the gas cap. When settle with no parent pool does not fit under the gas cap, it sends step in its place when the memo has no record of the key, and, when the copy's step is 0, prints before it sends step that the steps of the run are paid nothing; when the memo has a record of the key, it stops with an error and sends nothing."
            ),
            "{step}"
        );
        for sentence in [
            "When begin has run and firstStepFound() is true, it selects settle, whatever the number of steps.",
            "When begin has not run and the memo holds a record, it selects settle, whatever the number of steps.",
            "pays no gas for a step and selects settle. When the copy's step is above 0, it selects settle when A",
        ] {
            assert!(step.contains(sentence), "{sentence}: {step}");
        }
        assert!(!step.contains("it sends settle, whatever the number of steps"), "{step}");
        assert!(!step.contains("sends step only when settle with no parent pool does not fit"), "{step}");
        // Both commands name the payment lines that they print before a send
        // of settle, and the record that another call can write first.
        assert!(
            step.contains(
                "Before it sends step or settle, it prints the estimate of the call's gas, the units of the call, the gas those units pay at the copy's gas table, the payment from the step fund (and, on settle, from the forward fund of each named parent pool, or that the balance of that forward fund is not read) at pricePerGas and the fund's balance, and each cause that applies when those units pay for less gas than the estimate (STEPS.md section 13.12); no payment line stops the send."
            ),
            "{step}"
        );
        assert!(
            step.contains(
                "Before it sends settle when begin has not run and the memo has no record of the key, it prints that if another call writes a record of the key before the settling call runs, and the copy is still in the phase None when the call runs, the run is paid MemoHit and MemoCheck in place of the printed units of the run when begin has still not run, or when a first step call runs begin before the settling call and finds that record with m at most memoCheckMaxEntries."
            ),
            "{step}"
        );
        assert!(!step.contains("writes before the call runs"), "{step}");
        assert!(!step.contains("makes the run paid"), "{step}");
        assert!(!step.contains("the steps that are left"), "{step}");
        // rules step names the line on a step call that runs begin before a
        // first step call.
        assert!(
            step.contains(
                "Before it sends a first step call at an m at most memoCheckMaxEntries, it prints that the first step call is paid nothing when the memo has a record of the key at the time that the call runs. Before it sends a first step call, it prints that if a step call or a settling call runs before the call and ends the run, the call reverts and is paid nothing, and that otherwise, if another step call runs begin before the call, the call runs as a later step call, does not do the work of the first step call, and is paid no Begin, AnswerWords or MemoCheck. When m is at most memoCheckMaxEntries, that line also states that if the step call that ran begin found a record of the key, the call is paid nothing for the run, and if that earlier call did not find a record, the call is paid EvalSteps for the steps it runs, and StepCall when it ends the run or runs at least 1 step and at least stepCallMinSteps steps; when m is above memoCheckMaxEntries, it states instead that the call is paid EvalSteps for the steps it runs, and StepCall when it ends the run or runs at least 1 step and at least stepCallMinSteps steps. Before it sends a step call after the first, it prints that if a step call or a settling call runs before the call and ends the run, the call reverts and is paid nothing; that otherwise, another step call that runs before the call can leave fewer steps of the run; and that when the remaining steps are at most the size of the call, and the call does not run out of its gas limit, the call runs those steps, ends the run, and is paid EvalSteps for those steps and StepCall. Before it sends settle, whether or not begin has run, it prints that if a step call or a settling call runs before the settling call and ends the run, the settling call reverts and is paid nothing. Before it sends settle when begin has not run and the memo has no record of the key, it prints that if another call writes a record of the key before the settling call runs, and the copy is still in the phase None when the call runs, the run is paid MemoHit and MemoCheck in place of the printed units of the run when begin has still not run, or when a first step call runs begin before the settling call and finds that record with m at most memoCheckMaxEntries. Before it sends settle when begin has not run"
            ),
            "{step}"
        );
        assert!(
            step.contains(
                "finds that record with m at most memoCheckMaxEntries. Before it sends settle when begin has not run, and the memo has no record of the key or m is above memoCheckMaxEntries, it prints that a first step call that runs begin before the settling call runs makes the settling call paid nothing for the run, when the memo has no record of the key at the time that the first step call runs, or when m is above memoCheckMaxEntries, and the copy is still in the phase None at the time that the settling call runs. The settling call names"
            ),
            "{step}"
        );
        // Both commands name the line on a call that ends the run before a
        // settling call, whether or not begin has run.
        assert!(
            step.contains(
                "and is paid EvalSteps for those steps and StepCall. Before it sends settle, whether or not begin has run, it prints that if a step call or a settling call runs before the settling call and ends the run, the settling call reverts and is paid nothing. Before it sends settle when begin has not run"
            ),
            "{step}"
        );
        let settle = help("settle");
        assert!(
            settle.contains(
                "and the copy is still in the phase None at the time that the settling call runs. Whether or not begin has run, it prints, as the first line after the payment lines, that if a step call or a settling call runs before the settling call and ends the run, the settling call reverts and is paid nothing. The command simulates the call first"
            ),
            "{settle}"
        );
        assert!(!settle.contains("before those lines"), "{settle}");
        // An error answer that is not a call failure to the estimate of
        // settle with no parent pool: not known, in each command.
        assert!(
            step.contains(
                "when the memo has a record of the key, it stops with an error and sends nothing. When the node answers the estimate of settle with no parent pool with an error that is not a call failure (STEPS.md section 13.12), it is not known whether settle with no parent pool fits: the command stops with an error that gives the node's message, sends no step in the place of settle, and sends nothing. When the run is due,"
            ),
            "{step}"
        );
        assert!(
            settle.contains(
                "When settle with no parent pool does not fit, the command stops with an error and sends nothing. When the node answers the estimate of settle with no parent pool with an error that is not a call failure (STEPS.md section 13.12), it is not known whether settle with no parent pool fits: the command stops with an error that gives the node's message and sends nothing. Before it reads the memo,"
            ),
            "{settle}"
        );
        // Both commands, and --pools of rules step and --no-parent of rules
        // settle, name the forward window of a parent pool that the settling
        // call does not name, when the settling call ends the run.
        assert!(
            step.contains(
                "if the settling call ends the run and the copy is Final, each other parent pool can be ruled by the verdict only with a forward call (rules forward sends one), in its forward window (before its ruleBy). When, because of the gas cap, the settling call leaves out a parent pool whose forward window is open, the command prints each such pool, and after those pools it prints that if the settling call ends the run, any parent pool the settling call does not name is ruled only when a forward call on that pool is mined in that pool's forward window (before its ruleBy), and without such a forward call that pool is not ruled by the verdict."
            ),
            "{step}"
        );
        assert!(
            settle.contains(
                "if the settling call ends the run and the copy is Final, each pool it prints can be ruled by the verdict only with a forward call (rules forward sends one), in its forward window (before its ruleBy). After those pools, and with --no-parent when the run does not end Undecided, it prints that if the settling call ends the run, any parent pool the settling call does not name is ruled only when a forward call on that pool is mined in that pool's forward window (before its ruleBy), and without such a forward call that pool is not ruled by the verdict. When settle"
            ),
            "{settle}"
        );
        assert!(
            step.contains(
                "that fit under the gas cap; if the settling call ends the run and the copy is Final, each other one can be ruled by the verdict only with a forward call (rules forward sends one), in its forward window (before its ruleBy)"
            ),
            "{step}"
        );
        assert!(
            settle.contains(
                "Name no parent pool. If the settling call ends the run and the copy is Final, each parent pool can be ruled by the verdict only with a forward call (rules forward sends one), in its forward window (before its ruleBy)"
            ),
            "{settle}"
        );
        for text in [&step, &settle] {
            assert!(!text.contains("that is mined in the forward window"), "{text}");
            assert!(!text.contains("rule by"), "{text}");
            assert!(!text.contains("After those other parent pools"), "{text}");
            assert!(!text.contains("rules forward then rules each parent pool"), "{text}");
            assert!(!text.contains("window is open because of the gas cap"), "{text}");
        }
        assert!(settle.contains("names the first parent pools that fit"), "{settle}");
        assert!(
            settle.contains(
                "Before it sends settle, it prints the estimate of the call's gas, the units of the call, the gas those units pay at the copy's gas table, the payment from the forward fund of each named parent pool (or that the balance of that forward fund is not read) and from the step fund at pricePerGas and the fund's balance, and each cause that applies when those units pay for less gas than the estimate (STEPS.md section 13.12); no payment line stops the send."
            ),
            "{settle}"
        );
        assert!(
            settle.contains(
                "no payment line stops the send. When begin has not run and the memo has no record of the key, it also prints that if another call writes a record of the key before the settling call runs, and the copy is still in the phase None when the call runs, the run is paid MemoHit and MemoCheck in place of the printed units of the run when begin has still not run, or when a first step call runs begin before the settling call and finds that record with m at most memoCheckMaxEntries. When begin has not run, and the memo has no record of the key or m is above memoCheckMaxEntries, it also prints that a first step call that runs begin before the settling call runs makes the settling call paid nothing for the run, when the memo has no record of the key at the time that the first step call runs, or when m is above memoCheckMaxEntries, and the copy is still in the phase None at the time that the settling call runs. Whether or not begin has run, it prints, as the first line after the payment lines"
            ),
            "{settle}"
        );
    }

    #[test]
    fn the_flags_are_consistent() {
        Cli::command().debug_assert();
    }

    #[test]
    fn the_not_a_copy_line_gives_the_reason() {
        let inst = Address::with_last_byte(0xc0);
        let factory = Address::with_last_byte(0xfa);
        let t = not_a_copy_text(inst, factory, tj::NotFound::NoFactory);
        assert!(t.contains("no contract is at the address") && t.ends_with("it is read as a BundleJudgeV3"), "{t}");
        let t = not_a_copy_text(inst, factory, tj::NotFound::NoImplementation);
        assert!(t.contains("implementation()") && t.ends_with("it is read as a BundleJudgeV3"), "{t}");
        let t = not_a_copy_text(inst, factory, tj::NotFound::NotACopy);
        assert!(t.contains("CREATE2") && t.ends_with("it is read as a BundleJudgeV3"), "{t}");
    }

    #[test]
    fn the_read_payment_line_names_the_counter_units_outside_the_mode_listed() {
        let pay = U256::from(7u8);
        // Outside the mode Listed, a paid call: ClassWordTouched and
        // ClassWordFirst are named as not in the figure.
        let t = read_payment_text(false, true, pay);
        assert!(t.starts_with("payment from the step fund for this size: 7 for the parts read"), "{t}");
        assert!(t.contains(": 7 for the parts read and the fixed gas of a read call;"), "{t}");
        assert!(t.contains("ClassWordTouched and ClassWordFirst") && t.contains("does not include"), "{t}");
        // Outside the mode Listed, a call paid no ReadCall: only
        // ClassWordFirst, which it is paid all the same.
        let t = read_payment_text(false, false, pay);
        assert!(t.contains(": 7 for the parts read;") && t.contains("ClassWordFirst"), "{t}");
        assert!(!t.contains("ClassWordTouched"), "{t}");
        assert!(t.contains("can be paid more"), "{t}");
        // In the mode Listed: no counter unit, and the figure is the whole
        // payment when no part ends the run.
        for paid_call in [true, false] {
            let t = read_payment_text(true, paid_call, pay);
            assert!(!t.contains("ClassWord") && !t.contains("counter"), "{t}");
            assert!(t.contains("whole payment of the call"), "{t}");
        }
    }

    #[test]
    fn the_parent_pool_line_of_rules_status_names_the_forward_window() {
        let pool = abi::Pool {
            judge: Address::with_last_byte(0xc0),
            lock: 50,
            outcome: 0,
            yesOnly: Address::ZERO,
            ruleBy: 200,
            noOnly: Address::ZERO,
            yes: 0,
            no: 0,
            judgeFee: 0,
            stakeMin: 0,
            remaining: 0,
            basis: 0,
            space: B256::ZERO,
            rules: B256::ZERO,
            content: B256::repeat_byte(7),
        };
        let pp = pools::ParentPool {
            pools: Address::with_last_byte(0x90),
            id: U256::from(1u8),
            pool,
            open: true,
            balance: U256::ZERO,
        };
        let t = parent_pool_status_line(&pp);
        assert!(t.ends_with(", lock 50, rule by 200, forward window open"), "{t}");
        let t = parent_pool_status_line(&pools::ParentPool { open: false, ..pp });
        assert!(t.ends_with("forward window closed"), "{t}");
    }

    #[test]
    fn the_unpaid_read_call_line_names_the_end_of_the_run() {
        let t = read_call_unpaid_text(688);
        assert!(t.contains("at the size that the search gives"), "{t}");
        assert!(t.contains("fewer than readCallMinParts (688) parts and does not read the last part"), "{t}");
        assert!(t.ends_with("paid no ReadCall and no ClassWordTouched unless a part ends the run"), "{t}");
    }

    #[test]
    fn the_size_search_prints_a_refused_size_with_its_size_and_the_message() {
        let m = "server returned an error response: error code -32000: gas limit too high";
        // The standard-error line when a smaller size fits.
        assert_eq!(
            refused_text(&chunk_text("readParts", 32, 5), m),
            format!("readParts of 32 parts from index 5 does not pass: the node refused its estimate: {m}")
        );
        assert_eq!(
            refused_text(&step_text(64), m),
            format!("step(64) does not pass: the node refused its estimate: {m}")
        );
        // The reason when the node refused the estimate of the smallest size.
        let why = fails_why(None, None, Some(m.to_string()), 1000);
        assert_eq!(why, format!("the node refused the estimate of the smallest transaction: {m}"));
        assert_eq!(
            fails_text(&chunk_text("publishParts", 1, 0), &why, None),
            format!(
                "publishParts of 1 part from index 0 does not pass: the node refused the estimate of the smallest transaction: {m}"
            )
        );
        assert_eq!(
            fails_text(&step_text(1), &why, None),
            format!("step(1) does not pass: the node refused the estimate of the smallest transaction: {m}")
        );
        // The call of the smallest size fails: the error in its revert data,
        // or, with no revert data, the node's message.
        for (revert, why) in
            [(vec![0x12, 0x34], "0x1234".to_string()), (vec![], format!("no revert data; the node's message: {m}"))]
        {
            let failure = chain::CallFailure { revert: revert.into(), message: m.to_string() };
            assert_eq!(fails_why(Some(failure), None, None, 1000), why);
        }
        // The smallest size is above the gas cap, and the node refused the
        // estimate of a larger size: the error gives both.
        let why = fails_why(None, Some(1200), None, 1000);
        assert_eq!(why, "its estimate 1200 is more than the gas cap 1000");
        let also = refused_text(&chunk_text("readParts", 4, 5), m);
        assert_eq!(
            fails_text(&chunk_text("readParts", 1, 5), &why, Some(&also)),
            format!(
                "readParts of 1 part from index 5 does not pass: its estimate 1200 is more than the gas cap 1000; readParts of 4 parts from index 5 does not pass: the node refused its estimate: {m}"
            )
        );
        let also = refused_text(&step_text(2), m);
        assert_eq!(
            fails_text(&step_text(1), &why, Some(&also)),
            format!(
                "step(1) does not pass: its estimate 1200 is more than the gas cap 1000; step(2) does not pass: the node refused its estimate: {m}"
            )
        );
    }

    #[test]
    fn the_help_says_what_step_reads_before_a_send_and_what_address_compares() {
        let step = help("step");
        assert!(step.contains("it reads a new latest block and the run's progress at that block"), "{step}");
        assert!(
            step.contains("it reads the state of the instance at that block, takes the gas cap again at that block"),
            "{step}"
        );
        let address = help("address");
        assert!(
            address
                .contains("With --creation-code, the command stops with an error when the two addresses are not equal"),
            "{address}"
        );
    }

    #[test]
    fn the_help_says_when_step_estimates_a_smaller_size() {
        let step = help("step");
        assert!(
            step.contains("When the node returns an error for the estimate of a size, or an estimate above the gas cap, the command estimates a smaller size, down to one part or one step."),
            "{step}"
        );
        assert!(
            step.contains("When the node returns \"no such method\", or when the request gets no JSON-RPC answer, the command stops with an error."),
            "{step}"
        );
    }

    #[test]
    fn the_fund_commands_say_how_the_fund_pays() {
        let fund = help("fund");
        assert!(fund.contains("the instance still pays senders from its balance"), "{fund}");
        assert!(
            fund.contains(
                "A payment to a sender draws from the oldest balance first: it draws from the balance of the closed epoch first, and then from the balance of the active epoch."
            ),
            "{fund}"
        );
        assert!(
            fund.contains(
                "the deposit moves that share into the epoch of the deposit, at one share per unit. The instance transfers no tokens to the funder's wallet and emits no Withdrawn event."
            ),
            "{fund}"
        );
        assert!(fund.contains("The balance of the fund increases by exactly the amount."), "{fund}");
        assert!(
            fund.contains(
                "Payments to senders then draw from the moved share as part of the epoch of the new deposit, after the other funders of the closed epoch."
            ),
            "{fund}"
        );
        assert!(
            fund.contains("To withdraw the earlier share to the funder's wallet, run withdraw before the deposit."),
            "{fund}"
        );
        assert!(!fund.contains("deposit it again") && !fund.contains("back to the funder"), "{fund}");
        let withdraw = help("withdraw");
        assert!(withdraw.contains("active or closed"), "{withdraw}");
        assert!(
            withdraw.contains(
                "Payments to senders draw from the oldest balance first, so the share can decrease while the funder sends no transaction."
            ),
            "{withdraw}"
        );
        let status = help("status");
        assert!(
            status.contains(
                "Payments to senders draw from the oldest balance first, so this amount can decrease while the funder sends no transaction"
            ),
            "{status}"
        );
        for text in [&fund, &withdraw, &status] {
            assert!(!text.contains("frozen"), "{text}");
        }
    }

    /// The receipt line of a skipped forward, word for word, for each
    /// reason, from a log decoded as the receipt decodes it.
    #[test]
    fn a_skipped_forward_prints_the_pool_its_pools_contract_and_the_reason() {
        let pools = Address::with_last_byte(0x90);
        for (why, name) in [(0u8, "NotAParent"), (1, "RuleFailed"), (2, "NotFinal")] {
            let sent = ITallyJudge::ForwardSkipped { pools, id: U256::from(7u8), why };
            let e = ITallyJudge::ForwardSkipped::decode_log_data(&sent.encode_log_data()).unwrap();
            assert_eq!(skipped_line(&e), format!("skipped: pool 7 on {pools}, {name}"));
        }
    }

    #[test]
    fn the_fund_lines_name_every_token_of_the_fund() {
        let s = step_fund_line(U256::from(7u8));
        assert!(s.starts_with("step fund balance 7 (all the tokens of the step fund;"), "{s}");
        assert!(s.contains("the oldest balance first"), "{s}");
        let (pools, id) = (Address::repeat_byte(0x9a), U256::from(4u8));
        let f = forward_fund_line(pools, id, U256::from(9u8), U256::from(3u8));
        assert!(
            f.starts_with(&format!(
                "forward fund of pool 4 on {pools}: balance 9 (all the tokens of that forward fund;"
            )),
            "{f}"
        );
        assert!(
            f.contains(&format!("fund id {:#x}", parts::fund_id(pools, id))) && f.ends_with("a forward pays 3"),
            "{f}"
        );
        let me = Address::repeat_byte(0x11);
        let e = earlier_share_line(me, U256::from(5u8));
        assert!(
            e.contains("is 5: when that share is in a closed epoch, or in the epoch that this deposit closes, this deposit moves it into the epoch of this deposit"),
            "{e}"
        );
        assert!(
            e.contains(&format!("the instance transfers no tokens to {me}"))
                && e.contains("increases by exactly the amount"),
            "{e}"
        );
        assert!(e.ends_with(&format!("to withdraw that share to {me}, run rules withdraw before the deposit")), "{e}");
        assert!(!e.contains("pays it back") && !e.contains("Withdrawn"), "{e}");
    }

    #[test]
    fn the_pools_of_the_parts_can_be_skipped() {
        let parts = help("parts");
        assert!(parts.contains("--no-pools"), "{parts}");
        assert!(parts.contains("on the standard error whether the pool is opened"), "{parts}");
        let status = help("status");
        assert!(status.contains("--no-pools") && status.contains("--parts"), "{status}");
        // --no-pools takes no value, and --parts does not go with it.
        assert!(Cli::try_parse_from(["rules", "status", "--rpc", "u", "--instance", "a", "--no-pools"]).is_ok());
        assert!(
            Cli::try_parse_from(["rules", "status", "--rpc", "u", "--instance", "a", "--no-pools", "--parts", "p"])
                .is_err()
        );
        assert!(Cli::try_parse_from(["rules", "parts", "--rpc", "u", "--instance", "a", "--no-pools"]).is_ok());
    }

    #[test]
    fn encode_names_only_bendtt_files() {
        let encode = help("encode");
        // Clap drops the last period of a one-paragraph help.
        assert!(encode.contains("BendTT files, read as one book, in this order"), "{encode}");
        assert!(encode.contains("The name of the entry definition"), "{encode}");
        assert!(!encode.contains("or one form file") && !encode.contains("for BendTT files"), "{encode}");
        // The form commands that read a form file keep their own words.
        let check = help("check");
        assert!(check.contains("or one form file"), "{check}");
    }

    #[test]
    fn the_gas_limit_flag_names_the_smaller_cap() {
        for name in ["store", "step", "forward", "claim", "fund", "withdraw"] {
            let text = help(name);
            assert!(
                text.contains("sizes its transaction to an estimate of at most this limit, or of at most the most gas of one transaction at the latest block when that is less."),
                "{name}: {text}"
            );
        }
    }

    #[test]
    fn the_fund_help_gives_the_condition_of_a_new_epoch() {
        let fund = help("fund");
        assert!(
            fund.contains("Add to the step fund, or with --pools and --pool to the forward fund of one pool"),
            "{fund}"
        );
        assert!(
            fund.contains(
                "The deposit opens a new epoch, and closes the active epoch, when the balance of the active epoch is 0 and the active epoch has shares, or when the share total of the active epoch is not equal to its balance and the share arithmetic of the deposit would pass 2^256 - 1."
            ),
            "{fund}"
        );
        assert!(
            fund.contains("The share total and the balance of an epoch stay equal until a payment to a sender comes out of that epoch."),
            "{fund}"
        );
        assert!(!fund.contains("When the balance gets to 0"), "{fund}");
        let withdraw = help("withdraw");
        assert!(withdraw.contains("or with --pools and --pool of a forward fund"), "{withdraw}");
    }

    #[test]
    fn a_step_that_ran_out_of_gas_is_sized_again_with_half_the_steps() {
        let hash = alloy::primitives::B256::repeat_byte(0xab);
        let out_of_gas = || anyhow::Error::from(tx::MinedRevert::new(hash, 900_000, 900_000, None));
        assert_eq!(halved_after(&out_of_gas(), 1_000), Some(500));
        assert_eq!(halved_after(&out_of_gas(), 125), Some(63));
        assert_eq!(halved_after(&out_of_gas(), 2), Some(1));
        // Down to one step: step(1) that runs out of gas ends the command.
        assert_eq!(halved_after(&out_of_gas(), 1), None);
        // A revert with gas left, and any other error, end the command.
        let gas_left = anyhow::Error::from(tx::MinedRevert::new(hash, 900_000, 40_000, None));
        assert_eq!(halved_after(&gas_left, 1_000), None);
        assert_eq!(halved_after(&anyhow!("the simulation reverts: NotAllRead"), 1_000), None);
        let line = halved_text(1_000, 500);
        assert!(line.contains("step(1000) ran out of gas") && line.contains("at most 500 steps"), "{line}");
        assert!(halved_text(2, 1).ends_with("with at most 1 step, and sent"));
        let step = help("step");
        assert!(step.contains("sizes the step again with at most n halved (rounded up), and sends it"), "{step}");
        assert!(step.contains("This repeats down to one step"), "{step}");
    }

    /// The three cases of the estimate of step(0) (STEPS.md section 13.12,
    /// the route of the run).
    #[test]
    fn the_estimate_of_step_0() {
        use chain::EstimateAnswer as E;
        let copy = Address::repeat_byte(0xc0);
        let from = Address::repeat_byte(0xaa);
        // It fits: step(0) is sent with that estimate.
        assert_eq!(zero_step(&E::Gas(900_000), Some(from), copy, 1_000_000, 7), ZeroStep::Send(900_000));
        assert_eq!(zero_step(&E::Gas(1_000_000), None, copy, 1_000_000, 7), ZeroStep::Send(1_000_000));
        // Above the gas cap, or out of gas: no stepped route for that
        // address, or none for the node's default sender; nothing is sent.
        let stops = [
            zero_step(&E::Gas(1_000_001), Some(from), copy, 1_000_000, 7),
            zero_step(&E::OutOfGas("out of gas".into()), Some(from), copy, 1_000_000, 7),
        ];
        for z in stops {
            let ZeroStep::Stop { lines, error } = z else { panic!("{z:?}") };
            let all = lines.join("\n");
            assert!(all.contains(&format!("the sender address of the estimate: {from}")), "{all}");
            assert!(
                all.contains(&format!("has no stepped route for the address {from} at the gas cap 1000000 at block 7"))
            );
            assert!(all.contains("the token balance of the sender and the balance of the step fund"));
            assert!(all.contains("rules settle sends settle"));
            assert!(error.contains("nothing is sent"));
        }
        let ZeroStep::Stop { lines, .. } = zero_step(&E::Gas(2_000_000), None, copy, 1_000_000, 7) else { panic!() };
        let all = lines.join("\n");
        assert!(all.contains("is 2000000, more than the gas cap 1000000"), "{all}");
        assert!(all.contains("the estimate named no sender address"), "{all}");
        assert!(all.contains("from the node's default sender does not fit under the gas cap 1000000 at block 7"));
        assert!(!all.contains("has no stepped route for the address"));
        // Another revert, another error, no answer: that revert, the node's
        // message, or no answer; no statement on the stepped route.
        let others = [
            (E::Failed { revert: Bytes::new(), message: "invalid opcode".into() }, "no revert data"),
            (E::Failed { revert: Bytes::from(vec![0x12, 0x34]), message: "execution reverted".into() }, "0x1234"),
            (E::Error("header not found".into()), "with an error: header not found"),
            (E::NoAnswer("connection refused".into()), "the node gave no answer"),
        ];
        for (answer, want) in others {
            let ZeroStep::Stop { lines, error } = zero_step(&answer, Some(from), copy, 1_000_000, 7) else { panic!() };
            let all = lines.join("\n");
            assert!(all.contains(want), "{all}");
            assert!(!all.contains("stepped route") && !error.contains("stepped route"), "{all}");
            assert!(error.contains("nothing is sent"));
        }
        let line = memo_record_line(B256::repeat_byte(0x11), 7);
        assert!(line.contains("is paid nothing when the memo has a record of the key"), "{line}");
        assert!(line.contains("at the time that the call runs") && line.contains("at block 7"), "{line}");
        let step = help("step");
        assert!(step.contains("it estimates step(0) at the block of the state"), "{step}");
    }

    /// The three cases of the estimate of the read call that freezes the
    /// tally (STEPS.md section 13.11, the counter words and the read call
    /// that freezes the tally).
    #[test]
    fn the_estimate_of_the_read_call_that_freezes_the_tally() {
        use chain::EstimateAnswer as E;
        let copy = Address::repeat_byte(0xc0);
        let from = Address::repeat_byte(0xaa);
        // It fits: the read call is sent with that estimate.
        assert_eq!(freeze_fit(&E::Gas(900_000), Some(from), copy, 1_000_000, 7), FreezeFit::Send(900_000));
        assert_eq!(freeze_fit(&E::Gas(1_000_000), None, copy, 1_000_000, 7), FreezeFit::Send(1_000_000));
        // Above the gas cap, or out of gas: the copy cannot freeze its tally
        // for that address; no read call with the tail 0 is sent.
        let stops = [
            freeze_fit(&E::Gas(1_000_001), Some(from), copy, 1_000_000, 7),
            freeze_fit(&E::OutOfGas("out of gas".into()), Some(from), copy, 1_000_000, 7),
        ];
        for z in stops {
            let FreezeFit::Stop { lines, error } = z else { panic!("{z:?}") };
            let all = lines.join("\n");
            assert!(
                all.contains(&format!(
                    "the copy at {copy} cannot freeze its tally for the address {from} at the gas cap 1000000 at block 7"
                )),
                "{all}"
            );
            assert!(error.contains("no read call with the tail 0 is sent"), "{error}");
        }
        let FreezeFit::Stop { lines, .. } = freeze_fit(&E::Gas(2_000_000), None, copy, 1_000_000, 7) else { panic!() };
        let all = lines.join("\n");
        assert!(all.contains("is 2000000, more than the gas cap 1000000"), "{all}");
        assert!(all.contains("the estimate named no sender address"), "{all}");
        assert!(
            all.contains("cannot freeze its tally for the node's default sender at the gas cap 1000000 at block 7")
        );
        // Another revert, another error, no answer: that revert, the node's
        // message, or no answer; neither statement.
        let others = [
            (E::Failed { revert: Bytes::new(), message: "invalid opcode".into() }, "no revert data"),
            (E::Failed { revert: Bytes::from(vec![0x12, 0x34]), message: "execution reverted".into() }, "0x1234"),
            (E::Error("header not found".into()), "with an error: header not found"),
            (E::NoAnswer("connection refused".into()), "the node gave no answer"),
        ];
        for (answer, want) in others {
            let FreezeFit::Stop { lines, error } = freeze_fit(&answer, Some(from), copy, 1_000_000, 7) else {
                panic!()
            };
            let all = lines.join("\n");
            assert!(all.contains(want), "{all}");
            assert!(all.contains("this states neither that the copy can freeze its tally nor that it cannot"), "{all}");
            assert!(!all.contains("cannot freeze its tally for"), "{all}");
            assert!(error.contains("nothing is sent"));
        }
    }

    #[test]
    fn the_store_cap_flag_names_the_no_revert_data_case() {
        let store = help("store");
        assert!(store.contains("When the simulation of a store gives no revert data"), "{store}");
    }

    /// The (method, to, selector) of each `eth_call` and `eth_estimateGas`
    /// that a stand-in node of [`copy_world`] answered, in order.
    type Calls = std::sync::Arc<std::sync::Mutex<Vec<(String, Option<Address>, [u8; 4])>>>;

    /// A stand-in node of [`copy_world`], with the addresses in it.
    struct CopyWorld {
        node: mock::Node,
        factory: Address,
        copy: Address,
        token: Address,
        memo: Address,
        calls: Calls,
        /// The `maxSteps` and the block argument of each `eth_estimateGas`
        /// of `step` to the copy that [`Stage::step_estimate`] answered, in
        /// order.
        step_estimates: StepEstimates,
    }

    /// The (`maxSteps`, block argument) of each estimate of `step`.
    type StepEstimates = std::sync::Arc<std::sync::Mutex<Vec<(u64, Option<String>)>>>;

    /// What the stand-in node of [`copy_world_at`] gives for the run of the
    /// copy: `progress().frozen`, `progress().run`, `firstStepFound()`, and
    /// whether the memo's `recordOf` of any key is a record.
    /// `cursor_at_head`: `progress().publishCursor` is the copy's partsHead
    /// with no part published, so the parts read from the logs are the
    /// published prefix, empty. `step_estimate`: the answer to an
    /// `eth_estimateGas` of `step(maxSteps)` to the copy, from `maxSteps`;
    /// without it, every estimate is 50,000. `allowance`: the token's
    /// allowance of the sender to the copy. `forward_unread`: the node
    /// answers each read of `forwardBalance` on the copy with an error.
    /// `settle_estimate`: the answer to an `eth_estimateGas` of
    /// `settle(parents)` to the copy, from the number of parent pools;
    /// without it, every estimate is 50,000. `stored_run`: the entry and the
    /// run labels of the rule set are those of [`even_form`], and the form
    /// store of the evaluator holds its groups, so that the reference
    /// evaluator runs `Nat.even 0`, whose result True is the first verdict
    /// label; without it, no form store answers. With `second_send`, the
    /// first transaction is mined and runs out of gas, and `second_send`
    /// gives the node's answer to each later send.
    #[derive(Clone, Copy, Default)]
    struct Stage {
        frozen: bool,
        run: u8,
        first_step_found: bool,
        recorded: bool,
        cursor_at_head: bool,
        step_estimate: Option<fn(u64) -> mock::Reply>,
        allowance: u32,
        forward_unread: bool,
        settle_estimate: Option<fn(usize) -> mock::Reply>,
        stored_run: bool,
        second_send: Option<fn() -> mock::Reply>,
    }

    /// A stand-in node with a tally factory, its implementation, one copy
    /// of a rule set of the mode Sorted, the evaluator, the memo and the
    /// token of the copy. The rule set pins the keccak256 of the code
    /// `[0x60, 0x00]`. The code at the evaluator is `before` until the node
    /// takes its first transaction, and `after` from then on. The latest
    /// block is 11. The token gives the sender a balance of 1000 and an
    /// allowance of 0 to the copy, so approve is due before a deposit
    /// (another allowance with [`Stage::allowance`]).
    fn copy_world(before: Vec<u8>, after: Vec<u8>) -> CopyWorld {
        copy_world_at(before, after, Stage::default())
    }

    /// The stand-in node of [`copy_world`], with the run of the copy and
    /// the memo's record that `stage` gives.
    fn copy_world_at(before: Vec<u8>, after: Vec<u8>, stage: Stage) -> CopyWorld {
        use alloy::primitives::keccak256;
        use alloy::sol_types::SolValue;
        use mock::{call_of, hex, quantity};
        use sender::abi::{IFormEvaluator, ITallyFactory, IVerdictMemo, Record, TallyProgress};
        use std::sync::atomic::{AtomicBool, Ordering};
        use std::sync::{Arc, Mutex};
        let label = |s: &str| form::keccak256(s.as_bytes());
        // The run of the stored form gives True, so the copy ends Final.
        let yes = label(if stage.stored_run { "True" } else { "Yes" });
        let verdicts = vec![yes, label("No"), label("Void"), label("Open")];
        let verdict_labels = vec![yes, label("No"), label("Void")];
        let outcome_of = vec![1u8, 2, 3];
        let (stored, entry_key, run_labels) = if stage.stored_run {
            even_form()
        } else {
            (Stored::new(), label("entry"), eval::RunLabels::of_labels(b"Cell", b"End", b"Record", b"Zero", b"Succ"))
        };
        // The address of the code of each stored group, by its place.
        let group_at = |i: usize| Address::left_padding_from(&(0x0100_0000 + i as u32).to_be_bytes());
        let rs = ::tally::RuleSet {
            mode: ::tally::Mode::Sorted,
            keep_kind: true,
            keep_qualifier: true,
            reading_of: ::tally::reading_of(&verdicts, &verdict_labels, &outcome_of, &label("Open")),
            lists: ::tally::LabelLists {
                kinds: vec![label("Red"), label("Green")],
                qualifiers: vec![label("Light")],
                verdicts,
            },
            maps: ::tally::Maps {
                kind_words: vec![label("Red"), label("Green")],
                qualifier_words: vec![label("Light")],
                verdict_labels,
                outcome_of,
                unruled_label: label("Open"),
            },
            evaluator: [0xe0; 20],
            evaluator_code_hash: keccak256([0x60u8, 0x00]).0,
            declaration: label("declaration"),
            entry_key,
            counts_key: [0; 32],
            cap: ::tally::U256::ZERO,
            run_labels,
        };
        let factory = Address::with_last_byte(0xfa);
        let store = Address::with_last_byte(0x57);
        let implementation = Address::with_last_byte(0x1a);
        let evaluator = Address::from(rs.evaluator);
        let memo = Address::with_last_byte(0x3e);
        let token = Address::with_last_byte(0x70);
        let rs_code = rs.code().expect("the code of the rule set");
        let rs_address = Address::from(::tally::rule_set_address(&factory.into_array(), &rs_code));
        let args = ::tally::Args {
            rule_set: rs_address.into_array(),
            content: [7; 32],
            parts_head: [9; 32],
            argument: ::tally::U256::ZERO,
            id_width: 1,
            price_per_gas: ::tally::U256::ZERO,
            gas: ::tally::GasTable::default(),
        };
        let args_bytes = ::tally::args_bytes(&args);
        let code = ::tally::copy_code(&implementation.into_array(), &args_bytes);
        let copy =
            Address::from(::tally::copy_address(&factory.into_array(), &implementation.into_array(), &args_bytes));
        let progress = TallyProgress {
            published: U256::ZERO,
            publishCursor: if stage.cursor_at_head { B256::from(args.parts_head) } else { B256::ZERO },
            read: U256::ZERO,
            readCursor: B256::ZERO,
            frozen: stage.frozen,
            m: U256::ZERO,
            route: 0,
            run: stage.run,
            steps: U256::ZERO,
            cause: 0,
            causeIndex: U256::ZERO,
        };
        let taken = Arc::new(AtomicBool::new(false));
        let calls: Calls = Arc::new(Mutex::new(Vec::new()));
        let seen = calls.clone();
        let step_estimates: StepEstimates = Arc::new(Mutex::new(Vec::new()));
        let estimated = step_estimates.clone();
        let node = mock::Node::start(move |method, params| match method {
            "eth_chainId" => Ok(quantity(1)),
            "eth_blockNumber" | "eth_getTransactionCount" => Ok(quantity(11)),
            "eth_gasPrice" | "eth_maxPriorityFeePerGas" => Ok(quantity(1)),
            // The latest block, for Chain::head. Another block is not known,
            // as at the node of the tests of tx.rs.
            "eth_getBlockByNumber" if params.first().and_then(|p| p.as_str()) == Some("latest") => {
                Ok(mock::block(chain::Head { number: 11, timestamp: 1_000, gas_limit: 30_000_000 }))
            }
            "eth_getLogs" => Ok(serde_json::json!([])),
            "eth_getCode" => {
                let at = params.first().and_then(mock::address);
                Ok(hex(&match at {
                    Some(a) if a == copy => code.clone(),
                    Some(a) if a == rs_address => rs_code.clone(),
                    Some(a) if a == evaluator && taken.load(Ordering::SeqCst) => after.clone(),
                    Some(a) if a == evaluator => before.clone(),
                    Some(a) if a == factory || a == memo || a == implementation || a == token => vec![0x00],
                    Some(a) => {
                        let group = stored.groups().iter().enumerate().find(|(i, _)| group_at(*i) == a);
                        group.map_or(vec![], |(_, g)| [&[0x00][..], g.bytes()].concat())
                    }
                    None => vec![],
                }))
            }
            "eth_call" | "eth_estimateGas" => {
                let (to, input) = call_of(params);
                let selector: [u8; 4] = input[..4].try_into().expect("a selector");
                seen.lock().unwrap().push((method.to_string(), to, selector));
                if method == "eth_estimateGas" {
                    if let Some(answer) = stage.step_estimate
                        && to == Some(copy)
                        && selector == IBundleJudgeV3::stepCall::SELECTOR
                    {
                        let size = U256::from_be_slice(&input[4..36]).to::<u64>();
                        let block = params.get(1).and_then(|b| b.as_str()).map(str::to_string);
                        estimated.lock().unwrap().push((size, block));
                        return answer(size);
                    }
                    if let Some(answer) = stage.settle_estimate
                        && to == Some(copy)
                        && selector == ITallyJudge::settleCall::SELECTOR
                    {
                        let call = ITallyJudge::settleCall::abi_decode(&input).expect("a settle call");
                        return answer(call.parents.len());
                    }
                    return Ok(quantity(50_000));
                }
                let out = match (to, selector) {
                    (Some(a), s) if a == factory && s == ITallyFactory::implementationCall::SELECTOR => {
                        implementation.abi_encode()
                    }
                    (Some(a), s) if a == factory && s == ITallyFactory::addressOfCall::SELECTOR => copy.abi_encode(),
                    (Some(a), s) if a == factory && s == ITallyFactory::isRuleSetCall::SELECTOR => true.abi_encode(),
                    (Some(a), s) if a == factory && s == ITallyFactory::memoOfCall::SELECTOR => memo.abi_encode(),
                    (Some(a), s) if a == copy && s == ITallyJudge::argsHashCall::SELECTOR => {
                        alloy::primitives::keccak256(&args_bytes).abi_encode()
                    }
                    (Some(a), s) if a == copy && s == ITallyJudge::memoCall::SELECTOR => memo.abi_encode(),
                    (Some(a), s) if a == copy && s == ITallyJudge::progressCall::SELECTOR => progress.abi_encode(),
                    (Some(a), s) if a == copy && s == ITallyJudge::firstStepFoundCall::SELECTOR => {
                        stage.first_step_found.abi_encode()
                    }
                    (Some(a), s) if a == copy && s == IBundleJudgeV3::tokenCall::SELECTOR => token.abi_encode(),
                    // The counters of the rule set: 2 kinds x 1 qualifier x
                    // 4 verdicts, each 0.
                    (Some(a), s) if a == copy && s == ITallyJudge::tallyCall::SELECTOR => {
                        (vec![0u64; 8],).abi_encode_params()
                    }
                    (Some(a), s)
                        if a == copy && s == IBundleJudgeV3::forwardBalanceCall::SELECTOR && stage.forward_unread =>
                    {
                        return Err((-32000, "header not found".to_string(), None));
                    }
                    (Some(a), _) if a == copy => U256::ZERO.abi_encode(),
                    (Some(a), s)
                        if a == evaluator && s == IFormEvaluator::formStoreCall::SELECTOR && stage.stored_run =>
                    {
                        store.abi_encode()
                    }
                    // codeOf(key): the address of the code of the group that
                    // has the key, and the place of the key in that group.
                    (Some(a), s) if a == store && s == IFormStore::codeOfCall::SELECTOR => {
                        let at = stored.groups().iter().enumerate().find_map(|(i, g)| {
                            let place = g.keys().iter().position(|k| k[..] == input[4..36])?;
                            Some((group_at(i), place as u32))
                        });
                        at.unwrap_or((Address::ZERO, 0)).abi_encode_params()
                    }
                    (Some(a), s) if a == memo && s == IVerdictMemo::recordOfCall::SELECTOR => {
                        Record { recorded: stage.recorded, status: 0, result: B256::ZERO, steps: U256::ZERO }
                            .abi_encode()
                    }
                    (Some(a), s) if a == token && s == IERC20::balanceOfCall::SELECTOR => {
                        U256::from(1_000u32).abi_encode()
                    }
                    (Some(a), s) if a == token && s == IERC20::allowanceCall::SELECTOR => {
                        U256::from(stage.allowance).abi_encode()
                    }
                    (Some(a), s) if a == token && s == IERC20::approveCall::SELECTOR => true.abi_encode(),
                    _ => return Err((3, "execution reverted".to_string(), Some("0x".to_string()))),
                };
                Ok(hex(&out))
            }
            "eth_sendRawTransaction" => match stage.second_send {
                Some(answer) if taken.load(Ordering::SeqCst) => answer(),
                _ => {
                    taken.store(true, Ordering::SeqCst);
                    Ok(hex(&[0xab; 32]))
                }
            },
            "eth_getTransactionReceipt" => Ok(serde_json::json!({
                "type": "0x2",
                "status": if stage.second_send.is_some() { "0x0" } else { "0x1" },
                "cumulativeGasUsed": quantity(40_000),
                "logs": [],
                "logsBloom": hex(&[0u8; 256]),
                "transactionHash": hex(&[0xab; 32]),
                "transactionIndex": "0x0",
                "blockHash": hex(&[0xcd; 32]),
                "blockNumber": "0xb",
                "gasUsed": quantity(if stage.second_send.is_some() { 30_000_000 } else { 40_000 }),
                "effectiveGasPrice": "0x1",
                "from": hex(&[0x11; 20]),
                "to": hex(&[0x22; 20]),
                "contractAddress": null,
            })),
            m => Err(mock::no_method(m)),
        });
        CopyWorld { node, factory, copy, token, memo, calls, step_estimates }
    }

    #[test]
    fn withdraw_on_a_copy_whose_evaluator_code_differs_simulates_and_fund_stops_at_check_5() {
        // The code at the evaluator is not the code of the rule set's
        // evaluatorCodeHash, so check 5 of STEPS.md section 13.11 fails at
        // this copy, and checks 1 to 4 pass.
        let w = copy_world(vec![0x60, 0x01], vec![0x60, 0x01]);
        let (factory, copy) = (w.factory.to_string(), w.copy.to_string());
        let me = "0x00000000000000000000000000000000000000d0";
        // rules withdraw makes checks 1 to 4 only: it goes on to the
        // simulation and the estimate of withdraw.
        let Command::Withdraw(a) = Cli::try_parse_from([
            "rules",
            "withdraw",
            "--rpc",
            w.node.url.as_str(),
            "--instance",
            copy.as_str(),
            "--tally-factory",
            factory.as_str(),
            "--from",
            me,
        ])
        .unwrap()
        .command
        else {
            unreachable!("the command is withdraw")
        };
        chain::block_on(withdraw(a)).unwrap();
        let withdrawn = IBundleJudgeV3::withdrawCall::SELECTOR;
        let estimates: Vec<_> =
            w.calls.lock().unwrap().iter().filter(|(m, _, _)| m == "eth_estimateGas").cloned().collect();
        assert_eq!(estimates, vec![("eth_estimateGas".to_string(), Some(w.copy), withdrawn)]);
        // rules fund reads the copy with all the checks: it stops with the
        // error of check 5, before any call to the token and any estimate.
        let before = w.calls.lock().unwrap().len();
        let Command::Fund(a) = Cli::try_parse_from([
            "rules",
            "fund",
            "--rpc",
            w.node.url.as_str(),
            "--instance",
            copy.as_str(),
            "--amount",
            "5",
            "--tally-factory",
            factory.as_str(),
            "--from",
            me,
        ])
        .unwrap()
        .command
        else {
            unreachable!("the command is fund")
        };
        let e = chain::block_on(fund(a)).unwrap_err().to_string();
        assert!(e.contains("WrongEvaluatorCode"), "{e}");
        let calls = w.calls.lock().unwrap();
        assert!(calls[before..].iter().all(|(m, to, _)| m == "eth_call" && *to != Some(w.token)), "{calls:?}");
        drop(calls);
        assert!(!w.node.methods().iter().any(|m| m == "eth_sendRawTransaction"));
    }

    #[test]
    fn fund_reads_the_copy_again_with_its_checks_after_approve_and_before_the_deposit() {
        let key = alloy::signers::local::PrivateKeySigner::from_bytes(&B256::repeat_byte(0x42)).unwrap();
        let me = key.address();
        // The code at the evaluator stays the code of the rule set's hash,
        // or changes when the node takes approve.
        for changed in [false, true] {
            let after = if changed { vec![0x60, 0x01] } else { vec![0x60, 0x00] };
            let w = copy_world(vec![0x60, 0x00], after);
            let s = Sending { send: true, key: Some(key.clone()), ..Sending::default() };
            let out = chain::block_on(async {
                let chain = chain::connect(&w.node.url).await?;
                // The command reads the copy at block 10 with its checks.
                let head = chain::Head { number: 10, timestamp: 1_000, gas_limit: 30_000_000 };
                let c =
                    tj::read_copy(&chain, w.factory, w.copy, BlockId::number(head.number), tj::Found::Address).await?;
                tally_fund(&chain, &s, &c, me, U256::from(5u8), None, head, &mut Vec::<u8>::new()).await
            });
            let sends = w.node.methods().iter().filter(|m| *m == "eth_sendRawTransaction").count();
            // After approve is sent, the copy is read again at the latest
            // block, 11, with the code check of the evaluator (check 5).
            let blocks = w.node.blocks();
            assert!(blocks.iter().any(|(m, b)| m == "eth_getCode" && b.as_deref() == Some("0xb")), "{blocks:?}");
            let deposits = w
                .calls
                .lock()
                .unwrap()
                .iter()
                .filter(|(_, to, s)| *to == Some(w.copy) && *s == IBundleJudgeV3::fundCall::SELECTOR)
                .count();
            if changed {
                // Check 5 fails at the second read: approve is sent, and
                // the deposit is neither simulated nor sent.
                let e = out.unwrap_err().to_string();
                assert!(e.contains("WrongEvaluatorCode"), "{e}");
                assert_eq!((sends, deposits), (1, 0));
            } else {
                out.unwrap();
                assert_eq!(sends, 2);
                assert!(deposits > 0);
            }
        }
    }

    /// The lines on the size of the first step call (STEPS.md section 13.11)
    /// of the copy of [`copy_world`]: its rule set has 2 kinds and 1
    /// qualifier, and its readingOf is [4, 1, 2, 3], so it reads the verdict
    /// places 0 to 3 (None as the unruled label "Open", place 3; Yes, No and
    /// Void as places 0, 1 and 2), and C_r is 2 x 1 x 4 = 8.
    #[test]
    fn the_size_of_the_first_step_call_of_a_copy_is_stated_and_refuses_nothing() {
        let w = copy_world(vec![0x60, 0x00], vec![0x60, 0x00]);
        let mut c = chain::block_on(async {
            let chain = chain::connect(&w.node.url).await?;
            tj::read_copy(&chain, w.factory, w.copy, BlockId::number(11), tj::Found::Address).await
        })
        .unwrap();
        c.args.gas = ::tally::GasTable {
            begin: 361_000,
            answer_word: 22_100,
            step_call: 192_695,
            memo_check_entry: 1_000,
            memo_check_max_entries: 9,
            ..Default::default()
        };
        // Before the freeze, without the parts: w_max 8 and m' 9, F_1 =
        // 361,000 + 22,100 x 8 + 192,695 + 1,000 x 9 = 739,495.
        let lines = first_step_lines(&c, None, None, 30_000_000).join("\n");
        assert!(lines.contains("w_max of the copy: 8 words") && lines.contains("without the parts"), "{lines}");
        assert!(lines.contains("(C_r 8, without the parts"), "{lines}");
        assert!(lines.contains("F_1 = 739495 gas"), "{lines}");
        assert!(lines.contains("F_1 is not a bound on the gas of the first step call"), "{lines}");
        assert!(!lines.contains("more than the gas cap"), "{lines}");
        // With 2 parts: w_max 2, F_1 606,895, above a gas cap of 600,000.
        let lines = first_step_lines(&c, None, Some(2), 600_000).join("\n");
        assert!(lines.contains("w_max of the copy: 2 words") && lines.contains("2 parts"), "{lines}");
        assert!(lines.contains("F_1 = 606895 gas"), "{lines}");
        assert!(
            lines.contains("F_1 is more than the gas cap 600000: a first step call with w_max 2 words can fail to fit"),
            "{lines}"
        );
        assert!(lines.contains("refuses nothing because of F_1"), "{lines}");
        // Once frozen: the tally's w (3) and m' of m: m 5 is at most 9, so
        // F_1 = 361,000 + 66,300 + 192,695 + 5,000 = 624,995; m 10 is
        // above 9, so m' is 0 and F_1 is 619,995.
        c.progress.frozen = true;
        c.progress.m = U256::from(5u8);
        let lines = first_step_lines(&c, Some(3), Some(8), 600_000).join("\n");
        assert!(lines.contains("F_1 = 624995 gas") && lines.contains("x 5 entries"), "{lines}");
        assert!(lines.contains("the first step call of the copy can fail to fit"), "{lines}");
        c.progress.m = U256::from(10u8);
        let lines = first_step_lines(&c, Some(3), Some(8), 30_000_000).join("\n");
        assert!(lines.contains("F_1 = 619995 gas") && lines.contains("x 0 entries"), "{lines}");
        // Once begin has run, or outside the phase None: no line.
        c.progress.run = abi::RUN_RUNNING;
        assert!(first_step_lines(&c, Some(3), Some(8), 600_000).is_empty());
        c.progress.run = 0;
        c.phase = abi::PHASE_FINAL;
        assert!(first_step_lines(&c, Some(3), Some(8), 600_000).is_empty());
        for name in ["status", "fund", "step"] {
            let text = help(name);
            assert!(text.contains("w_max") && text.contains("F_1"), "{text}");
        }
    }

    /// The size of a rule set's code against the cap of --code-cap, or the
    /// bytes only (STEPS.md section 13.3); it refuses nothing.
    #[test]
    fn the_size_of_the_code_of_a_rule_set_is_stated() {
        let a = Address::repeat_byte(0x5e);
        let line = rule_set_size_line(a, 708, None);
        assert_eq!(line, format!("the code of the rule set {a} has 708 bytes"));
        let line = rule_set_size_line(a, 708, Some(24_576));
        assert!(line.contains("has 708 bytes, at most the cap of 24576 bytes given with --code-cap"), "{line}");
        let line = rule_set_size_line(a, 24_577, Some(24_576));
        assert!(line.contains("has 24577 bytes, more than the cap of 24576 bytes given with --code-cap"), "{line}");
        for name in ["status", "step", "fund", "settle", "eval", "parts", "forward"] {
            let text = help(name);
            assert!(text.contains("--code-cap") && text.contains("the statement is not a refusal"), "{name}: {text}");
        }
    }

    /// `rules parts` on a copy: the standard output holds only the parts
    /// file, and the line on the size of the rule set's code goes to the
    /// standard error with the other lines.
    #[test]
    fn rules_parts_on_a_copy_writes_only_the_parts_file_on_the_standard_output() {
        let stage = Stage { cursor_at_head: true, ..Stage::default() };
        let w = copy_world_at(vec![0x60, 0x00], vec![0x60, 0x00], stage);
        let (factory, copy) = (w.factory.to_string(), w.copy.to_string());
        let Command::Parts(a) = Cli::try_parse_from([
            "rules",
            "parts",
            "--rpc",
            w.node.url.as_str(),
            "--instance",
            copy.as_str(),
            "--tally-factory",
            factory.as_str(),
        ])
        .unwrap()
        .command
        else {
            unreachable!("the command is parts")
        };
        let (mut out, mut err) = (Vec::new(), Vec::new());
        let found = chain::block_on(async {
            let chain = chain::connect(&a.rpc).await?;
            copy_parts(&chain, &a, w.copy, &mut out, &mut err).await
        })
        .unwrap();
        assert!(found);
        let (out, err) = (String::from_utf8(out).unwrap(), String::from_utf8(err).unwrap());
        let file: Value = serde_json::from_str(&out).expect("the standard output is the parts file alone");
        assert_eq!(file, json!({ "parts": [] }), "{out}");
        assert!(!out.contains("the code of the rule set"), "{out}");
        assert!(err.contains("the code of the rule set 0x") && err.contains(" bytes"), "{err}");
        assert!(err.contains("0 parts are published") && err.contains("no part is known"), "{err}");
    }

    /// `rules status` on a copy in the phase None, before the freeze, with
    /// the rest of its parts not published: the line on the size of the rule
    /// set's code against --code-cap, and w_max (C_r 8, without the parts),
    /// F_1 from the gas table of the copy (all 0) and the line that F_1 is
    /// not a bound.
    #[test]
    fn rules_status_on_a_copy_in_the_phase_none_states_the_size_of_the_first_step_call() {
        let stage = Stage { cursor_at_head: true, ..Stage::default() };
        let w = copy_world_at(vec![0x60, 0x00], vec![0x60, 0x00], stage);
        let (factory, copy) = (w.factory.to_string(), w.copy.to_string());
        let Command::Status(a) = Cli::try_parse_from([
            "rules",
            "status",
            "--rpc",
            w.node.url.as_str(),
            "--instance",
            copy.as_str(),
            "--tally-factory",
            factory.as_str(),
            "--code-cap",
            "24576",
        ])
        .unwrap()
        .command
        else {
            unreachable!("the command is status")
        };
        let mut out = Vec::new();
        let found = chain::block_on(async {
            let chain = chain::connect(&a.rpc).await?;
            copy_status(&chain, &a, w.copy, &mut out).await
        })
        .unwrap();
        assert!(found);
        let out = String::from_utf8(out).unwrap();
        assert!(out.contains("the code of the rule set 0x"), "{out}");
        assert!(out.contains("bytes, at most the cap of 24576 bytes given with --code-cap"), "{out}");
        assert!(out.contains("phase None") && out.contains("tally: 8 counters, 0 of them not 0"), "{out}");
        assert!(out.contains("lists: 2 kinds, 1 qualifier, 4 verdicts\n"), "{out}");
        assert!(out.contains("\npool id width 1 byte\n"), "{out}");
        assert!(
            out.contains("w_max of the copy: 8 words of the answer table (C_r 8, without the parts of the copy"),
            "{out}"
        );
        assert!(out.contains("F_1 = 0 gas"), "{out}");
        assert!(out.contains("F_1 is not a bound on the gas of the first step call"), "{out}");
        assert!(!out.contains("more than the gas cap"), "{out}");
    }

    /// The gas table of the copy in the tests of the size of the first step
    /// call in `rules fund` and `rules step`: begin 361,000, answerWord
    /// 22,100, stepCall 192,695, memoCheckEntry 1,000 and memoCheckMaxEntries
    /// 9.
    fn sizing_gas() -> ::tally::GasTable {
        ::tally::GasTable {
            begin: 361_000,
            answer_word: 22_100,
            step_call: 192_695,
            memo_check_entry: 1_000,
            memo_check_max_entries: 9,
            ..Default::default()
        }
    }

    /// `rules fund` with --from and no --send: a deposit into the step fund
    /// of the copy of [`copy_world_at`] in the phase None, with an allowance
    /// of 1000, so the deposit is simulated with no approve. The gas table is
    /// [`sizing_gas`], m is 4 and the gas cap is --gas-limit 600,000. Before
    /// the freeze, with the rest of the parts not published: w_max 8 without
    /// the parts, and F_1 = 361,000 + 22,100 x 8 + 192,695 + 1,000 x 9 =
    /// 739,495, more than the gas cap. Once frozen, with every part
    /// published: the tally's w from the 8 counters, each 0, is 0, and m' is
    /// m, 4 (at most 9), so F_1 = 361,000 + 192,695 + 1,000 x 4 = 557,695.
    /// In both, the deposit is simulated: nothing is refused because of F_1.
    #[test]
    fn rules_fund_into_the_step_fund_states_the_size_of_the_first_step_call_and_refuses_nothing() {
        let me = Address::repeat_byte(0xaa);
        for frozen in [false, true] {
            let stage = Stage { frozen, cursor_at_head: !frozen, allowance: 1_000, ..Stage::default() };
            let w = copy_world_at(vec![0x60, 0x00], vec![0x60, 0x00], stage);
            let s = Sending { from: Some(me), gas_limit: Some(600_000), ..Sending::default() };
            let mut out: Vec<u8> = Vec::new();
            chain::block_on(async {
                let chain = chain::connect(&w.node.url).await?;
                let head = chain::Head { number: 10, timestamp: 1_000, gas_limit: 30_000_000 };
                let mut c =
                    tj::read_copy(&chain, w.factory, w.copy, BlockId::number(head.number), tj::Found::Address).await?;
                c.args.gas = sizing_gas();
                c.progress.m = U256::from(4u8);
                tally_fund(&chain, &s, &c, me, U256::from(5u8), None, head, &mut out).await
            })
            .unwrap();
            let out = String::from_utf8(out).unwrap();
            assert!(out.contains("allowance to the copy 1000") && !out.contains("approve is due"), "{out}");
            assert!(out.contains("deposit into the step fund"), "{out}");
            assert!(out.contains("F_1 is not a bound on the gas of the first step call"), "{out}");
            if frozen {
                assert!(out.contains("(C_r 8, 0 parts"), "{out}");
                assert!(
                    out.contains(
                        "F_1 = 557695 gas: begin + answerWord x 0 words + stepCall + memoCheckEntry x 4 entries"
                    ),
                    "{out}"
                );
                assert!(!out.contains("more than the gas cap"), "{out}");
            } else {
                assert!(
                    out.contains(
                        "w_max of the copy: 8 words of the answer table (C_r 8, without the parts of the copy"
                    ),
                    "{out}"
                );
                assert!(
                    out.contains(
                        "F_1 = 739495 gas: begin + answerWord x 8 words + stepCall + memoCheckEntry x 9 entries"
                    ),
                    "{out}"
                );
                assert!(
                    out.contains(
                        "F_1 is more than the gas cap 600000: a first step call with w_max 8 words can fail to fit"
                    ),
                    "{out}"
                );
                assert!(out.contains("the command refuses nothing because of F_1"), "{out}");
            }
            // The deposit is simulated, and nothing is sent.
            let deposits = w
                .calls
                .lock()
                .unwrap()
                .iter()
                .filter(|(m, to, s)| m == "eth_call" && *to == Some(w.copy) && *s == IBundleJudgeV3::fundCall::SELECTOR)
                .count();
            assert!(deposits > 0, "frozen {frozen}");
            assert!(!w.node.methods().iter().any(|m| m == "eth_sendRawTransaction"));
        }
    }

    /// The lines of `rules step` on the size of the first step call before
    /// the freeze ([`step_size_before_freeze`]), on the copy of
    /// [`copy_world_at`] with the rest of its parts not published, the gas
    /// table [`sizing_gas`] and the gas cap 600,000. With the whole list of 2
    /// parts (as from --parts): w_max 2, and F_1 = 361,000 + 22,100 x 2 +
    /// 192,695 + 1,000 x 9 = 606,895, more than the gas cap. With the
    /// published prefix only: w_max 8 without the parts, and F_1 739,495.
    /// Once frozen: no line. Each case gives no error: nothing is refused
    /// because of F_1.
    #[test]
    fn rules_step_states_the_size_of_the_first_step_call_before_the_freeze() {
        let stage = Stage { cursor_at_head: true, ..Stage::default() };
        let w = copy_world_at(vec![0x60, 0x00], vec![0x60, 0x00], stage);
        let mut c = chain::block_on(async {
            let chain = chain::connect(&w.node.url).await?;
            tj::read_copy(&chain, w.factory, w.copy, BlockId::number(11), tj::Found::Address).await
        })
        .unwrap();
        c.args.gas = sizing_gas();
        // The helper reads only the number of the parts and whether the list
        // is whole: parts of 1 byte.
        let list = |whole: bool| tj::Packed { bytes: vec![0; 2], part_len: 1, hashes: vec![], whole };
        let lines = |c: &tj::TallyCopy, known: &tj::Packed| {
            let mut out: Vec<u8> = Vec::new();
            step_size_before_freeze(c, known, 600_000, &mut out).unwrap();
            String::from_utf8(out).unwrap()
        };
        let out = lines(&c, &list(true));
        assert!(out.contains("w_max of the copy: 2 words of the answer table (C_r 8, 2 parts"), "{out}");
        assert!(out.contains("F_1 = 606895 gas"), "{out}");
        assert!(out.contains("F_1 is not a bound on the gas of the first step call"), "{out}");
        assert!(
            out.contains("F_1 is more than the gas cap 600000: a first step call with w_max 2 words can fail to fit"),
            "{out}"
        );
        assert!(out.contains("the command refuses nothing because of F_1"), "{out}");
        let out = lines(&c, &list(false));
        assert!(
            out.contains("w_max of the copy: 8 words of the answer table (C_r 8, without the parts of the copy"),
            "{out}"
        );
        assert!(out.contains("F_1 = 739495 gas"), "{out}");
        assert!(out.contains("F_1 is more than the gas cap 600000"), "{out}");
        c.progress.frozen = true;
        assert_eq!(lines(&c, &list(true)), "");
    }

    /// The lines of `rules step` on the size of the first step call once the
    /// tally is frozen ([`step_size_once_frozen`]), on the copy of
    /// [`copy_world_at`], frozen, with begin not run, the gas table
    /// [`sizing_gas`] and m 4. With the presented list's 3 words of the
    /// answer table: m' is m, 4 (at most 9), so F_1 = 361,000 + 66,300 +
    /// 192,695 + 4,000 = 623,995. Under the gas cap 30,000,000: no line on
    /// the gas cap. Above the gas cap 600,000: the line that the first step
    /// call of the copy can fail to fit. With settle asked for: no line. Each
    /// case gives no error: nothing is refused because of F_1.
    #[test]
    fn rules_step_states_the_size_of_the_first_step_call_once_frozen() {
        let stage = Stage { frozen: true, ..Stage::default() };
        let w = copy_world_at(vec![0x60, 0x00], vec![0x60, 0x00], stage);
        let mut c = chain::block_on(async {
            let chain = chain::connect(&w.node.url).await?;
            tj::read_copy(&chain, w.factory, w.copy, BlockId::number(11), tj::Found::Address).await
        })
        .unwrap();
        assert!(c.progress.frozen && !c.begun());
        c.args.gas = sizing_gas();
        c.progress.m = U256::from(4u8);
        let lines = |c: &tj::TallyCopy, settle_asked: bool, cap: u64| {
            let mut out: Vec<u8> = Vec::new();
            step_size_once_frozen(c, 3, settle_asked, cap, &mut out).unwrap();
            String::from_utf8(out).unwrap()
        };
        let out = lines(&c, false, 30_000_000);
        assert!(
            out.contains("F_1 = 623995 gas: begin + answerWord x 3 words + stepCall + memoCheckEntry x 4 entries"),
            "{out}"
        );
        assert!(out.contains("F_1 is not a bound on the gas of the first step call"), "{out}");
        assert!(!out.contains("more than the gas cap"), "{out}");
        let out = lines(&c, false, 600_000);
        assert!(out.contains("F_1 = 623995 gas") && out.contains("x 4 entries"), "{out}");
        assert!(
            out.contains("F_1 is more than the gas cap 600000: the first step call of the copy can fail to fit"),
            "{out}"
        );
        assert!(out.contains("the command refuses nothing because of F_1"), "{out}");
        assert_eq!(lines(&c, true, 600_000), "");
        assert_eq!(lines(&c, true, 30_000_000), "");
    }

    /// [`send_tally_steps`] on the copy of [`copy_world_at`], frozen, with
    /// begin not run (the route step), at the block of the state 10 and the
    /// gas cap 1,000,000: the stand-in node answers each estimate of
    /// `step(maxSteps)` with `estimate(maxSteps)`. The copy's gas table has
    /// begin 1,000, answerWord 100, step 7, stepCall 20, memoCheckEntry 3
    /// and memoCheckMaxEntries 9, at a price of 10^18 (one token unit for one
    /// gas); m is 2 and w is 3. The lines, the outcome or the error, and the
    /// stand-in node.
    fn step_of_a_copy(estimate: fn(u64) -> mock::Reply, s: &Sending) -> (String, Result<Outcome>, CopyWorld) {
        let stage = Stage { frozen: true, step_estimate: Some(estimate), ..Stage::default() };
        let (out, got, w, _) = steps_of_a_copy(stage, 2, None, s);
        (out, got, w)
    }

    /// [`send_tally_steps`] as in [`step_of_a_copy`], with the run of the
    /// copy that `stage` gives, `m` entries, and the reference run `run`
    /// (without it, no stored definition and the copy's entry and
    /// argument). The lines, the outcome or the error, the stand-in node,
    /// and the key of the memo of the presented list.
    fn steps_of_a_copy(
        stage: Stage,
        m: u8,
        run: Option<tj::Run>,
        s: &Sending,
    ) -> (String, Result<Outcome>, CopyWorld, B256) {
        let w = copy_world_at(vec![0x60, 0x00], vec![0x60, 0x00], stage);
        let mut out = Vec::new();
        let (got, key) = chain::block_on(async {
            let chain = chain::connect(&w.node.url).await?;
            let head = chain::Head { number: 10, timestamp: 1_000, gas_limit: 30_000_000 };
            let mut c =
                tj::read_copy(&chain, w.factory, w.copy, BlockId::number(head.number), tj::Found::Address).await?;
            c.args.price_per_gas = ::tally::U256::from_u128(1_000_000_000_000_000_000);
            c.args.gas = ::tally::GasTable {
                begin: 1_000,
                answer_word: 100,
                step: 7,
                step_call: 20,
                memo_check_entry: 3,
                memo_check_max_entries: 9,
                ..Default::default()
            };
            c.fund_balance = U256::from(1_000_000u32);
            c.progress.m = U256::from(m);
            let presented = tj::Presented { list: vec![], counts: vec![], answer_words: 3 };
            let key = tj::memo_key_of(&c, &presented.list);
            let run = run.unwrap_or_else(|| {
                let (entry, argument) = ::tally::run_inputs(&c.rule_set, &c.args.argument);
                tj::Run { stored: Stored::new(), entry, argument, labels: c.rule_set.run_labels }
            });
            Ok((send_tally_steps(&chain, s, &c, &presented, &run, head, 1_000_000, &mut out).await, key))
        })
        .unwrap();
        (String::from_utf8(out).unwrap(), got, w, key)
    }

    /// The definition `Big n l = Nat.even n` on the evaluator's fixture
    /// library: its stored groups, its entry, and the run labels of the
    /// library.
    fn even_form() -> (Stored, Key, eval::RunLabels) {
        let text = format!(
            "{}\nBig : ∀n : Nat -> ∀l : List -> Bool =\n  λn => λl => (Nat.even n)\n",
            include_str!("../../../fixtures/eval/lib.bendtt")
        );
        let f = form::encode_text(text.as_bytes(), "Big").unwrap();
        let mut stored = Stored::new();
        for g in &f.groups {
            stored.store(&g.bytes).unwrap();
        }
        (stored, f.entry, eval::RunLabels::of_labels(b"Cons", b"Nil", b"Item", b"Zero", b"Succ"))
    }

    /// The reference run of `Nat.even 4` ([`even_form`]), which ignores the
    /// list and finishes as `Value` within 10,000 steps.
    fn even_run() -> tj::Run {
        let (stored, entry, labels) = even_form();
        tj::Run { stored, entry, argument: eval::U256::from_u128(4), labels }
    }

    /// Whether the stand-in node took a simulation of `step` to the copy.
    fn step_simulated(w: &CopyWorld) -> bool {
        w.calls
            .lock()
            .unwrap()
            .iter()
            .any(|(m, to, s)| m == "eth_call" && *to == Some(w.copy) && *s == IBundleJudgeV3::stepCall::SELECTOR)
    }

    /// The route step of a copy whose begin has not run (STEPS.md section
    /// 13.12): step(1) does not fit under the gas cap, so the command
    /// estimates step(0) at the block of the state. When that estimate
    /// fits, step(0) is simulated with that estimate as its gas limit, with
    /// the payment of begin, answerWord x w, stepCall and memoCheckEntry x m
    /// and no step of the run: 1,000 + 300 + 20 + 6 = 1,326.
    #[test]
    fn step_0_is_simulated_with_its_estimate_when_one_step_does_not_fit_before_begin() {
        let me = Address::repeat_byte(0xaa);
        let s = Sending { from: Some(me), ..Sending::default() };
        let estimate: fn(u64) -> mock::Reply =
            |n| if n == 0 { Ok(mock::quantity(900_000)) } else { Ok(mock::quantity(2_000_000)) };
        let stage = Stage { frozen: true, step_estimate: Some(estimate), ..Stage::default() };
        let (out, got, w, key) = steps_of_a_copy(stage, 2, None, &s);
        let Outcome::Simulated { gas, .. } = got.unwrap() else { panic!("step(0) is simulated, not sent") };
        assert_eq!(gas, 900_000);
        let estimates = w.step_estimates.lock().unwrap().clone();
        assert_eq!(estimates, vec![(1, Some("0xa".to_string())), (0, Some("0xa".to_string()))]);
        assert!(out.contains("begin has not run, so step(0) is estimated"), "{out}");
        assert!(out.contains("due: step(0), gas estimate 900000"), "{out}");
        assert!(out.contains("step(0) does the work of the first step call"), "{out}");
        assert!(out.contains("runs no step of the run"), "{out}");
        assert!(out.contains("payment from the step fund: 1326 (this is the first step call"), "{out}");
        // The units, the gas that they pay, and the payment at pricePerGas
        // and the balance of the step fund (STEPS.md section 13.12, the
        // payment of a step call).
        assert!(
            out.contains(
                "units of the call: EvalSteps 0 at 7 gas, Begin 1 at 1000 gas, AnswerWords 3 at 100 gas, StepCall 1 at 20 gas, MemoCheck 2 at 3 gas; the gas that these units pay at the copy's gas table: 1326"
            ),
            "{out}"
        );
        assert!(out.contains("at pricePerGas 1000000000000000000 and the balance 1000000 of the step fund"), "{out}");
        // 1,326 is less than the estimate 900,000, and the command has no
        // measured figures: that cause alone.
        assert!(out.contains("the units of the call pay for less gas than the estimate of the call's gas"), "{out}");
        assert!(out.contains("  the command has no measured figures for the copy's rule set"), "{out}");
        assert!(!out.contains("the gas table pays no gas for begin"), "{out}");
        // m 2 is at most memoCheckMaxEntries 9: the line on a memo record
        // at the block of the state 10, then the line on a step call that
        // runs begin first, word for word; no line on a step call after the
        // first.
        let lines: Vec<&str> = out.lines().collect();
        let at = lines.iter().position(|line| line.starts_with("the first step call is paid nothing")).unwrap();
        assert_eq!(lines[at], memo_record_line(key, 10), "{out}");
        assert_eq!(lines[at + 1], step_start_line(true, key), "{out}");
        assert!(!out.contains("can leave fewer steps of the run"), "{out}");
        assert!(step_simulated(&w));
        assert!(!w.node.methods().iter().any(|m| m == "eth_sendRawTransaction"));
    }

    /// A first step call at an m above memoCheckMaxEntries (10 above 9): the
    /// call makes no check of the memo, so the line on a step call that runs
    /// begin first is printed, word for word, in the form without a record
    /// of the key, and no line on a memo record and no line on a step call
    /// after the first.
    #[test]
    fn a_first_step_call_above_the_memo_check_prints_the_line_on_begin_alone() {
        let me = Address::repeat_byte(0xaa);
        let s = Sending { from: Some(me), ..Sending::default() };
        let estimate: fn(u64) -> mock::Reply =
            |n| if n == 0 { Ok(mock::quantity(900_000)) } else { Ok(mock::quantity(2_000_000)) };
        let stage = Stage { frozen: true, step_estimate: Some(estimate), ..Stage::default() };
        let (out, got, _, key) = steps_of_a_copy(stage, 10, None, &s);
        assert!(matches!(got.unwrap(), Outcome::Simulated { .. }), "{out}");
        assert!(out.contains("due: step(0), gas estimate 900000"), "{out}");
        let lines: Vec<&str> = out.lines().collect();
        assert_eq!(lines.iter().filter(|line| **line == step_start_line(false, key)).count(), 1, "{out}");
        assert!(!lines.iter().any(|line| **line == step_start_line(true, key)), "{out}");
        assert!(!out.contains("found a record of the key"), "{out}");
        assert!(!lines.iter().any(|line| line.starts_with("the first step call is paid nothing")), "{out}");
        assert!(!out.contains("can leave fewer steps of the run"), "{out}");
    }

    /// A step call after the first (begin has run, the run is Running and
    /// firstStepFound() is false): each size up to 2^20 fits, at an
    /// estimate that grows with the size, so the search gives step(2^20);
    /// the reference run finishes in fewer steps, so the call does fewer
    /// steps than its size. The line on another step call that runs first
    /// names the size sent, 1048576, word for word; no line on a memo
    /// record and no line on a step call that runs begin first.
    #[test]
    fn a_step_call_after_the_first_prints_the_line_on_another_step_call_with_its_size() {
        let me = Address::repeat_byte(0xaa);
        let s = Sending { from: Some(me), ..Sending::default() };
        let estimate: fn(u64) -> mock::Reply =
            |n| if n <= 1 << 20 { Ok(mock::quantity(21_000 + n / 2)) } else { Ok(mock::quantity(2_000_000)) };
        let stage = Stage { frozen: true, run: abi::RUN_RUNNING, step_estimate: Some(estimate), ..Stage::default() };
        let (out, got, w, _) = steps_of_a_copy(stage, 2, Some(even_run()), &s);
        assert!(matches!(got.unwrap(), Outcome::Simulated { .. }), "{out}");
        assert!(out.contains("due: step(1048576), gas estimate 545288"), "{out}");
        // The call does fewer steps than its size: the reference finishes.
        assert!(out.contains("this step does the last "), "{out}");
        let lines: Vec<&str> = out.lines().collect();
        assert_eq!(lines.iter().filter(|line| **line == later_step_line(1_048_576)).count(), 1, "{out}");
        assert!(!out.contains("this call runs as a later step call"), "{out}");
        assert!(!lines.iter().any(|line| line.starts_with("the first step call is paid nothing")), "{out}");
        assert!(step_simulated(&w));
    }

    /// The payment line of a first step call states that the call writes
    /// the answer table only outside the mode Listed: in the mode Listed,
    /// the copy writes no answer table (STEPS.md section 13.10, w = 0). A
    /// later step call has no such clause.
    #[test]
    fn the_first_step_call_writes_the_answer_table_only_outside_the_mode_listed() {
        let w = copy_world_at(vec![0x60, 0x00], vec![0x60, 0x00], Stage { frozen: true, ..Stage::default() });
        let mut c = chain::block_on(async {
            let chain = chain::connect(&w.node.url).await?;
            tj::read_copy(&chain, w.factory, w.copy, BlockId::number(10), tj::Found::Address).await
        })
        .unwrap();
        let payment = tj::StepCallPayment::Paid {
            units: vec![(tj::StepUnit::Begin, 1_000, U256::from(1u8))],
            gas: U256::from(1_000u32),
            short: None,
        };
        let line = |c: &tj::TallyCopy, first_call: bool| step_payment_lines(c, &payment, first_call).join("\n");
        assert_ne!(c.rule_set.mode, ::tally::Mode::Listed);
        let sorted = line(&c, true);
        assert!(
            sorted.contains("(this is the first step call: it runs begin and seal and writes the answer table)"),
            "{sorted}"
        );
        c.rule_set.mode = ::tally::Mode::Listed;
        let listed = line(&c, true);
        assert!(listed.contains("(this is the first step call: it runs begin and seal)"), "{listed}");
        assert!(!listed.contains("answer table"), "{listed}");
        let later = line(&c, false);
        assert!(!later.contains("this is the first step call"), "{later}");
    }

    /// The route step of a copy whose begin has not run: when the estimate
    /// of step(0) is more than the gas cap or runs out of gas, or reverts,
    /// or gets no answer, the command stops with an error and sends nothing
    /// (STEPS.md section 13.12).
    #[test]
    fn step_0_that_does_not_fit_or_fails_stops_the_command_and_sends_nothing() {
        let key = alloy::signers::local::PrivateKeySigner::from_bytes(&B256::repeat_byte(0x42)).unwrap();
        let me = key.address();
        let s = Sending { send: true, key: Some(key), ..Sending::default() };
        let no_route: [fn(u64) -> mock::Reply; 2] = [
            |n| if n == 0 { Ok(mock::quantity(1_000_001)) } else { Ok(mock::quantity(2_000_000)) },
            |n| if n == 0 { Err((-32000, "out of gas".to_string(), None)) } else { Ok(mock::quantity(2_000_000)) },
        ];
        for estimate in no_route {
            let (out, got, w) = step_of_a_copy(estimate, &s);
            let e = got.unwrap_err().to_string();
            assert!(e.contains("nothing is sent"), "{e}");
            assert!(
                out.contains(&format!("has no stepped route for the address {me} at the gas cap 1000000 at block 10")),
                "{out}"
            );
            assert!(!out.contains("due: step(0)"), "{out}");
            let sizes: Vec<u64> = w.step_estimates.lock().unwrap().iter().map(|(n, _)| *n).collect();
            assert_eq!(sizes, vec![1, 0]);
            assert!(!step_simulated(&w));
            assert!(!w.node.methods().iter().any(|m| m == "eth_sendRawTransaction"));
        }
        let failed: [fn(u64) -> mock::Reply; 2] = [
            |n| {
                if n == 0 {
                    Err((3, "execution reverted".to_string(), Some("0x1234".to_string())))
                } else {
                    Ok(mock::quantity(2_000_000))
                }
            },
            |n| if n == 0 { Err(mock::no_answer()) } else { Ok(mock::quantity(2_000_000)) },
        ];
        for (estimate, want) in failed.into_iter().zip(["0x1234", "the node gave no answer"]) {
            let (out, got, w) = step_of_a_copy(estimate, &s);
            let e = got.unwrap_err().to_string();
            assert!(e.contains("nothing is sent"), "{e}");
            assert!(out.contains(want) || e.contains(want), "{out}\n{e}");
            assert!(!out.contains("stepped route") && !e.contains("stepped route"), "{out}\n{e}");
            assert!(!step_simulated(&w));
            assert!(!w.node.methods().iter().any(|m| m == "eth_sendRawTransaction"));
        }
    }

    /// The copy of `w` read at block 11, as `rules step` reads it again
    /// before a send of step, and the check of [`tally_step_still_due`] at
    /// that block, with the number of the memo's `recordOf` calls it made.
    fn still_due_at_11(w: &CopyWorld) -> (Result<()>, usize) {
        let out = chain::block_on(async {
            let chain = chain::connect(&w.node.url).await?;
            let c = tj::read_copy(&chain, w.factory, w.copy, BlockId::number(11), tj::Found::Address).await?;
            tally_step_still_due(&chain, &c, B256::repeat_byte(5), 11).await
        });
        let memo_reads = w
            .calls
            .lock()
            .unwrap()
            .iter()
            .filter(|(_, to, s)| *to == Some(w.memo) && *s == abi::IVerdictMemo::recordOfCall::SELECTOR)
            .count();
        (out, memo_reads)
    }

    #[test]
    fn a_read_again_stops_before_step_when_begin_has_run_and_the_first_step_found_a_record() {
        for found in [false, true] {
            let stage = Stage {
                frozen: true,
                run: abi::RUN_RUNNING,
                first_step_found: found,
                recorded: true,
                ..Stage::default()
            };
            let w = copy_world_at(vec![0x60, 0x00], vec![0x60, 0x00], stage);
            let (out, memo_reads) = still_due_at_11(&w);
            // begin has run: the route follows firstStepFound() alone, and
            // the memo is not read again.
            assert_eq!(memo_reads, 0);
            if found {
                // Item 1 of the route: settle. No step is sent.
                let e = out.unwrap_err().to_string();
                assert!(e.contains("at block 11") && e.contains("firstStepFound() is true"), "{e}");
                assert!(
                    e.ends_with(
                        "no step is sent, and nothing is sent; a later rules step sends settle when settle with no parent pool fits under the gas cap, and otherwise stops with an error and sends nothing"
                    ),
                    "{e}"
                );
            } else {
                // Item 2: the route stays step, also with a memo record.
                out.unwrap();
            }
            assert!(!w.node.methods().iter().any(|m| m == "eth_sendRawTransaction"));
        }
    }

    #[test]
    fn a_read_again_stops_before_step_when_begin_has_not_run_and_the_memo_has_a_record() {
        for recorded in [false, true] {
            let stage = Stage { frozen: true, run: 0, first_step_found: false, recorded, ..Stage::default() };
            let w = copy_world_at(vec![0x60, 0x00], vec![0x60, 0x00], stage);
            let (out, memo_reads) = still_due_at_11(&w);
            // begin has not run: the memo's recordOf of the key is read
            // again at that block.
            assert_eq!(memo_reads, 1);
            if recorded {
                // Item 3 of the route: settle. No step is sent.
                let e = out.unwrap_err().to_string();
                assert!(e.contains("at block 11") && e.contains("has a record of the presented list"), "{e}");
                assert!(
                    e.ends_with(
                        "no step is sent, and nothing is sent; a later rules step sends settle when settle with no parent pool fits under the gas cap, and otherwise stops with an error and sends nothing"
                    ),
                    "{e}"
                );
            } else {
                out.unwrap();
            }
            assert!(!w.node.methods().iter().any(|m| m == "eth_sendRawTransaction"));
        }
    }

    /// The copy of [`copy_world_at`] at block 10 with the gas table
    /// evaluateFixed 1,000, evaluateStep 7, memoHit 300, memoCheckEntry 3,
    /// forwardInCall 50 and begin 100,000, at a price of 10^18 (one token
    /// unit for one gas), with `fund` in the step fund and m 2.
    fn settling_copy(w: &CopyWorld, fund: u32) -> tj::TallyCopy {
        let mut c = chain::block_on(async {
            let chain = chain::connect(&w.node.url).await?;
            tj::read_copy(&chain, w.factory, w.copy, BlockId::number(10), tj::Found::Address).await
        })
        .unwrap();
        c.args.price_per_gas = ::tally::U256::from_u128(1_000_000_000_000_000_000);
        c.args.gas = ::tally::GasTable {
            evaluate_fixed: 1_000,
            evaluate_step: 7,
            memo_hit: 300,
            memo_check_entry: 3,
            forward_in_call: 50,
            begin: 100_000,
            ..Default::default()
        };
        c.fund_balance = U256::from(fund);
        c.progress.m = U256::from(2u8);
        c
    }

    /// The shape of a settling call on the copy `c`, with the memo's record
    /// `recorded`, 10 steps of the reference evaluator, w 3 and `parents`
    /// named parent pools.
    fn settle_shape(c: &tj::TallyCopy, recorded: bool, parents: usize) -> tj::SettleCallShape {
        tj::SettleCallShape {
            begun: c.begun(),
            first_step_found: c.first_step_found,
            recorded,
            steps: 10,
            answer_words: 3,
            m: c.progress.m,
            parents,
        }
    }

    /// The lines of the payment of a settling call (STEPS.md section 13.12):
    /// the units, the gas that they pay, the payment from each forward fund
    /// and from the step fund at pricePerGas and the fund's balance; a
    /// payment above a fund's balance is that balance.
    #[test]
    fn the_payment_lines_of_a_settling_call() {
        let w = copy_world_at(vec![0x60, 0x00], vec![0x60, 0x00], Stage { frozen: true, ..Stage::default() });
        let c = settling_copy(&w, 1_000_000);
        let pools = Address::with_last_byte(0x90);
        let forwards: [ForwardFund; 2] =
            [(pools, U256::from(1u8), Ok(U256::from(1_000u32))), (pools, U256::from(2u8), Ok(U256::from(20u8)))];
        // begin has not run, no record, A = 1,000 + 7 × 10 = 1,070 at most B:
        // ForwardInCall 2 at 50, Evaluate and EvaluateSteps 10. The forward
        // fund of pool 2 holds 20, below its payment 50.
        let payment = tj::settle_call_payment(c.gas(), &settle_shape(&c, false, 2), None, 1);
        let lines = settle_payment_lines(&c, &payment, &forwards);
        assert_eq!(
            lines,
            vec![
                "units of the call: ForwardInCall 2 at 50 gas, Evaluate 1 at 1000 gas, EvaluateSteps 10 at 7 gas; the gas that these units pay at the copy's gas table: 1170".to_string(),
                format!("payment from the forward fund of parent pool 1 on {pools}: 50, paid only for a forward that succeeds; at pricePerGas 1000000000000000000 and the balance 1000 of that forward fund"),
                format!("payment from the forward fund of parent pool 2 on {pools}: 20, paid only for a forward that succeeds; at pricePerGas 1000000000000000000 and the balance 20 of that forward fund"),
                "payment from the step fund: 1070; at pricePerGas 1000000000000000000 and the balance 1000000 of the step fund".to_string(),
            ]
        );
        // The balance of the forward fund of pool 2 is not read: its line
        // gives the error, and the other lines stay.
        let mut unread = forwards.clone();
        unread[1].2 = Err("refused".to_string());
        let read = settle_payment_lines(&c, &payment, &forwards);
        let lines = settle_payment_lines(&c, &payment, &unread);
        assert_eq!((lines.len(), &lines[..2], &lines[3]), (4, &read[..2], &read[3]), "{lines:?}");
        assert_eq!(
            lines[2],
            format!(
                "payment from the forward fund of parent pool 2 on {pools}: the balance of that forward fund is not read (refused)"
            )
        );
        // A step fund of 1,000: the payment for Evaluate is the whole
        // balance, 1,000, and the payment for EvaluateSteps is 0.
        let low = settling_copy(&w, 1_000);
        let lines = settle_payment_lines(&low, &payment, &forwards);
        assert!(
            lines.contains(
                &"payment from the step fund: 1000; at pricePerGas 1000000000000000000 and the balance 1000 of the step fund"
                    .to_string()
            ),
            "{lines:?}"
        );
        // A more than B (begin 0 and answerWord 2, so B = 2 × 3 = 6 with m'
        // 0, step 0 and stepCall 0): one Evaluate at B; a step fund of 4
        // pays 4.
        let mut at_b = settling_copy(&w, 4);
        at_b.args.gas.begin = 0;
        at_b.args.gas.answer_word = 2;
        let payment = tj::settle_call_payment(at_b.gas(), &settle_shape(&at_b, false, 0), None, 1);
        let lines = settle_payment_lines(&at_b, &payment, &[]).join("\n");
        assert!(lines.contains("units of the call: Evaluate 1 at 6 gas;"), "{lines}");
        assert!(
            lines.contains("payment from the step fund: 4; at pricePerGas 1000000000000000000 and the balance 4"),
            "{lines}"
        );
        // No unit: the run is paid nothing and no parent pool is named.
        let payment = tj::SettleCallPayment { units: vec![], gas: U256::ZERO, short: None };
        let lines = settle_payment_lines(&c, &payment, &[]);
        assert_eq!(
            lines,
            vec![
                "units of the call: no unit; the gas that these units pay at the copy's gas table: 0".to_string(),
                "payment from the step fund: 0; at pricePerGas 1000000000000000000 and the balance 1000000 of the step fund"
                    .to_string(),
            ]
        );
    }

    #[test]
    fn the_lines_of_a_and_b_and_of_settle_on_the_route_step() {
        assert_eq!(
            run_gas_line(U256::from(1_070u32), U256::from(6u8)),
            "A = evaluateFixed + evaluateStep x s = 1070; B = begin + answerWord x w + memoCheckEntry x m' + stepCall x ceil(s / d) + step x s = 6 (STEPS.md section 13.10)"
        );
        assert_eq!(
            settle_asked_line(false, U256::from(6u8)),
            "settle is sent because rules settle asks for it: the run is paid the gas B = 6, which can be less than the gas of the run"
        );
        assert_eq!(
            settle_asked_line(true, U256::from(6u8)),
            "settle is sent because rules settle asks for it: the call is paid nothing for the run"
        );
    }

    /// [`send_settle`] on the copy of [`copy_world_at`] with `stage` and the
    /// gas table of [`settling_copy`], at the estimate 50,000 and block 10,
    /// with the first `named` of three parent pools: the lines and the
    /// outcome, and the stand-in node.
    fn settle_of_a_copy(stage: Stage, named: usize, s: &Sending) -> (String, Result<Outcome>, CopyWorld) {
        settle_of_a_copy_with(stage, 3, named, false, s)
    }

    /// [`settle_of_a_copy`] with `count` parent pools, of which the call
    /// names the first `named`, and `no_parent` as [`send_settle`] takes it.
    fn settle_of_a_copy_with(
        stage: Stage,
        count: u8,
        named: usize,
        no_parent: bool,
        s: &Sending,
    ) -> (String, Result<Outcome>, CopyWorld) {
        let w = copy_world_at(vec![0x60, 0x00], vec![0x60, 0x00], stage);
        let c = settling_copy(&w, 1_000_000);
        let pools = Address::with_last_byte(0x90);
        let parents: Vec<(Address, U256)> = (1..=count).map(|id| (pools, U256::from(id))).collect();
        let shape = settle_shape(&c, stage.recorded, named);
        let mut out = Vec::new();
        let got = chain::block_on(async {
            let chain = chain::connect(&w.node.url).await?;
            let key = B256::repeat_byte(5);
            Ok(send_settle(&chain, s, &c, &shape, &parents, no_parent, 50_000, key, 10, &mut out).await)
        })
        .unwrap();
        (String::from_utf8(out).unwrap(), got, w)
    }

    /// Whether the stand-in node took a simulation of `settle` to the copy.
    fn settle_simulated(w: &CopyWorld) -> bool {
        w.calls
            .lock()
            .unwrap()
            .iter()
            .any(|(m, to, s)| m == "eth_call" && *to == Some(w.copy) && *s == ITallyJudge::settleCall::SELECTOR)
    }

    /// The payment line of a settling call is printed before the call is
    /// simulated, and with --send before it is sent: the line does not stop
    /// the send (STEPS.md section 13.12).
    #[test]
    fn settle_prints_its_payment_line_and_is_simulated_or_sent() {
        let me = Address::repeat_byte(0xaa);
        let s = Sending { from: Some(me), ..Sending::default() };
        // begin has not run and the memo has no record: Evaluate and
        // EvaluateSteps, 1,070 gas, below the estimate 50,000.
        let (out, got, w) = settle_of_a_copy(Stage { frozen: true, ..Stage::default() }, 0, &s);
        assert!(matches!(got.unwrap(), Outcome::Simulated { gas: 50_000, .. }));
        assert!(out.contains("due: settle with 0 of 3 parent pools, gas estimate 50000"), "{out}");
        // No pool named: the three pools, word for word, and the line on
        // the forward window once, after them.
        assert_eq!(out.matches(NOT_NAMED_WINDOW_LINE).count(), 1, "{out}");
        let pools = Address::with_last_byte(0x90);
        let block = format!(
            "\n  parent pool 1 on {pools}: not named\n  parent pool 2 on {pools}: not named\n  parent pool 3 on {pools}: not named\n{NOT_NAMED_WINDOW_LINE}\n"
        );
        assert!(out.contains(&block), "{out}");
        assert!(
            out.contains("units of the call: Evaluate 1 at 1000 gas, EvaluateSteps 10 at 7 gas; the gas that these units pay at the copy's gas table: 1070"),
            "{out}"
        );
        assert!(out.contains("payment from the step fund: 1070; at pricePerGas"), "{out}");
        assert!(out.contains("the units of the call pay for less gas than the estimate of the call's gas"), "{out}");
        assert!(out.contains("  begin has not run, the memo has no record of the key, and A is at most B"), "{out}");
        assert!(out.contains("  the command has no measured figures for the copy's rule set"), "{out}");
        assert!(out.contains("  the estimate includes L1 data gas"), "{out}");
        assert!(!out.contains("the call names one or more parent pools"), "{out}");
        assert!(
            out.lines().any(|line| line
                == format!(
                    "if another call writes a record of the key {} before this settling call runs, and the copy is still in the phase None when this call runs, the run is paid MemoHit and MemoCheck in place of the printed units of the run when begin has still not run, or when a first step call runs begin before this settling call and finds that record with m at most memoCheckMaxEntries",
                    B256::repeat_byte(5)
                )),
            "{out}"
        );
        // The line on a call that ends the run first comes before the record
        // line, and the line on a first step call follows the record line,
        // as the last line before the send.
        let lines: Vec<&str> = out.lines().collect();
        let at = lines.iter().position(|line| line.starts_with("if another call writes a record of the key")).unwrap();
        assert_eq!(lines.get(at - 1).copied(), Some(SETTLE_REVERT_LINE), "{out}");
        assert_eq!(lines.get(at + 1).copied(), Some(settle_first_step_line(B256::repeat_byte(5)).as_str()), "{out}");
        assert!(!out.contains("recordOf"), "{out}");
        assert!(settle_simulated(&w));
        assert!(!w.node.methods().iter().any(|m| m == "eth_sendRawTransaction"));
        // Two of three parent pools named, with --send: the forwards, the
        // cause on parent pools, and the send.
        let key = alloy::signers::local::PrivateKeySigner::from_bytes(&B256::repeat_byte(0x42)).unwrap();
        let sending = Sending { send: true, key: Some(key), ..Sending::default() };
        let (out, got, w) = settle_of_a_copy(Stage { frozen: true, ..Stage::default() }, 2, &sending);
        assert!(matches!(got.unwrap(), Outcome::Sent { .. }));
        assert!(out.contains("due: settle with 2 of 3 parent pools, gas estimate 50000"), "{out}");
        // The pool that the call does not name, and after it the line on the
        // forward window, word for word.
        let window = "if this settling call ends the run, any parent pool this call does not name is ruled only when a forward call on that pool is mined in that pool's forward window (before its ruleBy), and without such a forward call that pool is not ruled by the verdict";
        assert_eq!(NOT_NAMED_WINDOW_LINE, window);
        let pool3 = format!("  parent pool 3 on {pools}: not named");
        assert!(out.contains(&format!("\n{pool3}\n{window}\n")), "{out}");
        assert_eq!(out.matches(window).count(), 1, "{out}");
        assert!(out.contains("units of the call: ForwardInCall 2 at 50 gas, Evaluate 1 at 1000 gas"), "{out}");
        assert!(out.contains("paid only for a forward that succeeds"), "{out}");
        assert!(out.contains("  the call names one or more parent pools"), "{out}");
        assert!(w.node.methods().iter().any(|m| m == "eth_sendRawTransaction"));
        // The memo's record: MemoHit and MemoCheck for m 2, and no line on a
        // record written before the call.
        let stage = Stage { frozen: true, recorded: true, ..Stage::default() };
        let (out, got, _) = settle_of_a_copy(stage, 0, &s);
        got.unwrap();
        assert!(out.contains("units of the call: MemoHit 1 at 300 gas, MemoCheck 2 at 3 gas"), "{out}");
        assert!(!out.contains("in place of the printed units"), "{out}");
        // m 2 is above memoCheckMaxEntries 0: the line on a first step call
        // alone, as the last line before the send.
        assert_eq!(out.lines().last(), Some(settle_first_step_line(B256::repeat_byte(5)).as_str()), "{out}");
        // begin has run and firstStepFound() is false (rules settle on the
        // route step): no unit for the run, and its cause.
        let stage = Stage { frozen: true, run: abi::RUN_RUNNING, first_step_found: false, ..Stage::default() };
        let (out, got, w) = settle_of_a_copy(stage, 0, &s);
        got.unwrap();
        assert!(
            out.contains("units of the call: no unit; the gas that these units pay at the copy's gas table: 0"),
            "{out}"
        );
        assert!(out.contains("  begin has run and firstStepFound() is false: the run is paid nothing"), "{out}");
        assert!(!out.contains("in place of the printed units"), "{out}");
        assert!(!out.contains("a first step call that runs begin"), "{out}");
        // After begin, the line on a call that ends the run first is the
        // last line before the send.
        assert_eq!(out.lines().last(), Some(SETTLE_REVERT_LINE), "{out}");
        assert!(settle_simulated(&w));
        // The node answers each read of forwardBalance with an error: each
        // named pool's line gives the error, and settle is still simulated.
        let stage = Stage { frozen: true, forward_unread: true, ..Stage::default() };
        let (out, got, w) = settle_of_a_copy(stage, 2, &s);
        assert!(matches!(got.unwrap(), Outcome::Simulated { gas: 50_000, .. }));
        for id in [1, 2] {
            assert!(
                out.lines().any(|line| line.starts_with(&format!(
                    "payment from the forward fund of parent pool {id} on {}: the balance of that forward fund is not read (",
                    Address::with_last_byte(0x90)
                )) && line.contains("header not found")),
                "{out}"
            );
        }
        assert!(out.contains("units of the call: ForwardInCall 2 at 50 gas, Evaluate 1 at 1000 gas"), "{out}");
        assert!(settle_simulated(&w));
        // All three parent pools named: no pool line and no line on the
        // forward window.
        let (out, got, w) = settle_of_a_copy(Stage { frozen: true, ..Stage::default() }, 3, &s);
        assert!(matches!(got.unwrap(), Outcome::Simulated { gas: 50_000, .. }));
        assert!(out.contains("due: settle with 3 parent pools, gas estimate 50000"), "{out}");
        assert!(!out.contains("not named"), "{out}");
        assert!(!out.contains("forward window"), "{out}");
        assert!(settle_simulated(&w));
        // One parent pool, named or not named.
        for (named, due) in
            [(1, "due: settle with 1 parent pool, gas"), (0, "due: settle with 0 of 1 parent pool, gas")]
        {
            let (out, got, _) = settle_of_a_copy_with(Stage { frozen: true, ..Stage::default() }, 1, named, false, &s);
            assert!(matches!(got.unwrap(), Outcome::Simulated { gas: 50_000, .. }));
            assert!(out.starts_with(due), "{out}");
        }
        // No parent pool in the call (none found or open, or the run ends
        // Undecided): no pool line and no line on the forward window.
        let (out, got, w) = settle_of_a_copy_with(Stage { frozen: true, ..Stage::default() }, 0, 0, false, &s);
        assert!(matches!(got.unwrap(), Outcome::Simulated { gas: 50_000, .. }));
        assert!(out.starts_with("due: settle with 0 parent pools, gas estimate 50000\n"), "{out}");
        assert!(!out.contains("not named"), "{out}");
        assert!(!out.contains(NOT_NAMED_WINDOW_LINE), "{out}");
        assert!(!out.contains("forward window"), "{out}");
        assert!(settle_simulated(&w));
        // --no-parent, and the run does not end Undecided: the line on the
        // forward window once, right after the estimate, and no pool line.
        let (out, got, w) = settle_of_a_copy_with(Stage { frozen: true, ..Stage::default() }, 0, 0, true, &s);
        assert!(matches!(got.unwrap(), Outcome::Simulated { gas: 50_000, .. }));
        let head = format!("due: settle with 0 parent pools, gas estimate 50000\n{window}\n");
        assert!(out.starts_with(&head), "{out}");
        assert_eq!(out.matches(window).count(), 1, "{out}");
        assert!(!out.contains("not named"), "{out}");
        assert!(settle_simulated(&w));
    }

    /// An answer of the stand-in node to the estimate of settle, from the
    /// number of parent pools.
    type SettleAnswer = fn(usize) -> mock::Reply;

    /// [`settle_next`] of the search of a settling call with `n` parent pools
    /// (0 or 1) on the copy of [`copy_world_at`], under the gas cap 1,000,000
    /// at block 10, whose memo has no record of the key, when the node
    /// answers each estimate of settle with `answer`, for rules step
    /// (`settle_asked` false) or rules settle (`settle_asked` true).
    fn settle_next_of(answer: SettleAnswer, n: usize, settle_asked: bool) -> Result<SettleNext> {
        let stage = Stage { frozen: true, settle_estimate: Some(answer), ..Stage::default() };
        let w = copy_world_at(vec![0x60, 0x00], vec![0x60, 0x00], stage);
        chain::block_on(async {
            let chain = chain::connect(&w.node.url).await?;
            let block = BlockId::number(10);
            let c = tj::read_copy(&chain, w.factory, w.copy, block, tj::Found::Address).await?;
            let pools = Address::with_last_byte(0x90);
            let parents: Vec<(Address, U256)> = (1..=n).map(|id| (pools, U256::from(id))).collect();
            let fit = tj::settle_fit(&chain, None, &c, &parents, 1_000_000, block).await?;
            Ok(settle_next(fit, n, settle_asked, false, 10))
        })
    }

    /// Each answer of the node to the estimate of settle with no parent pool
    /// (STEPS.md section 13.12, the route settle), and what the command then
    /// does. An estimate above the gas cap, and a call failure (the code 3,
    /// revert data, or a message that names a revert, out of gas, a gas
    /// limit or another failure of the call), do not fit: rules step sends
    /// step in the place of settle, and rules settle stops and sends nothing.
    /// Another error answer (for example "header not found" from a node that
    /// does not hold the block, or a time limit that the node reports) gives
    /// "not known": each command stops with the node's message, sends no
    /// step, and sends nothing. No such method, and no answer, stop the
    /// command with an error.
    #[test]
    fn what_follows_each_answer_to_the_estimate_of_settle_with_no_parent_pool() {
        let above: SettleAnswer = |_| Ok(mock::quantity(2_000_000));
        // With no revert data, the reason gives the node's message.
        let no_data = |error: &str| {
            format!("no revert data; the node's message: server returned an error response: error code {error}")
        };
        let does_not_fit: [(SettleAnswer, String); 10] = [
            (above, "its estimate 2000000 is more than the gas cap 1000000".to_string()),
            (|_| Err((-32000, "out of gas".to_string(), None)), no_data("-32000: out of gas")),
            (
                |_| Err((-32000, "invalid opcode: INVALID".to_string(), None)),
                no_data("-32000: invalid opcode: INVALID"),
            ),
            (
                |_| Err((-32000, "gas required exceeds allowance (1000000)".to_string(), None)),
                no_data("-32000: gas required exceeds allowance (1000000)"),
            ),
            (
                |_| Err((-32000, "exceeds block gas limit".to_string(), None)),
                no_data("-32000: exceeds block gas limit"),
            ),
            (|_| Err((-32000, "gas limit too high".to_string(), None)), no_data("-32000: gas limit too high")),
            (|_| Err((3, "execution reverted".to_string(), Some("0x1234".to_string()))), "0x1234".to_string()),
            (|_| Err((3, "execution error".to_string(), None)), no_data("3: execution error")),
            (|_| Err((-32000, "execution reverted".to_string(), None)), no_data("-32000: execution reverted")),
            (|_| Err((-32015, "VM execution error".to_string(), Some("0x1234".to_string()))), "0x1234".to_string()),
        ];
        for n in [0, 1] {
            for (answer, why) in &does_not_fit {
                let answer = *answer;
                let SettleNext::Steps { why: got } = settle_next_of(answer, n, false).unwrap() else {
                    panic!("rules step sends step in the place of settle")
                };
                assert_eq!(got, *why);
                let SettleNext::Stop(error) = settle_next_of(answer, n, true).unwrap() else {
                    panic!("rules settle stops")
                };
                assert_eq!(error, format!("settle with no parent pool does not pass: {why}"));
            }
            let not_known: [(SettleAnswer, &str); 4] = [
                (|_| Err((-32000, "header not found".to_string(), None)), "error code -32000: header not found"),
                (
                    |_| Err((-32000, "execution aborted (timeout = 5s)".to_string(), None)),
                    "error code -32000: execution aborted (timeout = 5s)",
                ),
                (|_| Err((-32015, "VM execution error".to_string(), None)), "error code -32015: VM execution error"),
                (
                    |_| Err((-32015, "VM execution error".to_string(), Some("0x".to_string()))),
                    "error code -32015: VM execution error, data: \"0x\"",
                ),
            ];
            for (answer, message) in not_known {
                let message = format!("server returned an error response: {message}");
                for settle_asked in [false, true] {
                    let SettleNext::Stop(error) = settle_next_of(answer, n, settle_asked).unwrap() else {
                        panic!("the command stops")
                    };
                    assert_eq!(error, settle_not_known(10, &message, settle_asked));
                }
            }
            // No such method, and no JSON-RPC answer: the search stops with
            // an error, and nothing is sent (STEPS.md section 11).
            let errors: [SettleAnswer; 2] = [|_| Err(mock::no_method("eth_estimateGas")), |_| Err(mock::no_answer())];
            for answer in errors {
                for settle_asked in [false, true] {
                    assert!(settle_next_of(answer, n, settle_asked).is_err());
                }
            }
        }
        // With one parent pool, an error answer that is not a call failure
        // to the estimate with that pool is a size that does not fit, and
        // settle with no parent pool is sent when its estimate fits.
        let one: SettleAnswer =
            |k| if k == 0 { Ok(mock::quantity(900_000)) } else { Err((-32000, "header not found".to_string(), None)) };
        let refused = "settle with 1 parent pool does not pass: the node refused its estimate: server returned an error response: error code -32000: header not found";
        let settle = SettleNext::Settle { k: 0, gas: 900_000, refused: Some(refused.to_string()) };
        assert_eq!(settle_next_of(one, 1, false).unwrap(), settle);
        // The memo has a record: rules step stops when settle with no parent
        // pool does not fit, and also when whether it fits is not known.
        let why = "its estimate 2000000 is more than the gas cap 1000000";
        let fit = tj::SettleFit::NoneFits { why: why.to_string() };
        let stop = SettleNext::Stop(format!("settle with no parent pool does not pass: {why}"));
        assert_eq!(settle_next(fit, 0, false, true, 10), stop);
        let fit = tj::SettleFit::NotKnown { message: "header not found".to_string() };
        let stop = SettleNext::Stop(settle_not_known(10, "header not found", false));
        assert_eq!(settle_next(fit, 0, false, true, 10), stop);
        // The error of each command, word for word.
        assert_eq!(
            settle_not_known(10, "header not found", true),
            "the node answered the estimate of settle with no parent pool at block 10 with an error that is not a call failure: header not found; it is not known whether settle with no parent pool fits under the gas cap at that block, so the route does not change, and nothing is sent"
        );
        assert_eq!(
            settle_not_known(10, "header not found", false),
            "the node answered the estimate of settle with no parent pool at block 10 with an error that is not a call failure: header not found; it is not known whether settle with no parent pool fits under the gas cap at that block, so the route does not change, no step is sent in its place, and nothing is sent"
        );
    }

    /// [`tally_run`] with a key and --send, for rules step (`settle_asked`
    /// false) or rules settle with --no-parent (`settle_asked` true), on the
    /// copy of [`copy_world_at`] at the block of the state 10 and the gas cap
    /// 1,000,000. The tally is frozen, begin has not run, the memo has no
    /// record of the key, and the copy's step is 0, so the route is settle.
    /// The node answers each estimate of settle with `answer`. The error as
    /// the command prints it, or none, and the stand-in node.
    fn run_of_a_copy(answer: SettleAnswer, settle_asked: bool) -> (Option<String>, CopyWorld) {
        let (error, _, w) = run_of_a_copy_with(answer, 0, settle_asked);
        (error, w)
    }

    /// [`run_of_a_copy`] with `n` parent pools given to the search of the
    /// settling call, and what the command writes to standard error before
    /// it ends.
    fn run_of_a_copy_with(answer: SettleAnswer, n: usize, settle_asked: bool) -> (Option<String>, String, CopyWorld) {
        let step_estimate: fn(u64) -> mock::Reply =
            |n| if n <= 1 << 20 { Ok(mock::quantity(21_000 + n / 2)) } else { Ok(mock::quantity(2_000_000)) };
        let stage = Stage {
            frozen: true,
            stored_run: true,
            settle_estimate: Some(answer),
            step_estimate: Some(step_estimate),
            ..Stage::default()
        };
        let w = copy_world_at(vec![0x60, 0x00], vec![0x60, 0x00], stage);
        let key = alloy::signers::local::PrivateKeySigner::from_bytes(&B256::repeat_byte(0x42)).unwrap();
        let s = Sending { send: true, key: Some(key), ..Sending::default() };
        let mut err = Vec::new();
        let got = chain::block_on(async {
            let chain = chain::connect(&w.node.url).await?;
            let head = chain::Head { number: 10, timestamp: 1_000, gas_limit: 30_000_000 };
            let c = tj::read_copy(&chain, w.factory, w.copy, BlockId::number(10), tj::Found::Address).await?;
            let pools = Address::with_last_byte(0x90);
            let given = (settle_asked || n > 0).then(|| (1..=n).map(|id| (pools, U256::from(id))).collect());
            let r = Range { from: 0, to: 10, window: None };
            tally_run(&chain, &s, &c, given, &[], r, head, 1_000_000, settle_asked, &mut err).await
        });
        (got.err().map(|e| format!("{e:#}")), String::from_utf8(err).unwrap(), w)
    }

    /// The node refuses the estimate of settle with more parent pools with an
    /// error answer, and settle with fewer fits (STEPS.md sections 11 and
    /// 13.12): the command writes one line to standard error, with the
    /// smallest count that the node refused and the node's message, and sends
    /// settle. With 4 parent pools and forwardInCall 0, the search estimates
    /// the counts 4, 0, 3 and 1.
    #[test]
    fn a_refused_estimate_of_settle_with_more_parent_pools_gives_one_line_on_standard_error() {
        fn refuse(k: usize) -> mock::Reply {
            Err((-32000, format!("header not found ({k})"), None))
        }
        let line = |k: usize| {
            let pools = if k == 1 { "pool" } else { "pools" };
            format!(
                "settle with {k} parent {pools} does not pass: the node refused its estimate: server returned an error response: error code -32000: header not found ({k})\n"
            )
        };
        let cases: [(SettleAnswer, String); 5] = [
            // 4 and 3 are refused, and 1 fits.
            (|k| if k > 1 { refuse(k) } else { Ok(mock::quantity(900_000)) }, line(3)),
            // 4, 3 and 1 are refused, and 0 fits.
            (|k| if k > 0 { refuse(k) } else { Ok(mock::quantity(900_000)) }, line(1)),
            // 4 is refused, 3 is above the gas cap, and 1 fits.
            (
                |k| match k {
                    4 => refuse(k),
                    3 => Ok(mock::quantity(2_000_000)),
                    _ => Ok(mock::quantity(900_000)),
                },
                line(4),
            ),
            // No count is refused: 4 and 3 fail or are above the gas cap.
            (
                |k| match k {
                    4 => Err((3, "execution reverted".to_string(), None)),
                    3 => Ok(mock::quantity(2_000_000)),
                    _ => Ok(mock::quantity(900_000)),
                },
                String::new(),
            ),
            // All 4 fit.
            (|_| Ok(mock::quantity(900_000)), String::new()),
        ];
        for (answer, want) in &cases {
            for settle_asked in [false, true] {
                let (error, err, w) = run_of_a_copy_with(*answer, 4, settle_asked);
                assert_eq!(error, None);
                assert_eq!(err, *want);
                assert!(settle_simulated(&w) && !step_simulated(&w));
                assert_eq!(w.node.methods().iter().filter(|m| *m == "eth_sendRawTransaction").count(), 1);
            }
        }
    }

    /// rules step and rules settle with --send through the stand-in node, at
    /// each kind of answer to the estimate of settle with no parent pool
    /// (STEPS.md section 13.12, the route settle): the whole error, and what
    /// the node receives after that estimate.
    #[test]
    fn rules_step_and_rules_settle_send_nothing_when_the_fit_of_settle_is_not_known() {
        let sends = |w: &CopyWorld| w.node.methods().iter().filter(|m| *m == "eth_sendRawTransaction").count();
        let estimates_of_settle = |w: &CopyWorld| {
            let calls = w.calls.lock().unwrap();
            calls.iter().filter(|(m, _, s)| m == "eth_estimateGas" && *s == ITallyJudge::settleCall::SELECTOR).count()
        };
        let nothing_sent = |w: &CopyWorld| {
            assert_eq!(estimates_of_settle(w), 1);
            assert!(w.step_estimates.lock().unwrap().is_empty());
            assert!(!step_simulated(w) && !settle_simulated(w));
            assert_eq!(sends(w), 0);
        };
        for settle_asked in [false, true] {
            // An error answer that is not a call failure: not known.
            let (error, w) = run_of_a_copy(|_| Err((-32000, "header not found".to_string(), None)), settle_asked);
            let end = if settle_asked {
                "so the route does not change, and nothing is sent"
            } else {
                "so the route does not change, no step is sent in its place, and nothing is sent"
            };
            assert_eq!(
                error.unwrap(),
                format!(
                    "the node answered the estimate of settle with no parent pool at block 10 with an error that is not a call failure: server returned an error response: error code -32000: header not found; it is not known whether settle with no parent pool fits under the gas cap at that block, {end}"
                )
            );
            nothing_sent(&w);
            // No such method.
            let (error, w) = run_of_a_copy(|_| Err(mock::no_method("eth_estimateGas")), settle_asked);
            assert_eq!(
                error.unwrap(),
                format!(
                    "estimating the gas of a call to {}: server returned an error response: error code -32601: the stand-in node has no method eth_estimateGas",
                    w.copy
                )
            );
            nothing_sent(&w);
            // No JSON-RPC answer: after the fixed part, the error of the
            // transport.
            let (error, w) = run_of_a_copy(|_| Err(mock::no_answer()), settle_asked);
            let error = error.unwrap();
            let transport = error.strip_prefix(&format!("estimating the gas of a call to {}: ", w.copy)).unwrap();
            assert!(transport.contains("500") && !transport.contains("error response"), "{error}");
            nothing_sent(&w);
        }
        // A call failure, by its code or by its revert data alone, and an
        // estimate above the gas cap: rules step estimates, simulates and
        // sends step, and rules settle stops and sends nothing.
        let does_not_fit: [(SettleAnswer, &str); 3] = [
            (
                |_| Err((3, "execution error".to_string(), None)),
                "no revert data; the node's message: server returned an error response: error code 3: execution error",
            ),
            (|_| Err((-32015, "VM execution error".to_string(), Some("0x1234".to_string()))), "0x1234"),
            (|_| Ok(mock::quantity(2_000_000)), "its estimate 2000000 is more than the gas cap 1000000"),
        ];
        for (answer, why) in does_not_fit {
            let (error, w) = run_of_a_copy(answer, false);
            assert_eq!(error, None);
            assert!(!w.step_estimates.lock().unwrap().is_empty());
            assert!(step_simulated(&w) && !settle_simulated(&w));
            assert_eq!((estimates_of_settle(&w), sends(&w)), (1, 1));
            let (error, w) = run_of_a_copy(answer, true);
            assert_eq!(error.unwrap(), format!("settle with no parent pool does not pass: {why}"));
            nothing_sent(&w);
        }
        // An estimate within the gas cap: each command sends settle.
        for settle_asked in [false, true] {
            let (error, w) = run_of_a_copy(|_| Ok(mock::quantity(900_000)), settle_asked);
            assert_eq!(error, None);
            assert!(w.step_estimates.lock().unwrap().is_empty());
            assert!(settle_simulated(&w) && !step_simulated(&w));
            assert_eq!(sends(&w), 1);
        }
        // The line before step is sent in the place of settle, word for word.
        assert_eq!(
            settle_in_steps_line("0x1234"),
            "settle with no parent pool does not pass under the gas cap (0x1234): the run goes on in steps"
        );
    }

    /// rules step with --send, when the first step runs out of gas and the
    /// node refuses the second one, gives no answer to its send, or already
    /// holds it: the command ends with the words for that case, and sends no
    /// third transaction. After a refusal it can be run again at once; the
    /// receipt of a transaction that may have been sent is looked for first.
    #[test]
    fn a_step_after_one_that_ran_out_of_gas_ends_the_command_when_its_send_fails() {
        const AGAIN: &str = "Run rules step again: it reads where the run is and sizes the step from there";
        const LOOK: &str = "Look for the receipt of this transaction before you run the command again";
        let refused: fn() -> mock::Reply = || {
            Err((-32000, "insufficient funds for gas * price + value: address 0x11 have 1 want 2".to_string(), None))
        };
        let held: fn() -> mock::Reply = || Err((-32000, "already known".to_string(), None));
        for (second_send, start, middle, end) in [
            (
                refused,
                "the node refused the transaction, so it was not sent; the node's message: ",
                "insufficient funds",
                AGAIN,
            ),
            (
                || Err(mock::no_answer()),
                "transaction 0x",
                " may have been sent: no transaction hash or HTTP 2xx JSON-RPC error was returned: ",
                LOOK,
            ),
            (
                held,
                "transaction 0x",
                " was sent, and its receipt is not known: the node already holds the transaction: ",
                LOOK,
            ),
        ] {
            let stage = Stage {
                frozen: true,
                stored_run: true,
                settle_estimate: Some(|_| Ok(mock::quantity(2_000_000))),
                step_estimate: Some(|n| Ok(mock::quantity(if n <= 1 << 20 { 21_000 + n / 2 } else { 2_000_000 }))),
                second_send: Some(second_send),
                ..Stage::default()
            };
            let w = copy_world_at(vec![0x60, 0x00], vec![0x60, 0x00], stage);
            let key = alloy::signers::local::PrivateKeySigner::from_bytes(&B256::repeat_byte(0x42)).unwrap();
            let s = Sending { send: true, key: Some(key), ..Sending::default() };
            let error = chain::block_on(async {
                let chain = chain::connect(&w.node.url).await?;
                let head = chain::Head { number: 10, timestamp: 1_000, gas_limit: 30_000_000 };
                let c = tj::read_copy(&chain, w.factory, w.copy, BlockId::number(10), tj::Found::Address).await?;
                let r = Range { from: 0, to: 10, window: None };
                tally_run(&chain, &s, &c, None, &[], r, head, 1_000_000, false, &mut Vec::new()).await
            })
            .unwrap_err();
            let error = format!("{error:#}");
            assert!(error.starts_with(start) && error.contains(middle) && error.ends_with(end), "{error}");
            assert_eq!(error.contains(AGAIN), end == AGAIN, "{error}");
            let sends = w.node.params_of("eth_sendRawTransaction");
            assert_eq!(sends.len(), 2, "{error}");
            if end == LOOK {
                let raw = form::unhex(sends[1][0].as_str().unwrap()).unwrap();
                assert!(error.contains(&hex32(&form::keccak256(&raw))), "{error}");
            }
        }
    }

    /// The line on the forward window with --no-parent: printed when the run
    /// ends Final, and not when it ends Undecided, with --parent, or with
    /// --pools (STEPS.md section 13.12, the route settle).
    #[test]
    fn the_line_on_the_forward_window_with_no_parent() {
        let fin = tj::End::Final { verdict: 0, outcome: 1 };
        let undecided = tj::End::Undecided { cause: 0 };
        let one = [(Address::with_last_byte(0x90), U256::from(1u8))];
        assert!(no_parent_left(Some(&[]), fin));
        assert!(!no_parent_left(Some(&[]), undecided));
        assert!(!no_parent_left(Some(&one), fin));
        assert!(!no_parent_left(None, fin));
    }

    /// The lines after the payment lines of a settling call (STEPS.md
    /// section 13.12): first, whether or not begin has run, the line on a
    /// call that ends the run first; then, before begin, the record line
    /// when the memo has no record of the key, and the line on a first step
    /// call when the memo has no record of the key or m is above
    /// memoCheckMaxEntries; after begin, no other line.
    #[test]
    fn the_lines_before_a_settling_call() {
        let key = B256::repeat_byte(5);
        let ended = "if a step call or a settling call runs before this call and ends the run, this call reverts and is paid nothing";
        assert_eq!(SETTLE_REVERT_LINE, ended);
        let ended = ended.to_string();
        let record = format!(
            "if another call writes a record of the key {key} before this settling call runs, and the copy is still in the phase None when this call runs, the run is paid MemoHit and MemoCheck in place of the printed units of the run when begin has still not run, or when a first step call runs begin before this settling call and finds that record with m at most memoCheckMaxEntries"
        );
        let first_step = format!(
            "a first step call that runs begin before the settling call runs makes the settling call paid nothing for the run, when the memo has no record of the key {key} at the time that the first step call runs, or when m is above memoCheckMaxEntries, and the copy is still in the phase None at the time that the settling call runs"
        );
        assert_eq!(settle_record_line(key), record);
        assert_eq!(settle_first_step_line(key), first_step);
        let shape = |begun: bool, recorded: bool, m: u64| tj::SettleCallShape {
            begun,
            first_step_found: false,
            recorded,
            steps: 10,
            answer_words: 1,
            m: U256::from(m),
            parents: 0,
        };
        // memoCheckMaxEntries 9. Before begin:
        // no record, m at most the limit (and at the limit);
        let both = vec![ended.clone(), record.clone(), first_step.clone()];
        assert_eq!(settle_before_lines(&shape(false, false, 2), 9, key), both);
        assert_eq!(settle_before_lines(&shape(false, false, 9), 9, key), both);
        // no record, m above the limit;
        assert_eq!(settle_before_lines(&shape(false, false, 10), 9, key), both);
        // a record, m at most the limit: the line on a call that ends the
        // run first alone;
        assert_eq!(settle_before_lines(&shape(false, true, 2), 9, key), vec![ended.clone()]);
        assert_eq!(settle_before_lines(&shape(false, true, 9), 9, key), vec![ended.clone()]);
        // a record, m above the limit: that line and the line on a first
        // step call.
        assert_eq!(settle_before_lines(&shape(false, true, 10), 9, key), vec![ended.clone(), first_step.clone()]);
        // After begin, in each of the four cases: the line on a call that
        // ends the run first alone.
        for (recorded, m) in [(false, 2), (false, 10), (true, 2), (true, 10)] {
            assert_eq!(settle_before_lines(&shape(true, recorded, m), 9, key), vec![ended.clone()]);
        }
        // memoCheckMaxEntries 0 and m 0: m is not above the limit.
        assert_eq!(settle_before_lines(&shape(false, true, 0), 0, key), vec![ended]);
    }

    /// The lines after the payment of a step call (STEPS.md section 13.12,
    /// "The payment of a step call"): on a first step call, the line on a
    /// memo record when the call checks the memo, and the line on a step
    /// call that runs begin first, whatever m is, in the form that names a
    /// record of the key when the call checks the memo and in the form
    /// without it when m is above memoCheckMaxEntries; on a step call after
    /// the first, the line on another step call that runs first.
    #[test]
    fn the_lines_on_a_record_and_on_another_step_call_before_a_step_call() {
        let key = B256::repeat_byte(5);
        let record = memo_record_line(key, 7);
        let start = format!(
            "if a step call or a settling call runs before this call and ends the run, this call reverts and is paid nothing. Otherwise, if another step call runs begin before this call, this call runs as a later step call and does not do the work of the first step call. As a later step call, it is paid no Begin, AnswerWords or MemoCheck. If the step call that ran begin found a record of the key {key}, this call is paid nothing for the run. If that earlier call did not find a record, this call is paid EvalSteps for the steps it runs, and StepCall when it ends the run or runs at least 1 step and at least stepCallMinSteps steps"
        );
        let start_unchecked = "if a step call or a settling call runs before this call and ends the run, this call reverts and is paid nothing. Otherwise, if another step call runs begin before this call, this call runs as a later step call and does not do the work of the first step call. As a later step call, it is paid no Begin, AnswerWords or MemoCheck. Instead, it is paid EvalSteps for the steps it runs, and StepCall when it ends the run or runs at least 1 step and at least stepCallMinSteps steps".to_string();
        assert_eq!(step_start_line(true, key), start);
        assert_eq!(step_start_line(false, key), start_unchecked);
        assert_eq!(
            record,
            format!(
                "the first step call is paid nothing when the memo has a record of the key {key} at the time that the call runs: the read of recordOf at block 7 does not show a record that another sender's call writes after that block, in the block of the first step call or in a block before it"
            )
        );
        // A first step call that checks the memo (m at most
        // memoCheckMaxEntries): the record line, then the line on a step
        // call that runs begin first.
        assert_eq!(step_before_lines(true, true, 0, key, 7), vec![record.clone(), start.clone()]);
        // A first step call that makes no check of the memo (m above
        // memoCheckMaxEntries): that line alone, in the form without a
        // record of the key.
        assert_eq!(step_before_lines(true, false, 30, key, 7), vec![start_unchecked.clone()]);
        // A step call after the first: the line on another step call that
        // runs first alone, with the size of the call, whatever m is.
        let later = "if a step call or a settling call runs before this call and ends the run, this call reverts and is paid nothing. Otherwise, another step call that runs before this call can leave fewer steps of the run. When the remaining steps are at most 30, the size of this call, and this call does not run out of its gas limit, this call runs those steps and ends the run. It is then paid EvalSteps for those steps and StepCall";
        assert_eq!(later_step_line(30), later);
        assert_eq!(step_before_lines(false, true, 30, key, 7), vec![later.to_string()]);
        assert_eq!(step_before_lines(false, false, 30, key, 7), vec![later.to_string()]);
    }
}
