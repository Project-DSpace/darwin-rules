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

use sender::abi::{self, IBundleJudgeV3, IERC20, IFormStore, IPools};
use sender::chain::{self, Chain, payment};
use sender::config::{ConfigV3, parse_address, parse_b256, parse_u256};
use sender::forms::{self, Loaded};
use sender::instance::{self, Due, Fit, Pins, Range, State};
use sender::parts::{self, Known};
use sender::tx::{self, Outcome, Sending};
use sender::{labels, pools, with_kernel_stack};

#[derive(Parser)]
#[command(
    name = "rules",
    version,
    about = "Encode, check, store and run BendTT forms, and settle a BundleJudgeV3 instance in steps"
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
    Step(StepArgs),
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
    /// A Pools contract: show the parent pools of a Final instance on it.
    #[arg(long)]
    pools: Option<String>,
    #[command(flatten)]
    pins: PinArgs,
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
    pins: PinArgs,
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
                        "stepped: {} evaluator steps, run status {}",
                        e.steps,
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
                }
            }
        }
    }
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
    let mut lines = vec![format!("the pools of the {} known parts, at block {block}:", known.len())];
    lines.extend(pools::part_pool_lines(&known.parts, &got, instance));
    lines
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
                "warning: the code of group {i} is {code} bytes, more than the cap of {cap} bytes; a store on that chain cannot keep it"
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
        bail!("{refused} of {} groups are refused", l.groups.len());
    }
    Ok(())
}

fn typecheck(a: ReadArgs) -> Result<()> {
    let l = chain::block_on(read_any(&a.form, &a.stored))?;
    let n = l.groups.len();
    let groups = l.groups;
    match with_kernel_stack(move || form::typecheck_form(&groups))? {
        Ok(()) => {
            println!("every member of the {n} groups passes Bend's type check");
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
        println!("the run is not finished after {} steps", r.steps);
    }
    Ok(())
}

async fn eval_instance(a: &EvalArgs, inst: &str) -> Result<()> {
    let rpc = a.stored.rpc.as_deref().ok_or_else(|| anyhow!("--instance requires --rpc"))?;
    let steps = a.steps.as_deref().ok_or_else(|| {
        anyhow!("eval --instance requires --steps: the number of steps to run past the instance's step count, or all")
    })?;
    let chain = chain::connect(rpc).await?;
    // The state, the labels of the recorded parts and the stored definitions
    // are read at the one block `head`.
    let (state, r, head) = state_and_range(&chain, address_flag(inst, "--instance")?, a.pins.pins()?, &a.range).await?;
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
        println!("the run is not finished after {} steps", reference.steps);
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
    let (state, r, head) =
        state_and_range(&chain, address_flag(&a.instance, "--instance")?, a.pins.pins()?, &a.range).await?;
    let known = instance::published(&chain, &state, r).await?;
    let doc = if known.whole {
        parts::file_json(&known.parts)
    } else {
        eprintln!(
            "{} parts are published; the rest of the list is not published yet, so the file has no partsHead",
            known.len()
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
            "waiting to be published: {published} parts are published and read, and the rest of the list is not published; give --parts with the whole list to publish it"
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
    format!("{name} of {size} parts from index {from}")
}

/// The name of a `step` transaction with `maxSteps` equal to `size`, as the
/// size search prints it.
fn step_text(size: u64) -> String {
    format!("step({size})")
}

/// The line for a size whose estimate the node refused with an error
/// answer: `what` names the transaction of that size, and `message` is the
/// node's message with no full URL of the node.
fn refused_text(what: &str, message: &str) -> String {
    format!("{what} does not pass: the node refused its estimate: {message}")
}

/// Why the smallest size does not fit: its revert data, its estimate above
/// `gas_cap`, or the message of the node's error answer.
fn fails_why(revert: Option<Bytes>, gas: Option<u64>, refused: Option<String>, gas_cap: u64) -> String {
    match (revert, gas, refused) {
        (Some(r), _, _) => tx::describe(&r),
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
        Fit::Fails { size, revert, gas, refused } => {
            let why = fails_why(revert, gas, refused, gas_cap);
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
                Fit::Fails { size, revert, gas, refused } => {
                    let why = fails_why(revert, gas, refused, gas_cap);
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
                    "the reference evaluator finds {} steps in the whole run, and the instance has run {done} and is still Running: the stored definitions or the labels differ from the reference's",
                    reference.steps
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
                    "this step does the last {does} steps of the run, {} in all: the instance becomes {end}",
                    reference.steps
                );
            } else {
                println!("the run goes on after this step: the reference is not finished after {upto} steps");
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
            bail!("{e:#}. Run rules step again: it reads where the run is and sizes the step from there");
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

/// The line after a mined `step(size)` that ran out of gas, when the next
/// step has at most `next` steps.
fn halved_text(size: u64, next: u64) -> String {
    format!(
        "step({size}) ran out of gas: the step is sized again at a new latest block with at most {next} steps, and sent"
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
    // The ABI does not show in which epoch a share is, so the line says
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
                println!("code at {at}: {} bytes", code.len());
            }
        }
        None if found.is_none() => bail!("give --creation-code with --token, --fee-ppm and --fee-recipient, or --rpc"),
        None => {}
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use clap::CommandFactory;

    /// The long help of a command, with every run of white space made one
    /// space, so that a sentence can be found whatever the line width.
    fn help(name: &str) -> String {
        let mut cli = Cli::command();
        let text = cli.find_subcommand_mut(name).expect("the command exists").render_long_help().to_string();
        text.split_whitespace().collect::<Vec<_>>().join(" ")
    }

    #[test]
    fn the_flags_are_consistent() {
        Cli::command().debug_assert();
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
                "publishParts of 1 parts from index 0 does not pass: the node refused the estimate of the smallest transaction: {m}"
            )
        );
        assert_eq!(
            fails_text(&step_text(1), &why, None),
            format!("step(1) does not pass: the node refused the estimate of the smallest transaction: {m}")
        );
        // The smallest size is above the gas cap, and the node refused the
        // estimate of a larger size: the error gives both.
        let why = fails_why(None, Some(1200), None, 1000);
        assert_eq!(why, "its estimate 1200 is more than the gas cap 1000");
        let also = refused_text(&chunk_text("readParts", 4, 5), m);
        assert_eq!(
            fails_text(&chunk_text("readParts", 1, 5), &why, Some(&also)),
            format!(
                "readParts of 1 parts from index 5 does not pass: its estimate 1200 is more than the gas cap 1000; readParts of 4 parts from index 5 does not pass: the node refused its estimate: {m}"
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
        let step = help("step");
        assert!(step.contains("sizes the step again with at most n halved (rounded up), and sends it"), "{step}");
        assert!(step.contains("This repeats down to one step"), "{step}");
    }

    #[test]
    fn the_store_cap_flag_names_the_no_revert_data_case() {
        let store = help("store");
        assert!(store.contains("When the simulation of a store gives no revert data"), "{store}");
    }
}
