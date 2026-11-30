//! The ABI fragments that the step sender uses: the calls, views, events
//! and errors of `STEPS.md`, and the two gas views of the gas information
//! contract of an Arbitrum chain (`IArbGasInfo`), and no others.
//!
//! Enum values are written as `uint8`, which is how the ABI encodes an
//! enum, so every selector and event topic is the one the contracts give.
//! The struct `ConfigV3` has more fields than the ABI code of the `sol!`
//! macro takes in one tuple, so [`crate::config`] encodes and decodes it,
//! with the calls `config()` and `addressOf(c)`.

#![allow(missing_docs)]
#![allow(clippy::too_many_arguments)]

use alloy::sol;

sol! {
    #![sol(all_derives)]

    /// A part: a pool on a Pools contract, the 32-byte value that must
    /// equal the pool's content, and two 32-byte words.
    struct Part {
        address pools;
        uint256 id;
        bytes32 claim;
        bytes32 kind;
        bytes32 qualifier;
    }

    /// A part as the instance read it.
    struct PartView {
        uint8 stage;
        uint8 outcome;
        bool settled;
        uint64 lock;
        uint64 ruleBy;
    }

    /// The five run labels, each a label hash.
    struct RunLabels {
        bytes32 cell;
        bytes32 end;
        bytes32 record;
        bytes32 zero;
        bytes32 succ;
    }

    /// The state of a run of the form evaluator.
    struct RunState {
        uint8 status;
        bytes32 entryKey;
        uint256 argument;
        RunLabels labels;
        uint256 count;
        uint256 steps;
        bytes32 result;
    }

    /// Where the stepped route of an instance stands.
    struct Progress {
        uint256 published;
        bytes32 publishCursor;
        uint256 read;
        bytes32 readCursor;
        uint8 run;
        uint256 steps;
        uint8 cause;
        uint256 causeIndex;
    }

    /// A pool, as `pool(id)` returns it.
    struct Pool {
        address judge;
        uint64 lock;
        uint8 outcome;
        address yesOnly;
        uint64 ruleBy;
        address noOnly;
        uint128 yes;
        uint128 no;
        uint128 judgeFee;
        uint128 stakeMin;
        uint128 remaining;
        uint128 basis;
        bytes32 space;
        bytes32 rules;
        bytes32 content;
    }

    interface IFormStore {
        event Stored(bytes32 indexed key, address indexed code, uint32 position);
        error Refused(uint8 code, uint256 at);
        error NotCreated();
        function store(bytes calldata group) external returns (bytes32[] memory keys);
        function stored(bytes32 key) external view returns (bool);
        function codeOf(bytes32 key) external view returns (address code, uint32 position);
    }

    interface IFormEvaluator {
        error UnknownKey(bytes32 key);
        error AlreadyBegun(uint256 runId);
        error NotBegun(uint256 runId);
        error AlreadySealed(uint256 runId);
        error NotSealed(uint256 runId);
        function stateOf(address owner, uint256 runId) external view returns (RunState memory);
        function formStore() external view returns (address);
    }

    interface IBundleJudgeV3 {
        event PartRead(uint256 indexed index, uint8 stage, uint8 outcome, bool settled, uint64 lock, uint64 ruleBy);
        event Forwarded(address indexed pools, uint256 indexed id, uint8 outcome, bytes32 reasons, uint256 fee);
        event PartPublished(uint256 indexed index, Part part);
        event Stepped(address indexed sender, uint256 steps, uint8 status);
        event Ended(uint8 phase, uint8 cause, uint256 index, bytes32 result);
        event Funded(bytes32 indexed fund, address indexed funder, uint256 amount);
        event StepPaid(bytes32 indexed fund, address indexed to, uint8 what, uint256 units, uint256 amount);
        event Withdrawn(bytes32 indexed fund, address indexed funder, uint256 amount);

        error BadConfig(uint8 code);
        error WrongRoute();
        error WrongPhase(uint8 now_);
        error NotThisJudge();
        error NotThisClaim();
        error NotDecided();
        error WrongEvaluatorCode();
        error EvaluatorDelegated();
        error EvaluatorFailed(bytes data);
        error ChunkMismatch(uint256 cursor);
        error AllRead();
        error NotAllRead();
        error NoSuchPart(uint256 index);
        error NoShares();

        function publishParts(Part[] calldata chunk, bytes32 tail) external;
        function readParts(Part[] calldata chunk, bytes32 tail) external;
        function step(uint256 maxSteps) external;
        function partLabels(uint256 index) external view returns (bytes32 kind, bytes32 qualifier, bytes32 verdict);
        function progress() external view returns (Progress memory);
        function forward(address pools, uint256 id) external;
        function fund(uint256 amount) external;
        function withdraw() external returns (uint256 amount);
        function fundForward(address pools, uint256 id, uint256 amount) external;
        function withdrawForward(address pools, uint256 id) external returns (uint256 amount);
        function fundOf(address funder) external view returns (uint256);
        function fundBalance() external view returns (uint256);
        function forwardFundOf(address pools, uint256 id, address funder) external view returns (uint256);
        function forwardBalance(address pools, uint256 id) external view returns (uint256);
        function token() external view returns (address);
        function configHash() external view returns (bytes32);
        function phase() external view returns (uint8);
        function verdict() external view returns (uint256);
        function reasons() external view returns (bytes32);
        function snapshotHash() external view returns (bytes32);
        function feeTo() external view returns (address);
    }

    interface IBundleJudgeV3Factory {
        function token() external view returns (address);
    }

    interface IPools {
        event PoolOpened(
            uint256 indexed id,
            bytes32 indexed space,
            address indexed opener,
            bytes32 rules,
            bytes32 content,
            address judge,
            uint64 lock,
            uint64 ruleBy,
            uint128 judgeFee,
            uint128 stakeMin,
            address yesOnly,
            address noOnly,
            bytes32 termsHash
        );
        error NoSuchProposition(uint256 id);
        error NotJudge();
        error BadRuling();
        error AlreadyRuled();
        error TooEarly(uint64 from);
        error TooLate(uint64 until);
        error AlreadyPaid();
        error NothingOwed();
        function claim(uint256 id, address staker) external returns (uint256 paid);
        function pool(uint256 id) external view returns (Pool memory);
        function stage(uint256 id) external view returns (uint8);
        function claimable(uint256 id, address staker) external view returns (uint256);
    }

    interface IERC20 {
        function approve(address spender, uint256 amount) external returns (bool);
        function allowance(address owner, address spender) external view returns (uint256);
        function balanceOf(address owner) external view returns (uint256);
    }

    /// The gas information contract that every Arbitrum chain has at the
    /// address `0x6c` ([`ARB_GAS_INFO`]). `getMaxTxGasLimit` is the most
    /// gas that one transaction may use; chains from ArbOS version 50 have
    /// it. The third value of `getGasAccountingParams` is the most gas that
    /// one block may use; every Nitro chain has it.
    interface IArbGasInfo {
        function getMaxTxGasLimit() external view returns (uint256);
        function getGasAccountingParams() external view returns (uint256, uint256, uint256);
    }
}

/// The address of the gas information contract of an Arbitrum chain
/// ([`IArbGasInfo`]). On a chain without it, no code is at this address.
pub const ARB_GAS_INFO: alloy::primitives::Address =
    alloy::primitives::address!("000000000000000000000000000000000000006c");

/// The names of the phases of an instance, by number.
pub const PHASES: [&str; 5] = ["None", "Submitted", "Challenged", "Final", "Undecided"];
/// The names of the routes, by number.
pub const ROUTES: [&str; 3] = ["Package", "Evaluator", "Stepped"];
/// The names of `RunStatus`, by number.
pub const RUN_STATUSES: [&str; 5] = ["None", "Begun", "Running", "Value", "Stuck"];
/// The names of `EndCause`, by number.
pub const END_CAUSES: [&str; 8] =
    ["None", "SelfPart", "NotThisClaim", "NoReading", "UnknownWord", "Stuck", "Unruled", "Unmapped"];
/// The names of a pool's outcomes, by number.
pub const OUTCOMES: [&str; 4] = ["None", "Yes", "No", "Void"];
/// The names of a pool's stages, by number.
pub const STAGES: [&str; 5] = ["Open", "Locked", "Unopposed", "Ruled", "TimedOut"];
/// The names of `PaidFor`, by number.
pub const PAID_FOR: [&str; 3] = ["PartsRead", "EvalSteps", "Forward"];

/// The phase `Final`.
pub const PHASE_FINAL: u8 = 3;
/// The phase `Undecided`.
pub const PHASE_UNDECIDED: u8 = 4;
/// The route `Stepped`.
pub const ROUTE_STEPPED: u8 = 2;
/// `RunStatus.None`, `Begun`, `Running`, `Value` and `Stuck`.
pub const RUN_NONE: u8 = 0;
pub const RUN_BEGUN: u8 = 1;
pub const RUN_RUNNING: u8 = 2;

/// The name of a number in a list of names, or the number itself when the
/// list has no name for it.
pub fn name_of(names: &[&str], n: u8) -> String {
    names.get(usize::from(n)).map_or_else(|| n.to_string(), |s| (*s).to_string())
}
