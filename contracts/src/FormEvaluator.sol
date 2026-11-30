// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.38;

import {IFormEvaluator} from "./IFormEvaluator.sol";
import {IFormStore} from "./IFormStore.sol";
import {Slots} from "./eval/Slots.sol";
import {Group} from "./eval/Group.sol";
import {Machine, Runs} from "./eval/Machine.sol";
import {Step, Ctx} from "./eval/Step.sol";
import {Arena} from "./eval/Arena.sol";
import {Values} from "./eval/Values.sol";

/// @title The shared evaluator of stored BendTT definitions
/// @notice It runs the machine of `MACHINE.md` over the definitions of one
/// `IFormStore`, fixed at construction. `IFormEvaluator` gives what each call
/// does. The libraries under `eval/` keep the state and do the steps:
///
/// - `Slots`: where a run, its stack and the node graph are kept.
/// - `Values`: the values, dead terms and environment cells, as nodes of a
///   hash-consed node graph, with the data flag in each reference.
/// - `Env`: environments as chains of cells with skip pointers.
/// - `Machine` (`Runs` and `Frames`): a run's mode, its stack of frames and
///   the spine of a walk.
/// - `Group`: reading a stored group from its code.
/// - `Step`: the rows of `MACHINE.md` section 5, the expansion of the lazy
///   values (section 7) and the end of a run (section 8).
/// - `Arena`: where a `run` call keeps the nodes and frames its steps make
///   (memory), and the flush that writes to storage, at the end of the call
///   and when the arena reaches `Arena.LIMIT`, those that the saved state
///   reaches. `evaluate` uses no arena.
///
/// No function reads the gas that is left, the time or the block, and no
/// function calls itself: every walk over a structure is an explicit loop.
contract FormEvaluator is IFormEvaluator {
    IFormStore internal immutable STORE;

    /// `store_` must enforce the checks of `FORMAT.md` section 12.1 (including
    /// section 6 decoding) before keeping any group: the evaluator relies on
    /// those checks for child offsets (`Group._child`) and termination.
    constructor(IFormStore store_) {
        STORE = store_;
    }

    /// @inheritdoc IFormEvaluator
    function formStore() external view returns (IFormStore) {
        return STORE;
    }

    /// @inheritdoc IFormEvaluator
    function begin(uint256 runId, bytes32 entryKey, uint256 argument, RunLabels calldata labels) external {
        (address code, uint32 position) = Group.find(STORE, entryKey);
        if (code == address(0)) revert UnknownKey(entryKey);
        uint256 base = Slots.runBase(msg.sender, runId);
        if (Runs.statusAt(false, base) != Runs.NONE) revert AlreadyBegun(runId);
        Machine memory m = Runs.open(false, base);
        Runs.start(m, Group.bodyRoot(code, position), entryKey, argument, labels);
    }

    /// @inheritdoc IFormEvaluator
    function seal(uint256 runId, uint256 count) external {
        uint256 base = Slots.runBase(msg.sender, runId);
        uint8 status = Runs.statusAt(false, base);
        if (status == Runs.NONE) revert NotBegun(runId);
        if (status != Runs.BEGUN) revert AlreadySealed(runId);
        Runs.seal(false, base, count);
    }

    /// @inheritdoc IFormEvaluator
    /// @dev It does exactly the smaller of `maxSteps` and the steps left
    /// (`MACHINE.md` section 10), and writes the state back only when it did
    /// a step. The part labels come from `partLabels` of the caller, the
    /// run's owner. The steps keep the nodes and frames they make in an
    /// arena in memory (`Arena`), opened after `m` and `c` so that both are
    /// below it. At the end, the flush writes the nodes and frames that the
    /// saved state reaches and replaces the mode's reference by a stored
    /// one; only then does `Runs.save` write the head of the run, so that no
    /// memory reference reaches storage. Everything is in the layout of
    /// `Slots`.
    function run(uint256 runId, uint256 maxSteps) external returns (RunStatus status, bytes32 result, uint256 done) {
        uint256 base = Slots.runBase(msg.sender, runId);
        uint8 st = Runs.statusAt(false, base);
        if (st == Runs.NONE) revert NotBegun(runId);
        if (st == Runs.BEGUN) revert NotSealed(runId);
        Machine memory m = Runs.open(false, base);
        Ctx memory c = Ctx({store: STORE, owner: msg.sender, fromCalldata: false, parts: 0});
        Arena.open(m);
        done = Step.many(m, c, maxSteps);
        if (done != 0) {
            // The flush first, then the head: the order matters.
            Arena.flush(m);
            Runs.save(m);
        }
        (status, result) = _outcome(m);
    }

    /// @inheritdoc IFormEvaluator
    /// @dev The run is kept in transient storage (EIP-1153) at the base slot
    /// `Slots.EVALUATE`, and the nodes it makes are in transient storage too.
    /// Two calls in one transaction do not affect each other: the start
    /// writes every word of the run, a push writes both words of a frame, and
    /// a frame above the depth is never read; a node is found by its content,
    /// so a node that an earlier call made has the content that this call
    /// gives it. Nothing is kept in storage, so every view reads the same
    /// before and after the call.
    function evaluate(bytes32 entryKey, uint256 argument, RunLabels calldata labels, bytes32[3][] calldata parts)
        external
        returns (RunStatus status, bytes32 result, uint256 steps)
    {
        Machine memory m = _startPreview(entryKey, argument, labels, parts.length);
        uint256 at;
        assembly ("memory-safe") {
            at := parts.offset
        }
        Ctx memory c = Ctx({store: STORE, owner: address(0), fromCalldata: true, parts: at});
        steps = Step.many(m, c, type(uint256).max);
        (status, result) = _outcome(m);
    }

    /// @inheritdoc IFormEvaluator
    function stateOf(address owner, uint256 runId) external view returns (RunState memory) {
        return Runs.state(false, Slots.runBase(owner, runId));
    }

    /// Begins and seals the run of `evaluate` in transient storage, as
    /// `begin` and `seal` do in storage, and returns it with the status
    /// Running.
    function _startPreview(bytes32 entryKey, uint256 argument, RunLabels calldata labels, uint256 count)
        private
        returns (Machine memory m)
    {
        (address code, uint32 position) = Group.find(STORE, entryKey);
        if (code == address(0)) revert UnknownKey(entryKey);
        uint256 base = uint256(Slots.EVALUATE);
        m.tr = true;
        m.sp = Values.TRANSIENT;
        m.base = base;
        Runs.start(m, Group.bodyRoot(code, position), entryKey, argument, labels);
        Runs.seal(true, base, count);
        m.status = Runs.RUNNING;
    }

    /// The status of `m`, and its result: the label hash when Value, 0
    /// otherwise.
    function _outcome(Machine memory m) private pure returns (RunStatus status, bytes32 result) {
        status = RunStatus(m.status);
        if (m.status == Runs.VALUE) result = m.r;
    }
}
