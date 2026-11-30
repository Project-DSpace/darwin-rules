// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.38;

import {IFormStore} from "../../src/IFormStore.sol";
import {FormEvaluator} from "../../src/FormEvaluator.sol";
import {Slots} from "../../src/eval/Slots.sol";
import {Machine, Runs, ARENA_FRAME_BELOW} from "../../src/eval/Machine.sol";
import {Step, Ctx} from "../../src/eval/Step.sol";
import {Arena} from "../../src/eval/Arena.sol";

/// The caller of `ArenaProbe.runProbe` with the hook on: called right after
/// each flush in the middle of the call, before the next step.
interface IArenaHook {
    /// `steps` is the run's step count, `mode`, `r` and `depth` are the
    /// state that the flush saved (`r` with its stored reference), and
    /// `digest` is `ArenaProbe.digest` of the state taken just before the
    /// flush, with the frames as they were in the arena and in their slots.
    function afterMidFlush(uint256 runId, uint256 steps, uint8 mode, bytes32 r, uint256 depth, bytes32 digest) external;
}

/// A test harness: the evaluator, with one more function, `runProbe`, that
/// does what `run` does and reports what the arena did. Its step loop is the
/// loop of `Step` for a call with an arena, line for line: the reserve set
/// before each step, the check of the reserve after it, and the flush in the
/// middle of the call when the arena holds `Arena.LIMIT` bytes or more and
/// the call has steps left. To that loop it adds only reads and writes of
/// memory below the arena, reads of the gas left, and the hook. So the steps,
/// the flushes and the storage they write are those of `run`; the tests
/// compare the two.
contract ArenaProbe is FormEvaluator {
    /// The most flushes in the middle of one call that a report holds.
    uint256 internal constant MAX_FLUSHES = 64;

    /// The meta bits of a reference without the memory tag (`Arena`).
    uint256 internal constant META = ~uint256((1 << 208) - 1) & ~uint256(1 << 247);

    struct Report {
        uint256 status;
        bytes32 result;
        uint256 done;
        /// The bytes that each step of the call added to the arena, two
        /// bytes a step (big-endian), for the first `cap` steps.
        bytes growth;
        /// For each flush in the middle of the call: the step count after
        /// which it ran, and the gas left just before and just after it.
        uint256 flushes;
        uint256[] flushAt;
        uint256[] flushGasStart;
        uint256[] flushGasEnd;
        /// The gas left at the start of `runProbe`, and just before and just
        /// after the flush at the end of the call (0 when no step was done).
        uint256 gasEntry;
        uint256 gasEndFlushStart;
        uint256 gasEndFlushEnd;
    }

    constructor(IFormStore store_) FormEvaluator(store_) {}

    /// `run`, with a report. `cap` is the number of steps whose growth is
    /// kept; `hook` makes the probe call `IArenaHook.afterMidFlush` on the
    /// caller after each flush in the middle of the call.
    function runProbe(uint256 runId, uint256 maxSteps, uint256 cap, bool hook) external returns (Report memory rep) {
        rep.gasEntry = gasleft();
        uint256 base = Slots.runBase(msg.sender, runId);
        uint8 st = Runs.statusAt(false, base);
        if (st == Runs.NONE) revert NotBegun(runId);
        if (st == Runs.BEGUN) revert NotSealed(runId);
        Machine memory m = Runs.open(false, base);
        Ctx memory c = Ctx({store: STORE, owner: msg.sender, fromCalldata: false, parts: 0});
        // Everything the report holds is allocated here, below the arena.
        rep.growth = new bytes(2 * cap);
        rep.flushAt = new uint256[](MAX_FLUSHES);
        rep.flushGasStart = new uint256[](MAX_FLUSHES);
        rep.flushGasEnd = new uint256[](MAX_FLUSHES);
        Arena.open(m);
        uint256 done = _many(m, c, maxSteps, rep, runId, hook);
        if (done != 0) {
            rep.gasEndFlushStart = gasleft();
            Arena.flush(m);
            rep.gasEndFlushEnd = gasleft();
            Runs.save(m);
        }
        rep.done = done;
        rep.status = m.status;
        if (m.status == Runs.VALUE) rep.result = m.r;
    }

    /// The digest of a state: `keccak256(abi.encode(mode, r & META))`, then
    /// for each frame from the top (`depth - 1`) down to frame 0,
    /// `d = keccak256(abi.encode(d, w0, w1 & META))`. A memory reference and
    /// the stored reference of the same node have the same meta bits, so the
    /// digest of a state is the same before and after a flush.
    function digest(uint8 mode, bytes32 r) internal pure returns (bytes32 d) {
        d = keccak256(abi.encode(uint256(mode), uint256(r) & META));
    }

    function _many(Machine memory m, Ctx memory c, uint256 max, Report memory rep, uint256 runId, bool hook)
        private
        returns (uint256 done)
    {
        uint256 sp = m.sp;
        uint256 full = Arena.fullAt(sp);
        uint256 t = Arena.top(sp);
        while (done < max && m.mode != Runs.DONE) {
            uint256 reserve = t + Arena.RESERVE;
            _setFreeMemory(reserve);
            Step.one(m, c);
            uint256 next = Arena.top(sp);
            if (next > reserve) revert();
            _keepGrowth(rep, done, next - t);
            t = next;
            unchecked {
                ++done;
            }
            if (t >= full && done < max && m.mode != Runs.DONE) {
                _setFreeMemory(t);
                _midFlush(m, rep, runId, hook);
                t = Arena.top(sp);
            }
        }
        _setFreeMemory(t);
    }

    function _keepGrowth(Report memory rep, uint256 i, uint256 grown) private pure {
        bytes memory g = rep.growth;
        if (2 * i + 1 < g.length) {
            g[2 * i] = bytes1(uint8(grown >> 8));
            g[2 * i + 1] = bytes1(uint8(grown));
        }
    }

    function _midFlush(Machine memory m, Report memory rep, uint256 runId, bool hook) private {
        bytes32 d = _stateDigest(m);
        uint256 k = rep.flushes;
        if (k >= MAX_FLUSHES) revert();
        rep.flushAt[k] = m.steps;
        rep.flushGasStart[k] = gasleft();
        Arena.flush(m);
        rep.flushGasEnd[k] = gasleft();
        rep.flushes = k + 1;
        if (hook) IArenaHook(msg.sender).afterMidFlush(runId, m.steps, m.mode, m.r, m.depth, d);
    }

    /// `digest` of the state of `m` with its frames: those of the arena's
    /// list (`low` to `depth - 1`) read from memory, those below read from
    /// their slots. It uses the memory above the arena's top as scratch,
    /// which no one reads before the flush that follows writes over it.
    function _stateDigest(Machine memory m) private view returns (bytes32 d) {
        d = digest(m.mode, m.r);
        uint256 i = m.depth;
        uint256 low = m.low;
        uint256 p = m.ftop;
        uint256 f = m.frames;
        uint256 t = Arena.top(m.sp);
        uint256 meta_ = META;
        assembly {
            for {} gt(i, low) {} {
                i := sub(i, 1)
                mstore(t, d)
                mstore(add(t, 0x20), mload(p))
                mstore(add(t, 0x40), and(mload(add(p, 0x20)), meta_))
                d := keccak256(t, 0x60)
                p := mload(add(p, ARENA_FRAME_BELOW))
            }
            for {} gt(i, 0) {} {
                i := sub(i, 1)
                let s := add(f, mul(2, i))
                mstore(t, d)
                mstore(add(t, 0x20), sload(s))
                mstore(add(t, 0x40), and(sload(add(s, 1)), meta_))
                d := keccak256(t, 0x60)
            }
        }
    }

    function _setFreeMemory(uint256 p) private pure {
        assembly {
            mstore(0x40, p)
        }
    }
}
