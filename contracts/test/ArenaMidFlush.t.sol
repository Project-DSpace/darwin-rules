// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.38;

import {ArenaBase} from "./utils/ArenaBase.sol";
import {ArenaProbe} from "./utils/ArenaProbe.sol";
import {FormEvaluator} from "../src/FormEvaluator.sol";
import {Slots} from "../src/eval/Slots.sol";
import {Arena} from "../src/eval/Arena.sol";
import {ARENA_NODE_SIZE} from "../src/eval/Values.sol";
import {ARENA_FRAME_SIZE} from "../src/eval/Machine.sol";

/// The flushes in the middle of a call, and the reserve of one step:
///
/// - right after every flush in the middle of a call, every node that the
///   saved state reaches reads back from storage, no stored word is a
///   memory reference, and the frames in their slots are the frames the
///   state had (`ArenaProbe`'s hook), for runs that cross `Arena.LIMIT` at
///   different steps;
/// - inside a `run` call, at every opening of the list, the frames in their
///   slots reach only nodes that read back (`partLabels`);
/// - the largest step adds exactly `Arena.RESERVE` bytes to the arena.
contract ArenaMidFlushTest is ArenaBase {
    // ---- the books against the reference ----

    /// The walk over the list gives `Done(Value, Done)` in `21N + 15` steps,
    /// as counted row by row, with `evaluate` and with one `run` call.
    function test_list_walk_gives_the_counted_steps() public {
        bytes32 key = listWalk();
        uint256[6] memory ns = [uint256(0), 1, 2, 3, 5, 40];
        for (uint256 i = 0; i < ns.length; i++) {
            partCount = ns[i];
            partSalt = bytes32(ns[i]);
            same(preview(key, 7), listWalkRef(ns[i]), "evaluate and the count");
            same(uncut(key, 7), listWalkRef(ns[i]), "one run call and the count");
        }
    }

    /// The walk that keeps its environments gives `Done(Value, Done)` in
    /// `31N + 15` steps, as counted row by row.
    function test_walk_keep_gives_the_counted_steps() public {
        bytes32 key = walkKeep();
        partSalt = "keep";
        uint256[4] memory ns = [uint256(0), 1, 2, 5];
        for (uint256 i = 0; i < ns.length; i++) {
            partCount = ns[i];
            same(preview(key, 3), walkKeepRef(ns[i]), "evaluate and the count");
            same(uncut(key, 3), walkKeepRef(ns[i]), "one run call and the count");
        }
    }

    function test_apply_list_gives_the_counted_steps() public {
        bytes32 key = applyList();
        partSalt = "apply";
        for (uint256 n = 0; n <= 2; n++) {
            partCount = n;
            Out memory o = preview(key, 0);
            eq(o.status, VALUE, "a value");
            eq(o.result, keccak256("Done"), "the label Done");
            eq(o.steps, 23, "23 steps");
            same(uncut(key, 0), o, "one run call and evaluate");
        }
    }

    // ---- (a) storage right after each flush in the middle of a call ----

    /// A probe runs `key` on `arg` from step `offset` (a first call of
    /// `offset` steps, then one call to the end) with the hook on, which
    /// checks storage right after each flush in the middle of the second
    /// call. The flushes are where the growth of the steps puts them, there
    /// is at least `minFlushes` of them, and the run gives `want`.
    function _midFlushes(
        bytes32 key,
        uint256 arg,
        uint256 offset,
        Out memory want,
        bytes memory growth,
        uint256 minFlushes
    ) internal {
        ArenaProbe p = new ArenaProbe(store);
        begin(address(p), 1, key, arg);
        uint256 first = 0;
        if (offset != 0) {
            ArenaProbe.Report memory r0 = p.runProbe(1, offset, 0, false);
            eq(r0.done, offset, "the first call does its steps");
            checkSaved(address(p), 1);
            first = offset;
        }
        resetHook();
        ArenaProbe.Report memory rep = p.runProbe(1, ALL, 0, true);
        eq(hookCount, rep.flushes, "the hook ran after each flush");
        check(rep.flushes >= minFlushes, "the call flushes in its middle");
        uint256[] memory sim = flushPoints(growth, first, ALL, want.steps);
        eq(sim.length, rep.flushes, "the number of flushes the growth gives");
        for (uint256 i = 0; i < sim.length; i++) {
            eq(hookSteps[i], sim[i], "each flush after the step the growth gives");
        }
        eq(rep.status, want.status, "the status");
        eq(rep.result, want.result, "the result");
        eq(first + rep.done, want.steps, "the steps");
        checkSaved(address(p), 1);
    }

    function test_storage_after_each_mid_call_flush_list_walk() public {
        bytes32 key = listWalk();
        partSalt = "walk";
        uint256[2] memory ns = [uint256(300), 1000];
        for (uint256 i = 0; i < ns.length; i++) {
            partCount = ns[i];
            Out memory want = listWalkRef(ns[i]);
            same(preview(key, 0), want, "evaluate and the count");
            ArenaProbe.Report memory rep = growthOf(key, 0, want.steps);
            check(rep.flushes >= (ns[i] == 300 ? 1 : 6), "the run crosses the limit");
            _midFlushes(key, 0, 1000, want, rep.growth, 1);
            _midFlushes(key, 0, 2345, want, rep.growth, 1);
            _midFlushes(key, 0, rep.flushAt[0] - 1, want, rep.growth, 1);
        }
    }

    function _midFlushesDouble(uint256 arg) internal {
        bytes32 key = double();
        Out memory want = preview(key, arg);
        eq(want.status, STUCK, "a successor is Stuck");
        eq(want.result, 0, "no result");
        ArenaProbe.Report memory rep = growthOf(key, arg, want.steps);
        check(rep.flushes >= 2, "the run crosses the limit twice");
        _midFlushes(key, arg, rep.flushAt[0] + 1, want, rep.growth, 1);
    }

    function test_storage_after_each_mid_call_flush_double_350() public {
        _midFlushesDouble(350);
    }

    function test_storage_after_each_mid_call_flush_double_450() public {
        _midFlushesDouble(450);
    }

    /// The walk that keeps a dead term, two closures and an environment of
    /// six slots for each part on the stack: at each flush in the middle of
    /// a call, the saved state holds nodes of every kind with children made
    /// in the call, and cells whose `jump` is a memory node.
    function test_storage_after_each_mid_call_flush_walk_keep() public {
        bytes32 key = walkKeep();
        partSalt = "keep";
        partCount = 120;
        Out memory want = walkKeepRef(120);
        same(preview(key, 0), want, "evaluate and the count");
        ArenaProbe.Report memory rep = growthOf(key, 0, want.steps);
        check(rep.flushes >= 1, "the run crosses the limit");
        _midFlushes(key, 0, 500, want, rep.growth, 1);
    }

    /// In a real `run` call of the walk over 1,000 parts, which flushes in
    /// its middle at least six times, `partLabels` checks the frames in
    /// their slots at each of the 1,000 openings of the list.
    function test_storage_inside_a_real_call_after_mid_call_flushes() public {
        bytes32 key = listWalk();
        partSalt = "inside";
        partCount = 1000;
        Out memory want = listWalkRef(1000);
        ArenaProbe.Report memory rep = growthOf(key, 0, want.steps);
        check(flushPoints(rep.growth, 0, ALL, want.steps).length >= 6, "six flushes in the call");
        FormEvaluator e = new FormEvaluator(store);
        begin(address(e), 1, key, 0);
        checkTarget = address(e);
        checkBase = Slots.runBase(address(this), 1);
        Out memory o = call_(address(e), 1, ALL);
        checkTarget = address(0);
        same(o, want, "the run with the checks and the count");
        checkSaved(address(e), 1);
    }

    // ---- (b) the reserve and the largest step ----

    /// The reserve is the memory of 17 nodes and two frames, and the opening
    /// of the list at row W2 (step 6 of the walk) and in case A2 (step 13 of
    /// `applyList`) adds exactly that much; no step of these runs adds more,
    /// and the opening of the list at its end adds three nodes and two
    /// frames. If a change made a step larger, its call would revert at the
    /// check after the step; if the reserve were larger than the largest
    /// step, these equalities fail.
    function test_the_largest_step_fills_the_reserve() public {
        eq(Arena.STEP_NODES, 17, "17 nodes");
        eq(Arena.STEP_FRAMES, 2, "two frames");
        eq(ARENA_NODE_SIZE, 128, "a node in the arena is four words");
        eq(ARENA_FRAME_SIZE, 96, "a frame in the arena is three words");
        eq(Arena.RESERVE, 17 * 128 + 2 * 96, "the reserve");
        eq(Arena.RESERVE, 2368, "2,368 bytes");

        bytes32 walk = listWalk();
        partSalt = "largest";
        partCount = 3;
        ArenaProbe.Report memory rep = growthOf(walk, 0, 78);
        eq(growthAt(rep.growth, 6), Arena.RESERVE, "row W2 opening the list fills the reserve");
        eq(_max(rep.growth, 78), Arena.RESERVE, "no step adds more");
        partCount = 0;
        rep = growthOf(walk, 0, 15);
        eq(growthAt(rep.growth, 6), 3 * 128 + 2 * 96, "the list at its end: three nodes and two frames");

        bytes32 apply_ = applyList();
        partCount = 1;
        rep = growthOf(apply_, 0, 23);
        eq(growthAt(rep.growth, 13), Arena.RESERVE, "case A2 opening the list fills the reserve");
        eq(_max(rep.growth, 23), Arena.RESERVE, "no step adds more");
    }

    /// In long runs no step adds more than the reserve.
    function test_no_step_of_long_runs_passes_the_reserve() public {
        bytes32 walk = listWalk();
        partSalt = "long";
        partCount = 300;
        ArenaProbe.Report memory rep = growthOf(walk, 0, 21 * 300 + 15);
        eq(_max(rep.growth, 21 * 300 + 15), Arena.RESERVE, "the walk over 300 parts");
        bytes32 dbl = double();
        Out memory want = preview(dbl, 450);
        rep = growthOf(dbl, 450, want.steps);
        check(_max(rep.growth, want.steps) <= Arena.RESERVE, "Nat.double on 450");
    }

    function _max(bytes memory g, uint256 total) internal pure returns (uint256 m) {
        for (uint256 s = 1; s <= total; s++) {
            uint256 x = growthAt(g, s);
            if (x > m) m = x;
        }
    }
}
