// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.38;

import {ArenaBase} from "./utils/ArenaBase.sol";
import {ArenaProbe} from "./utils/ArenaProbe.sol";
import {IFormEvaluator} from "../src/IFormEvaluator.sol";
import {FormEvaluator} from "../src/FormEvaluator.sol";

/// Calls cut right after a flush in the middle of a call, calls that fail
/// partway, and runs that share nodes, each call in a transaction of its
/// own when forge runs with `--isolate` (with `ARENA_ISOLATE=1`, the tests
/// check that it does):
///
/// - a run cut right after a flush in the middle of a call gives what one
///   call, `evaluate` and the reference give, and its saved state reads back
///   after each call;
/// - a call that reverts or runs out of gas in its steps, inside a flush in
///   its middle, or inside the flush at its end, leaves the run's words in
///   storage as they were, and the next call, in the same transaction or in
///   a later one, goes on to the same end;
/// - two and five runs that share nodes, stepped in turn with cuts.
contract ArenaCutsTest is ArenaBase {
    // ---- helpers ----

    /// Runs `id` in the evaluator at `t` in calls of `sizes`, each a call of
    /// the test (a transaction of its own with `--isolate`), and checks the
    /// saved state after each. Every call but the last does all its steps.
    function _schedule(address t, uint256 id, uint256[] memory sizes) internal returns (Out memory o) {
        uint256 total = 0;
        for (uint256 i = 0; i < sizes.length; i++) {
            Out memory c = call_(t, id, sizes[i]);
            total += c.steps;
            checkSaved(t, id);
            if (i + 1 < sizes.length) {
                eq(c.status, RUNNING, "the run goes on after the cut");
                eq(c.steps, sizes[i], "a call that does not end the run does all its steps");
            }
            o = c;
        }
        o.steps = total;
    }

    function _two(uint256 a, uint256 b) internal pure returns (uint256[] memory s) {
        s = new uint256[](2);
        s[0] = a;
        s[1] = b;
    }

    function _decodeRun(bytes memory out) internal pure returns (Out memory o) {
        IFormEvaluator.RunStatus s;
        (s, o.result, o.steps) = abi.decode(out, (IFormEvaluator.RunStatus, bytes32, uint256));
        o.status = uint256(s);
    }

    function _decodeProbe(bytes memory out) internal pure returns (Out memory o) {
        ArenaProbe.Report memory r = abi.decode(out, (ArenaProbe.Report));
        o.status = r.status;
        o.result = r.result;
        o.steps = r.done;
    }

    function _runData(uint256 k) internal pure returns (bytes memory) {
        return abi.encodeCall(IFormEvaluator.run, (1, k));
    }

    function _probeData(uint256 k) internal pure returns (bytes memory) {
        return abi.encodeCall(ArenaProbe.runProbe, (1, k, 0, false));
    }

    // ---- (c) cuts right after a flush in the middle of a call ----

    /// For the first two flush points `s` of one call of the walk over 300
    /// parts, and `d` 0, 1 and 2: a first call of `s + d` steps (for `d` 1
    /// and 2 it flushes after step `s` and goes on), then the rest in a
    /// later call, each on a new evaluator so that the second call finds in
    /// storage only what the first wrote.
    function test_cuts_right_after_mid_call_flushes_list_walk() public {
        requireIsolationWhenAsked();
        bytes32 key = listWalk();
        partSalt = "cuts";
        partCount = 300;
        Out memory want = listWalkRef(300);
        same(preview(key, 0), want, "evaluate and the reference");
        same(uncut(key, 0), want, "one call and the reference");
        ArenaProbe.Report memory rep = growthOf(key, 0, want.steps);
        uint256[] memory pts = flushPoints(rep.growth, 0, ALL, want.steps);
        check(pts.length >= 2, "one call flushes twice in its middle");
        for (uint256 k = 0; k < 2; k++) {
            for (uint256 d = 0; d <= 2; d++) {
                FormEvaluator e = new FormEvaluator(store);
                begin(address(e), 1, key, 0);
                same(_schedule(address(e), 1, _two(pts[k] + d, ALL)), want, "a cut at a flush point and the reference");
            }
        }
    }

    /// The walk that keeps nodes of every kind on the stack, cut right after
    /// its first flush in the middle of a call (`d` 1 and 2) and at it (`d`
    /// 0), with the rest in a later call.
    function test_cuts_right_after_a_mid_call_flush_walk_keep() public {
        requireIsolationWhenAsked();
        bytes32 key = walkKeep();
        partSalt = "keepcut";
        partCount = 120;
        Out memory want = walkKeepRef(120);
        same(preview(key, 0), want, "evaluate and the reference");
        same(uncut(key, 0), want, "one call and the reference");
        uint256[] memory pts = flushPoints(growthOf(key, 0, want.steps).growth, 0, ALL, want.steps);
        check(pts.length >= 1, "one call flushes in its middle");
        for (uint256 d = 0; d <= 2; d++) {
            FormEvaluator e = new FormEvaluator(store);
            begin(address(e), 1, key, 0);
            same(_schedule(address(e), 1, _two(pts[0] + d, ALL)), want, "a cut at a flush point and the reference");
        }
    }

    /// Every call ends `d` steps after its own first flush in its middle, so
    /// every cut is right after such a flush, and the next call starts in a
    /// later transaction. A probe does the same calls on its own storage:
    /// each call but the last flushes once in its middle, after the step
    /// that the growth gives, and the probe and the evaluator leave the same
    /// words in the run's slots.
    function _chain(bytes32 key, uint256 arg, Out memory want, bytes memory growth, uint256 d) internal {
        uint256[] memory sizes = new uint256[](64);
        uint256[] memory flushAt = new uint256[](64);
        uint256 n = 0;
        uint256 at = 0;
        while (true) {
            uint256[] memory pts = flushPoints(growth, at, ALL, want.steps);
            if (pts.length == 0 || pts[0] + d >= want.steps) break;
            flushAt[n] = pts[0];
            sizes[n++] = pts[0] + d - at;
            at = pts[0] + d;
        }
        check(n >= 2, "two cuts at least");
        sizes[n++] = ALL;
        FormEvaluator e = new FormEvaluator(store);
        ArenaProbe p = new ArenaProbe(store);
        begin(address(e), 1, key, arg);
        begin(address(p), 1, key, arg);
        Out memory o;
        uint256 total = 0;
        for (uint256 i = 0; i < n; i++) {
            o = call_(address(e), 1, sizes[i]);
            ArenaProbe.Report memory r = p.runProbe(1, sizes[i], 0, false);
            eq(r.done, o.steps, "the probe does the steps of run");
            eq(r.status, o.status, "the probe's status");
            if (i + 1 < n) {
                eq(o.steps, sizes[i], "the call does all its steps");
                eq(r.flushes, 1, "the call flushes once in its middle");
                eq(r.flushAt[0], flushAt[i], "after the step the growth gives");
            }
            eq(runWords(address(e), 1), runWords(address(p), 1), "the probe and run save the same words");
            checkSaved(address(e), 1);
            total += o.steps;
        }
        o.steps = total;
        same(o, want, "cuts right after each flush and the reference");
    }

    function test_chained_cuts_after_mid_call_flushes_list_walk_d1() public {
        requireIsolationWhenAsked();
        bytes32 key = listWalk();
        partSalt = "chain";
        partCount = 1000;
        Out memory want = listWalkRef(1000);
        same(preview(key, 0), want, "evaluate and the reference");
        _chain(key, 0, want, growthOf(key, 0, want.steps).growth, 1);
    }

    function test_chained_cuts_after_mid_call_flushes_list_walk_d2() public {
        requireIsolationWhenAsked();
        bytes32 key = listWalk();
        partSalt = "chain2";
        partCount = 1000;
        Out memory want = listWalkRef(1000);
        same(uncut(key, 0), want, "one call and the reference");
        _chain(key, 0, want, growthOf(key, 0, want.steps).growth, 2);
    }

    function test_chained_cuts_after_mid_call_flushes_double() public {
        requireIsolationWhenAsked();
        bytes32 key = double();
        Out memory want = preview(key, 350);
        eq(want.status, STUCK, "a successor is Stuck");
        eq(want.result, 0, "no result");
        _chain(key, 350, want, growthOf(key, 350, want.steps).growth, 1);
    }

    // ---- (d) a call that fails partway ----

    /// The walk over 300 parts: its key, the reference, the growth.
    function _walk300() internal returns (bytes32 key, Out memory want, bytes memory growth) {
        key = listWalk();
        partSalt = "fail";
        partCount = 300;
        want = listWalkRef(300);
        same(preview(key, 0), want, "evaluate and the reference");
        growth = growthOf(key, 0, want.steps).growth;
    }

    /// A new evaluator (or probe) with run 1 of `key` on `arg`, after a
    /// first call of `k` steps.
    function _withHistory(bool probe, bytes32 key, uint256 arg, uint256 k) internal returns (address t) {
        t = probe ? address(new ArenaProbe(store)) : address(new FormEvaluator(store));
        begin(t, 1, key, arg);
        if (k != 0) eq(call_(t, 1, k).steps, k, "the first call");
    }

    /// A call that fails and what follows it: `failing` with `gasLimit` gas
    /// and `partLabels` reverting from `revertAt`, on the run 1 of `a` and
    /// of `b`, which have the same history of `before` steps; then the rest
    /// of the run in one call, which gives `want`.
    struct Fail {
        address a;
        address b;
        bool probe;
        bytes failing;
        uint256 gasLimit;
        uint256 revertAt;
        uint256 before;
        Out want;
    }

    function _fail(bytes32 key, bool probe, bytes memory failing, uint256 gasLimit, uint256 revertAt, Out memory want)
        internal
        returns (Fail memory f)
    {
        f.a = _withHistory(probe, key, 0, 1000);
        f.b = _withHistory(probe, key, 0, 1000);
        f.probe = probe;
        f.failing = failing;
        f.gasLimit = gasLimit;
        f.revertAt = revertAt;
        f.before = 1000;
        f.want = want;
    }

    /// The failing call, then the rest of the run in one call: in the same
    /// transaction on `a` (`failThenGo`), and in a later one on `b`.
    function _failThenGo(Fail memory f) internal {
        bytes memory next = f.probe ? _probeData(ALL) : _runData(ALL);
        // the same transaction
        bytes32 w = runWords(f.a, 1);
        coolAll(f.a);
        bytes memory out = this.failThenGo(f.a, 1, f.failing, f.gasLimit, f.revertAt, w, next);
        _end(f, out, "a failed call, then the rest in the same transaction");
        checkSaved(f.a, 1);
        // a later transaction
        w = runWords(f.b, 1);
        coolAll(f.b);
        revertFrom = f.revertAt;
        (bool ok,,) = this.callWithGas(f.b, f.failing, f.gasLimit);
        revertFrom = type(uint256).max;
        check(!ok, "the call fails");
        eq(runWords(f.b, 1), w, "after a failed call the run's words are as before it");
        checkSaved(f.b, 1);
        (ok, out,) = this.callWithGas(f.b, next, gasleft() - 100000);
        check(ok, "the next call in a later transaction succeeds");
        _end(f, out, "a failed call, then the rest in a later transaction");
        checkSaved(f.b, 1);
    }

    function _end(Fail memory f, bytes memory out, string memory what) internal pure {
        Out memory o = f.probe ? _decodeProbe(out) : _decodeRun(out);
        o.steps += f.before;
        same(o, f.want, what);
    }

    /// A call that starts after step 1,000 of the walk over 300 parts
    /// flushes in its middle after step `f`, and `partLabels` reverts at the
    /// opening of a part two parts later (part `i` opens at step `6 + 21i`).
    function test_a_revert_in_the_steps_after_a_mid_call_flush() public {
        requireIsolationWhenAsked();
        (bytes32 key, Out memory want, bytes memory growth) = _walk300();
        uint256 f = flushPoints(growth, 1000, ALL, want.steps)[0];
        uint256 idx = (f - 6) / 21 + 2;
        check(6 + 21 * idx > f && 6 + 21 * idx < want.steps, "the revert is after the flush");
        _failThenGo(_fail(key, false, _runData(ALL), gasleft() / 4, idx, want));
    }

    /// A probe's call of `k` steps after step 1,000 (`ALL` for the rest of
    /// the run), with 300,000,000 gas: its report, the gas that comes before
    /// the probe's first line (`overhead`), and the gas the call used.
    function _dryRun(bytes32 key, uint256 k)
        internal
        returns (ArenaProbe.Report memory rep, uint256 overhead, uint256 used)
    {
        address p = _withHistory(true, key, 0, 1000);
        uint256 limit = 300_000_000;
        coolAll(p);
        (bool ok, bytes memory out, uint256 u) = this.callWithGas(p, _probeData(k), limit);
        check(ok, "the dry run succeeds");
        rep = abi.decode(out, (ArenaProbe.Report));
        overhead = limit - rep.gasEntry;
        used = u;
    }

    /// The gas left is so small that the call runs out in its steps, half
    /// way between the end of its first flush in its middle and the next
    /// flush (in its middle or at its end). `run` does less work a step than the probe, so with the gas
    /// the probe has at that point, `run` is further on by at most the
    /// difference of the gas of the whole call (measured), which is less
    /// than half that stretch.
    function test_out_of_gas_in_the_steps_after_a_mid_call_flush() public {
        requireIsolationWhenAsked();
        (bytes32 key, Out memory want,) = _walk300();
        _failThenGo(_fail(key, false, _runData(ALL), _gasInSteps(key), type(uint256).max, want));
    }

    function _gasInSteps(bytes32 key) internal returns (uint256) {
        (ArenaProbe.Report memory rep, uint256 overhead, uint256 probeUsed) = _dryRun(key, ALL);
        check(rep.flushes >= 1, "a flush in the middle");
        uint256 flushEnd = rep.gasEntry - rep.flushGasEnd[0];
        uint256 next = rep.flushes >= 2 ? rep.gasEntry - rep.flushGasStart[1] : rep.gasEntry - rep.gasEndFlushStart;
        uint256 stretch = next - flushEnd;
        address r0 = _withHistory(false, key, 0, 1000);
        coolAll(r0);
        (bool ok,, uint256 runUsed) = this.callWithGas(r0, _runData(ALL), 300_000_000);
        check(ok, "the whole call succeeds");
        check(
            probeUsed >= runUsed && probeUsed - runUsed < stretch / 2,
            "run is ahead of the probe by less than half the stretch"
        );
        return overhead + flushEnd + stretch / 2;
    }

    /// The probe runs out of gas half way through its first flush in the
    /// middle of the call: the gas it has is the overhead, the gas of the
    /// dry run up to the flush, and half the flush's gas.
    function test_out_of_gas_inside_a_mid_call_flush() public {
        requireIsolationWhenAsked();
        (bytes32 key, Out memory want,) = _walk300();
        (ArenaProbe.Report memory rep, uint256 overhead,) = _dryRun(key, ALL);
        check(rep.flushes >= 1, "a flush in the middle");
        uint256 flushGas = rep.flushGasStart[0] - rep.flushGasEnd[0];
        check(flushGas >= 200_000, "a flush large enough to fail inside");
        uint256 limit = overhead + (rep.gasEntry - rep.flushGasStart[0]) + flushGas / 2;
        _failThenGo(_fail(key, true, _probeData(ALL), limit, type(uint256).max, want));
    }

    /// A call of 1,500 steps after step 1,000 has no flush in its middle;
    /// it runs out of gas half way through the flush at its end. Returns
    /// the walk and the dry run of the probe.
    function _endFlush()
        internal
        returns (bytes32 key, Out memory want, ArenaProbe.Report memory rep, uint256 overhead, uint256 flushGas)
    {
        bytes memory growth;
        (key, want, growth) = _walk300();
        eq(flushPoints(growth, 1000, 1500, want.steps).length, 0, "no flush in the middle of the call");
        (rep, overhead,) = _dryRun(key, 1500);
        eq(rep.done, 1500, "the dry run does its steps");
        eq(rep.flushes, 0, "no flush in its middle");
        flushGas = rep.gasEndFlushStart - rep.gasEndFlushEnd;
        check(flushGas >= 400_000, "a flush large enough to fail inside");
    }

    /// The probe, with the overhead, the gas of the dry run up to the flush
    /// at the end and half the flush's gas.
    function test_out_of_gas_inside_the_flush_at_the_end_of_a_call_probe() public {
        requireIsolationWhenAsked();
        (bytes32 key, Out memory want, ArenaProbe.Report memory rep, uint256 overhead, uint256 flushGas) = _endFlush();
        uint256 limit = overhead + (rep.gasEntry - rep.gasEndFlushStart) + flushGas / 2;
        _failThenGo(_fail(key, true, _probeData(1500), limit, type(uint256).max, want));
    }

    /// `run`: the least gas with which the call succeeds is found to 1,000
    /// gas on new evaluators; with that less half the probe's flush gas,
    /// the call fails inside its flush, because after the flush only
    /// `Runs.save` (five words) and the return remain.
    function test_out_of_gas_inside_the_flush_at_the_end_of_a_call_run() public {
        requireIsolationWhenAsked();
        (bytes32 key, Out memory want, ArenaProbe.Report memory rep, uint256 overhead, uint256 flushGas) = _endFlush();
        uint256 least = _leastGas(key, rep.gasEntry - rep.gasEndFlushEnd + overhead);
        _failThenGo(_fail(key, false, _runData(1500), least - flushGas / 2, type(uint256).max, want));
    }

    /// The least gas, to 1,000 gas, with which a call of 1,500 steps after
    /// step 1,000 succeeds on a new evaluator. `guess` is the probe's gas
    /// for the same call, which is not less.
    function _leastGas(bytes32 key, uint256 guess) internal returns (uint256 hi) {
        uint256 lo = guess - 3_000_000;
        hi = guess + 1_000_000;
        check(!_succeeds(key, lo), "too little gas fails");
        check(_succeeds(key, hi), "enough gas succeeds");
        while (hi - lo > 1000) {
            uint256 mid = (lo + hi) / 2;
            if (_succeeds(key, mid)) hi = mid;
            else lo = mid;
        }
    }

    function _succeeds(bytes32 key, uint256 gasLimit) internal returns (bool ok) {
        address t = _withHistory(false, key, 0, 1000);
        coolAll(t);
        (ok,,) = this.callWithGas(t, _runData(1500), gasLimit);
    }

    // ---- (e) runs that share nodes, stepped in turn ----

    struct Turns {
        address e;
        uint256 n;
        uint256[] ids;
        uint256[][] sizes;
        Out[] want;
    }

    /// Steps the runs in turn, one call each, each call a call of the test,
    /// with run `r`'s call sizes from `sizes[r]` (the last size repeats),
    /// and checks the saved state of every run after every call.
    function _turns(Turns memory t) internal {
        uint256[] memory total = new uint256[](t.n);
        uint256[] memory turn = new uint256[](t.n);
        bool[] memory ended = new bool[](t.n);
        uint256 left = t.n;
        while (left != 0) {
            for (uint256 r = 0; r < t.n; r++) {
                if (ended[r]) continue;
                uint256[] memory sz = t.sizes[r];
                uint256 k = sz[turn[r] < sz.length ? turn[r] : sz.length - 1];
                turn[r] += 1;
                Out memory o = call_(t.e, t.ids[r], k);
                total[r] += o.steps;
                for (uint256 q = 0; q < t.n; q++) {
                    checkSaved(t.e, t.ids[q]);
                }
                if (o.status != RUNNING) {
                    ended[r] = true;
                    left -= 1;
                    o.steps = total[r];
                    same(o, t.want[r], "a run stepped in turn and the reference");
                } else {
                    eq(o.steps, k, "a call that does not end the run does all its steps");
                }
            }
        }
    }

    /// Two runs of the walk over 300 parts with the same parts, so they
    /// share every node: one cut right after each flush in its middle
    /// (then calls of 2,999), the other in calls of 1,777.
    function test_two_runs_that_share_nodes_in_turn() public {
        requireIsolationWhenAsked();
        bytes32 key = listWalk();
        partSalt = "two";
        partCount = 300;
        Out memory want = listWalkRef(300);
        uint256[] memory pts = flushPoints(growthOf(key, 0, want.steps).growth, 0, ALL, want.steps);
        Turns memory t;
        t.e = address(new FormEvaluator(store));
        t.n = 2;
        t.ids = new uint256[](2);
        t.sizes = new uint256[][](2);
        t.want = new Out[](2);
        t.ids[0] = 1;
        t.ids[1] = 2;
        begin(t.e, 1, key, 0);
        begin(t.e, 2, key, 0);
        t.sizes[0] = _two(pts[0] + 1, 2999);
        t.sizes[1] = new uint256[](1);
        t.sizes[1][0] = 1777;
        t.want[0] = want;
        t.want[1] = want;
        _turns(t);
    }

    /// Five runs that share nodes: the walk over 300 parts twice with the
    /// same parts, over the first 150 of those parts, and `Nat.double` on
    /// 350 and on 351, with cuts right after a flush in the middle of a
    /// call and calls of sizes that cross `Arena.LIMIT` at other steps.
    function test_five_runs_that_share_nodes_in_turn() public {
        requireIsolationWhenAsked();
        bytes32 walk = listWalk();
        bytes32 dbl = double();
        partSalt = "five";
        Turns memory t;
        t.e = address(new FormEvaluator(store));
        t.n = 5;
        t.ids = new uint256[](5);
        t.sizes = new uint256[][](5);
        t.want = new Out[](5);
        uint256[5] memory counts = [uint256(300), 300, 150, 0, 0];
        uint256[5] memory args = [uint256(0), 0, 0, 350, 351];
        for (uint256 r = 0; r < 5; r++) {
            t.ids[r] = r + 1;
            partCount = counts[r];
            bytes32 key = r < 3 ? walk : dbl;
            begin(t.e, r + 1, key, args[r]);
            t.want[r] = r < 3 ? listWalkRef(counts[r]) : preview(key, args[r]);
        }
        eq(t.want[3].status, STUCK, "a successor is Stuck");
        partCount = 300;
        uint256[] memory p0 = flushPoints(growthOf(walk, 0, t.want[0].steps).growth, 0, ALL, t.want[0].steps);
        partCount = 0;
        uint256[] memory p3 = flushPoints(growthOf(dbl, 350, t.want[3].steps).growth, 0, ALL, t.want[3].steps);
        t.sizes[0] = _two(p0[0] + 1, 2999);
        t.sizes[1] = _two(3001, 1777);
        t.sizes[2] = _two(1000, 4096);
        t.sizes[3] = _two(p3[0] + 1, 4999);
        t.sizes[4] = _two(6007, 3331);
        _turns(t);
    }
}
