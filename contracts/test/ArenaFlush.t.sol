// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.38;

import {MachineBase} from "./utils/MachineBase.sol";
import {Build} from "./utils/Build.sol";
import {Groups} from "./utils/Groups.sol";
import {IFormEvaluator} from "../src/IFormEvaluator.sol";
import {Slots} from "../src/eval/Slots.sol";
import {Values} from "../src/eval/Values.sol";
import {Env} from "../src/eval/Env.sol";
import {Runs, Frames} from "../src/eval/Machine.sol";
import {callsShareATransaction} from "./utils/Transactions.sol";

/// The tests that the arena and its flush (`src/eval/Arena.sol`) require:
///
/// - a run cut at every step, and at each single step, into separate calls
///   gives the status, the result and the step count of one call and of
///   `evaluate`, for eight books;
/// - several runs stepped alternately in one transaction give what each
///   gives alone, two of them the same run, which share every node;
/// - a run long enough for flushes in the middle of one call;
/// - after every call, every node that the saved state reaches reads back
///   from the evaluator's storage: its words, read with `vm.load`, hash to
///   its reference (`_checkSaved`), and no memory reference is in storage;
/// - of two runs that make one node, the run whose call reaches it first
///   writes it.
///
/// forge runs each top-level call of a test in a transaction of its own
/// when its setting `isolate` is on (the default of forge 1.8), and in one
/// transaction when it is off. The test of runs stepped alternately sets
/// `isolate = false` and checks that its calls share one transaction; the
/// other tests run under the setting forge is given. The harness of
/// `test/gas-harness` runs the calls of a run in transactions of their own
/// on a node.
contract ArenaFlushTest is MachineBase {
    using Build for Build.G;

    /// The nodes a check has seen, keyed by the check's number.
    mapping(bytes32 => uint256) internal seen;
    uint256 internal epoch;

    uint256 internal constant ALL = type(uint256).max;

    // ---- the books ----

    function _constant() internal returns (bytes32) {
        Build.G memory g = Build.start();
        return keep(g.group(g.two(g.result("Done"))));
    }

    function _listMatch() internal returns (bytes32) {
        Build.G memory g = Build.start();
        uint256 leaf = g.result("Empty");
        uint256 e1 = g.efq();
        uint256 unitArm = g.mat("()", leaf, e1);
        uint256 b = g.efq();
        uint256 e2 = g.efq();
        uint256 conArm = g.mat("Con", b, e2);
        uint256 nilArm = g.mat("Nil", unitArm, conArm);
        return keep(g.group(g.lam(1, g.prj(nilArm))));
    }

    function _natSplit() internal returns (bytes32) {
        Build.G memory g = Build.start();
        uint256 e = g.efq();
        return keep(g.group(g.prj(e)));
    }

    function _letList(uint256 n, bool closureLast) internal returns (bytes32) {
        Build.G memory g = Build.start();
        uint256[] memory heads = new uint256[](n);
        for (uint256 i = 0; i < n; i++) {
            if (closureLast && i == n - 1) {
                uint256 v = g.var_(0);
                heads[i] = g.lam(1, v);
            } else {
                heads[i] = g.lab("A");
            }
        }
        uint256 unit = g.lab("()");
        uint256 list = g.tup(1, heads[n - 1], unit);
        for (uint256 i = n - 1; i > 0; i--) {
            list = g.tup(1, heads[i - 1], list);
        }
        uint256 f = g.result("A");
        return keep(g.group(g.two(g.let_(2, list, f))));
    }

    function _letVar(uint256 i) internal returns (bytes32) {
        Build.G memory g = Build.start();
        uint256 v = g.var_(i);
        uint256 f = g.result("A");
        return keep(g.group(g.two(g.let_(2, v, f))));
    }

    function _double() internal returns (bytes32) {
        address nat = address(0x30000);
        address dbl = address(0x30001);
        vm.etch(nat, Groups.code(Groups.nat()));
        vm.etch(dbl, Groups.code(Groups.natDouble()));
        store.set(Groups.NAT_ARMS_KEY, nat, 0);
        store.set(Groups.NAT_KEY, nat, 1);
        store.set(Groups.NAT_DOUBLE_KEY, dbl, 0);
        Build.G memory g = Build.start();
        uint256 ref = g.refKey(Groups.NAT_DOUBLE_KEY);
        uint256 x = g.var_(1);
        return keep(g.group(g.two(g.app(1, ref, x))));
    }

    function _fields(Build.G memory g, uint256 k) internal pure returns (uint256) {
        if (k == 0) {
            uint256 v1 = g.var_(1);
            uint256 l2 = g.lam(1, v1);
            uint256 l1 = g.lam(1, l2);
            return g.prj(l1);
        }
        uint256 rest = _fields(g, k - 1);
        uint256 l = g.lam(1, rest);
        return g.prj(l);
    }

    function _fieldSel(Build.G memory g, uint256 k) internal pure returns (uint256) {
        uint256 p3 = _fields(g, k);
        uint256 e3 = g.efq();
        uint256 recArm = g.mat("Rec", p3, e3);
        return g.prj(recArm);
    }

    function _partSel(Build.G memory g, uint256 d, uint256 k) internal pure returns (uint256) {
        uint256 f;
        uint256 x;
        if (d == 0) {
            f = _fieldSel(g, k);
            x = g.var_(1);
        } else {
            f = _partSel(g, d - 1, k);
            x = g.var_(0);
        }
        uint256 leaf = g.app(1, f, x);
        uint256 unitArm = g.mat("()", leaf, g.efq());
        uint256 h = g.prj(g.lam(1, g.prj(g.lam(1, unitArm))));
        return g.prj(g.mat("Con", h, g.efq()));
    }

    function _partSelBook(uint256 d, uint256 k) internal returns (bytes32) {
        Build.G memory g = Build.start();
        return keep(g.group(g.lam(1, _partSel(g, d, k))));
    }

    /// Recursively walks every part of the lazy list, forcing each part's
    /// first label via `Let Q2` and returning the last part's first label.
    function _walkParts() internal returns (bytes32) {
        Build.G memory g = Build.start();
        uint256 nilLeaf = g.var_(0);
        uint256 nilUnit = g.mat("()", nilLeaf, g.efq());

        uint256 sel = _fieldSel(g, 0);
        uint256 rec = g.var_(1);
        uint256 fx = g.app(1, sel, rec);
        uint256 self = g.refPos(0);
        uint256 nextAcc = g.var_(0);
        uint256 tail = g.var_(1);
        uint256 recCall = g.app(1, g.app(1, self, nextAcc), tail);
        uint256 conLeaf = g.let_(2, fx, recCall);
        uint256 conUnit = g.mat("()", conLeaf, g.efq());
        uint256 conArm = g.prj(g.lam(1, g.prj(g.lam(1, conUnit))));

        uint256 listArms = g.mat("Nil", nilUnit, g.mat("Con", conArm, g.efq()));
        return keep(g.group(g.lam(1, g.prj(listArms))));
    }

    // ---- the checker of the saved state ----

    function _load(uint256 slot) internal view returns (bytes32) {
        return vm.load(address(ev), bytes32(slot));
    }

    /// Every node that the saved state of run `id` reaches reads back from
    /// the evaluator's storage: the words at its slot hash to its reference
    /// (`Values.make`), so the node is there whole and no word is missing or
    /// a memory address. The roots are the mode's reference and word 1 of
    /// each frame below the depth. A finished run (`Done`) has no root: its
    /// reference is the result's label hash, and no step reads its frames
    /// again (a Stuck run keeps its depth). Returns the number of nodes
    /// checked.
    function _checkSaved(uint256 id) internal returns (uint256 nodes) {
        uint256 free;
        assembly ("memory-safe") {
            free := mload(0x40)
        }
        nodes = _walkSaved(id);
        // The walk's memory is not used after it: the test's memory stays
        // the same over many checks. Unmarked because it lowers 0x40.
        assembly {
            mstore(0x40, free)
        }
    }

    function _walkSaved(uint256 id) internal returns (uint256 nodes) {
        epoch += 1;
        uint256 base = Slots.runBase(address(this), id);
        uint256 h = uint256(_load(base + Runs.HEAD));
        uint8 mode = uint8(h >> 8);
        uint256 depth = uint256(_load(base + Runs.DEPTH));
        bytes32[] memory todo = new bytes32[](1 << 13);
        uint256 n = 0;
        if (mode == Runs.DONE) return 0;
        todo[n++] = _load(base + Runs.REF);
        uint256 f = Slots.frameBase(base);
        for (uint256 i = 0; i < depth; i++) {
            bytes32 w0 = _load(f + 2 * i);
            uint8 k = Frames.kindOf(w0);
            check(k >= Frames.ARG && k <= Frames.MINB, "a frame below the depth has a kind");
            todo[n++] = _load(f + 2 * i + 1);
        }
        while (n != 0) {
            bytes32 x = todo[--n];
            if (x == 0 || x == Values.PROOF_REF || seen[x] == epoch) continue;
            seen[x] = epoch;
            nodes += 1;
            check(uint256(x) & Values.MEM == 0, "no memory reference in storage");
            uint8 k = Values.kind(x);
            check(k >= Values.LABEL && k <= Values.CELL && k != Values.PROOF, "a reference has a kind");
            uint256 nb = Slots.nodeBase(x);
            bytes32 w0 = _load(nb);
            bytes32 w1 = _load(nb + 1);
            bytes32 w2 = _load(nb + 2);
            uint256 meta = uint256(x) & ~uint256((1 << 208) - 1);
            eq(Values.make(meta, w0, w1, w2), x, "a reachable node reads back from storage");
            if (k == Values.PAIR || k == Values.CELL) todo[n++] = w0;
            if (k == Values.PAIR || k == Values.CELL || k == Values.CLOSURE || k == Values.WAITING || k == Values.DEAD)
            {
                todo[n++] = w1;
            }
            if (k == Values.CELL && w2 != Env.JUMP_EMPTY) todo[n++] = w2;
        }
    }

    // ---- the ways of a run ----

    struct Out {
        uint256 status;
        bytes32 result;
        uint256 steps;
    }

    function _same(Out memory a, Out memory b, string memory what) internal pure {
        eq(a.status, b.status, what);
        eq(a.result, b.result, what);
        eq(a.steps, b.steps, what);
    }

    function _call(uint256 id, uint256 k) internal returns (Out memory o, uint256 done) {
        IFormEvaluator.RunStatus s;
        (s, o.result, done) = ev.run(id, k);
        o.status = uint256(s);
    }

    /// The run in one call, then the checks of its saved state.
    function _whole(bytes32 key, uint256 arg) internal returns (Out memory o) {
        uint256 id = newRun(key, arg);
        uint256 done;
        (o, done) = _call(id, ALL);
        o.steps = done;
        _checkSaved(id);
        IFormEvaluator.RunState memory st = ev.stateOf(address(this), id);
        eq(st.steps, o.steps, "the steps kept");
    }

    /// One call for each step, with the saved state checked after each.
    function _everyStep(bytes32 key, uint256 arg) internal returns (Out memory o) {
        uint256 id = newRun(key, arg);
        o.status = RUNNING;
        while (o.status == RUNNING) {
            uint256 done;
            (o, done) = _call(id, 1);
            eq(done, 1, "one step a call");
            _checkSaved(id);
            o.steps = ev.stateOf(address(this), id).steps;
        }
    }

    /// A first call of `k` steps, then one call for the rest.
    function _cutAt(bytes32 key, uint256 arg, uint256 k) internal returns (Out memory o) {
        uint256 id = newRun(key, arg);
        (Out memory a, uint256 d1) = _call(id, k);
        eq(d1, k, "the first call does its k steps");
        eq(a.status, RUNNING, "the run goes on after the cut");
        _checkSaved(id);
        uint256 d2;
        (o, d2) = _call(id, ALL);
        o.steps = d1 + d2;
        _checkSaved(id);
        (, uint256 none) = _call(id, ALL);
        eq(none, 0, "no step after the end");
    }

    /// `evaluate`, one call, one call a step, and a cut at every step: one
    /// status, one result, one step count.
    function _allWays(bytes32 key, uint256 arg) internal returns (Out memory want) {
        (want.status, want.result, want.steps) = preview(key, arg);
        _same(_whole(key, arg), want, "one call and evaluate");
        _same(_everyStep(key, arg), want, "one call a step and evaluate");
        for (uint256 k = 1; k < want.steps; k++) {
            _same(_cutAt(key, arg, k), want, "a cut at step k and evaluate");
        }
    }

    // ---- (a) cuts, eight books ----

    function test_cuts_constant() public {
        Out memory o = _allWays(_constant(), 0);
        eq(o.steps, 13, "13 steps");
        eq(o.result, keccak256("Done"), "the result");
    }

    function test_cuts_list_match() public {
        bytes32 key = _listMatch();
        for (uint256 n = 0; n <= 2; n++) {
            partCount = n;
            partSalt = bytes32(n);
            _allWays(key, 3);
        }
    }

    function test_cuts_nat_split() public {
        bytes32 key = _natSplit();
        _allWays(key, 0);
        _allWays(key, 4);
        _allWays(key, type(uint256).max);
    }

    function test_cuts_first_part_walk() public {
        partCount = 3;
        partSalt = "walk";
        Out memory o = _allWays(firstPartWalk(), 0);
        eq(o.steps, 21, "21 steps");
        eq(o.result, part(0)[0], "the first label of part 0");
    }

    function test_cuts_double() public {
        bytes32 key = _double();
        for (uint256 a = 0; a < 4; a++) {
            _allWays(key, a);
        }
    }

    function test_cuts_let_list() public {
        Out memory o = _allWays(_letList(6, false), 0);
        eq(o.status, VALUE, "a data list is taken");
        o = _allWays(_letList(6, true), 0);
        eq(o.status, STUCK, "a list with a lambda is Stuck at R6");
    }

    function test_cuts_let_var() public {
        partMode = REVERT; // the data check never opens the list
        _allWays(_letVar(0), 0);
        partMode = ANSWER;
        _allWays(_letVar(1), 7);
    }

    function test_cuts_part_selectors() public {
        partCount = 3;
        partSalt = "sel";
        for (uint256 d = 0; d < 3; d++) {
            Out memory o = _allWays(_partSelBook(d, 2), 0);
            eq(o.result, part(d)[2], "label 2 of part d");
        }
    }

    // ---- (c) runs stepped alternately in one transaction ----

    /// forge-config: default.isolate = false
    function test_runs_alternate_in_one_transaction() public {
        check(callsShareATransaction(), "the calls of this test share one transaction");
        partCount = 3;
        partSalt = "alternate";
        bytes32 dbl = _double();
        bytes32 walk = firstPartWalk();
        bytes32 list = _listMatch();
        bytes32[5] memory keys = [dbl, walk, dbl, list, walk];
        uint256[5] memory args = [uint256(3), 0, 3, 1, 0];
        uint256[5] memory sizes = [uint256(1), 1, 2, 3, 7];
        uint256[5] memory ids;
        Out[5] memory want;
        bool[5] memory ended;
        for (uint256 r = 0; r < 5; r++) {
            (want[r].status, want[r].result, want[r].steps) = preview(keys[r], args[r]);
            ids[r] = newRun(keys[r], args[r]);
        }
        uint256[5] memory total;
        uint256 left = 5;
        while (left != 0) {
            for (uint256 r = 0; r < 5; r++) {
                if (ended[r]) continue;
                (Out memory o, uint256 done) = _call(ids[r], sizes[r]);
                total[r] += done;
                for (uint256 q = 0; q < 5; q++) {
                    _checkSaved(ids[q]);
                }
                if (o.status != RUNNING) {
                    ended[r] = true;
                    left -= 1;
                    o.steps = total[r];
                    _same(o, want[r], "an alternating run and evaluate");
                } else {
                    eq(done, sizes[r], "a call that does not end the run does all its steps");
                }
            }
        }
    }

    // ---- flushes in the middle of one call ----

    /// `Nat.double` on 700 makes more than `Arena.LIMIT` bytes of nodes and
    /// frames in one call (more than 14,000 steps; a step makes at least one
    /// frame of 96 bytes or a node of 128 bytes in most rows), so the call
    /// flushes in its middle. The run in one call, and cut into calls of
    /// 997 steps, gives what `evaluate` gives.
    function test_flushes_in_the_middle_of_one_call() public {
        bytes32 key = _double();
        Out memory want;
        (want.status, want.result, want.steps) = preview(key, 700);
        check(want.steps > 14000, "a long run");
        _same(_whole(key, 700), want, "one call with mid-call flushes and evaluate");
        uint256 id = newRun(key, 700);
        Out memory o;
        o.status = RUNNING;
        uint256 total = 0;
        while (o.status == RUNNING) {
            uint256 done;
            (o, done) = _call(id, 997);
            total += done;
            uint256 nodes = _checkSaved(id);
            check(nodes > 0 || o.status != RUNNING, "the saved state reaches nodes");
        }
        o.steps = total;
        _same(o, want, "calls of 997 steps and evaluate");
    }

    /// Walking 260 parts in one call opens 260 lazy list cells (each calling
    /// `partLabels` and using the full `Arena.RESERVE`), exceeding
    /// `Arena.LIMIT` and flushing mid-call across external `partLabels` calls.
    function test_flushes_in_the_middle_of_a_list_walk() public {
        partCount = 260;
        partSalt = "list-midflush";
        bytes32 key = _walkParts();
        Out memory want;
        (want.status, want.result, want.steps) = preview(key, 0);
        eq(want.status, VALUE, "list walk finishes with Value");
        eq(want.result, part(259)[0], "returns the last part's first label");
        uint256 wholeId = newRun(key, 0);
        vm.record();
        (Out memory wholeOut, uint256 wholeDone) = _call(wholeId, ALL);
        (, bytes32[] memory writes) = vm.accesses(address(ev));
        wholeOut.steps = wholeDone;
        _checkSaved(wholeId);
        eq(ev.stateOf(address(this), wholeId).steps, wholeOut.steps, "the steps kept");
        // Without a mid-call flush, a call that finishes the run writes only the
        // five run header words in `Runs.save` (no arena nodes or frames).
        check(writes.length > 5, "list walk triggered a mid-call flush");
        _same(wholeOut, want, "one call list walk with mid-call flush and evaluate");

        uint256 id = newRun(key, 0);
        Out memory o;
        o.status = RUNNING;
        uint256 total = 0;
        while (o.status == RUNNING) {
            uint256 done;
            (o, done) = _call(id, 1500);
            total += done;
            uint256 nodes = _checkSaved(id);
            check(nodes > 0 || o.status != RUNNING, "saved state reads back");
        }
        o.steps = total;
        _same(o, want, "chunked list walk and evaluate");
    }

    // ---- which call writes a node that two runs share ----

    function _stepGas(uint256 id) internal returns (uint256 used) {
        vm.cool(address(ev));
        (,, uint256 done) = ev.run(id, 1);
        used = vm.lastCallGas().gasTotalUsed;
        eq(done, 1, "one step");
    }

    /// Two runs that make the same cell at row R6, with no earlier run that
    /// wrote it: the run that steps first writes the cell, whichever it is,
    /// and pays for it. This is why the gas tests of `FormEvaluator.t.sol`
    /// that compare two runs first step a run one step a call: a run to its
    /// end in one call writes no node, so the measured runs would differ by
    /// their order and not by what they are given.
    function test_the_first_run_to_make_a_shared_node_pays_for_it() public {
        bytes32 listKey = _letVar(0);
        partMode = REVERT;
        partCount = 1;
        uint256 a = newRun(listKey, 0);
        partCount = 10000;
        uint256 b = newRun(listKey, 0);
        ev.run(a, 9);
        ev.run(b, 9);
        uint256 gasB = _stepGas(b);
        uint256 gasA = _stepGas(a);
        check(gasB >= gasA + 20000, "the run that makes the cell first pays at least one new word for it");
    }
}
