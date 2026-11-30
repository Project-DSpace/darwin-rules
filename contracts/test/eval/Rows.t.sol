// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.38;

import {MachineBase} from "../utils/MachineBase.sol";
import {Build} from "../utils/Build.sol";
import {Groups} from "../utils/Groups.sol";
import {Step} from "../../src/eval/Step.sol";
import {Group} from "../../src/eval/Group.sol";

/// The rows of `MACHINE.md` section 5 and the end of a run (section 8), one
/// small definition each. Every case runs with `evaluate` and with `run` one
/// step a call, which must agree, and checks the status, the result and the
/// number of steps. The steps are counted by hand from the tables: the
/// first six steps of an entry `λx0 => λx1 => t` are always W5, R3 with A4,
/// W1, W5, R3 with A4 and W1 (`MACHINE.md` section 11.1), and step 7 is W7
/// or W6 on `t`.
contract RowsTest is MachineBase {
    using Build for Build.G;

    /// U, H0, H1 and H2 of `MACHINE.md` section 1.
    function test_label_hashes() public pure {
        eq(Step.U, keccak256("()"), "U");
        eq(Step.H0, keccak256("Q0"), "H0");
        eq(Step.H1, keccak256("Q1"), "H1");
        eq(Step.H2, keccak256("Q2"), "H2");
    }

    // ---- the worked examples of section 11 ----

    /// Section 11.1: `λx0 => λx1 => (.Done, ())` takes 13 steps for every
    /// argument and every list of parts.
    function test_example_constant_result() public {
        Build.G memory g = Build.start();
        bytes32 key = keep(g.group(g.two(g.result("Done"))));
        expect(key, 0, VALUE, keccak256("Done"), 13);
        expect(key, type(uint256).max, VALUE, keccak256("Done"), 13);
        partCount = 3;
        expect(key, 7, VALUE, keccak256("Done"), 13);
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

    /// Section 11.2 with no part: 15 steps. With one part, the list opens
    /// to a cell: W3 misses `Nil` (step 7), hits `Con` (step 8), and the case
    /// tree `B = λ{}` with a spine is W4 (step 9).
    function test_example_match_on_the_list() public {
        bytes32 key = _listMatch();
        expect(key, 5, VALUE, keccak256("Empty"), 15);
        partCount = 1;
        expect(key, 5, STUCK, 0, 9);
    }

    /// Section 11.3: `λx0 => λx1 => x0`; the final lazy number is expanded.
    function test_example_lazy_value_as_the_final_value() public {
        Build.G memory g = Build.start();
        bytes32 key = keep(g.group(g.two(g.var_(1))));
        expect(key, 0, VALUE, keccak256("Zero"), 9);
        expect(key, 1, STUCK, 0, 9);
        expect(key, type(uint256).max, STUCK, 0, 9);
    }

    /// The same with the lazy list as the final value: the end of the list
    /// is `(.Nil, ())`, a cell is not of the result's shape.
    function test_final_lazy_list() public {
        Build.G memory g = Build.start();
        bytes32 key = keep(g.group(g.two(g.var_(0))));
        expect(key, 0, VALUE, keccak256("Nil"), 9);
        partCount = 2;
        expect(key, 0, STUCK, 0, 9);
    }

    // ---- mode Eval ----

    /// Row E3: `Ann x T` evaluates `x` only: one step more than 11.1.
    function test_E3_annotation() public {
        Build.G memory g = Build.start();
        uint256 x = g.result("Done");
        uint256 t = g.rfl();
        bytes32 key = keep(g.group(g.two(g.ann(x, t))));
        expect(key, 0, VALUE, keccak256("Done"), 14);
    }

    function _let(uint8 q, bool useVar) internal returns (bytes32) {
        Build.G memory g = Build.start();
        uint256 v = g.lab("A");
        uint256 f = useVar ? g.resultOf(0) : g.result("B");
        return keep(g.group(g.two(g.let_(q, v, f))));
    }

    /// Row E4 at a live quantity, then rows E6 and R6: W7, E4, E6, R6, E10,
    /// E1, R4, E6, R5, R0.
    function test_E4_live_let() public {
        expect(_let(1, true), 0, VALUE, keccak256("A"), 16);
        expect(_let(2, true), 0, VALUE, keccak256("A"), 16);
    }

    /// Row E4 at Q0 adds a dead term; a body that does not use it goes on.
    function test_E4_let_at_Q0() public {
        expect(_let(0, false), 0, VALUE, keccak256("B"), 14);
    }

    /// Row E1 finds the dead term of a `let` at Q0: Stuck at step 10.
    function test_E1_dead_term_is_stuck() public {
        expect(_let(0, true), 0, STUCK, 0, 10);
    }

    /// Row R6: a `let` at Q2 whose value is a closure is Stuck.
    function test_R6_data_check_refuses_a_closure() public {
        Build.G memory g = Build.start();
        uint256 x = g.var_(0);
        uint256 v = g.lam(1, x);
        uint256 f = g.result("A");
        bytes32 key = keep(g.group(g.two(g.let_(2, v, f))));
        expect(key, 0, STUCK, 0, 10);
    }

    /// Row R6 on lazy values: the data check reads one flag, so a `let` at
    /// Q2 of the list or of the number takes the same steps for every size,
    /// and never opens the list (the part source refuses every call here).
    function test_R6_data_check_on_lazy_values() public {
        Build.G memory g = Build.start();
        uint256 v = g.var_(0);
        uint256 f = g.result("A");
        bytes32 listKey = keep(g.group(g.two(g.let_(2, v, f))));
        Build.G memory h = Build.start();
        uint256 w = h.var_(1);
        uint256 f2 = h.result("A");
        bytes32 natKey = keep(h.group(h.two(h.let_(2, w, f2))));

        partMode = REVERT;
        expect(listKey, 0, VALUE, keccak256("A"), 16);
        expect(natKey, type(uint256).max, VALUE, keccak256("A"), 16);
        partCount = 10000;
        expect(listKey, 0, VALUE, keccak256("A"), 16);
    }

    function _beta(uint8 appQ, uint8 lamQ, bool closureArg) internal returns (bytes32) {
        Build.G memory g = Build.start();
        uint256 body = g.resultOf(0);
        uint256 fn = g.lam(lamQ, body);
        uint256 x;
        if (closureArg) {
            uint256 y = g.var_(0);
            x = g.lam(1, y);
        } else {
            x = g.lab("A");
        }
        return keep(g.group(g.two(g.app(appQ, fn, x))));
    }

    /// Rows E9, E5, R1, E6 and R2 with case A1: W7, E9, E5, R1, E6, R2, E10,
    /// E1, R4, E6, R5, R0.
    function test_A1_beta() public {
        expect(_beta(1, 1, false), 0, VALUE, keccak256("A"), 18);
        expect(_beta(1, 2, false), 0, VALUE, keccak256("A"), 18);
    }

    /// Case A1 refuses a live argument for a lambda at Q0 and the reverse.
    function test_A1_quantities_must_agree() public {
        // R1 at Q0 applies at once (step 10).
        expect(_beta(0, 1, false), 0, STUCK, 0, 10);
        // R2 applies after the argument is a value (step 12).
        expect(_beta(1, 0, false), 0, STUCK, 0, 12);
    }

    /// Case A1: a lambda at Q2 refuses a closure.
    function test_A1_data_check() public {
        expect(_beta(1, 2, true), 0, STUCK, 0, 12);
    }

    /// Row R1 at Q0 with case A1: the argument is a dead term that the body
    /// does not use.
    function test_R1_argument_at_Q0() public {
        Build.G memory g = Build.start();
        uint256 body = g.result("B");
        uint256 fn = g.lam(0, body);
        uint256 x = g.lab("A");
        bytes32 key = keep(g.group(g.two(g.app(0, fn, x))));
        expect(key, 0, VALUE, keccak256("B"), 16);
    }

    function _rewrite(bool proof) internal returns (bytes32) {
        Build.G memory g = Build.start();
        uint256 e = proof ? g.rfl() : g.lab("X");
        uint256 p = g.lab("P");
        uint256 f = g.result("Done");
        return keep(g.group(g.two(g.rwt(e, p, f))));
    }

    /// Rows E11, E7 and R7: a proof goes on to `f`.
    function test_R7_rewrite_with_a_proof() public {
        expect(_rewrite(true), 0, VALUE, keccak256("Done"), 16);
    }

    /// Row R7: any value other than a proof is Stuck.
    function test_R7_rewrite_without_a_proof() public {
        expect(_rewrite(false), 0, STUCK, 0, 10);
    }

    function _meet(string memory a, string memory b) internal returns (bytes32) {
        Build.G memory g = Build.start();
        uint256 x = g.lab(a);
        uint256 y = g.lab(b);
        uint256 mn = g.min(x, y);
        uint256 u = g.lab("()");
        return keep(g.group(g.two(g.tup(1, mn, u))));
    }

    /// Rows E8, R8 and R9 for every pair of quantities: W7, E10, E8, E6, R8,
    /// E6, R9, R4, E6, R5, R0.
    function test_R9_meet() public {
        string[3] memory qs = ["Q0", "Q1", "Q2"];
        // The result of `Term.qmin` for (i, j), i the row and j the column.
        string[3][3] memory want = [["Q0", "Q0", "Q0"], ["Q0", "Q1", "Q1"], ["Q0", "Q1", "Q2"]];
        for (uint256 i = 0; i < 3; i++) {
            for (uint256 j = 0; j < 3; j++) {
                expect(_meet(qs[i], qs[j]), 0, VALUE, keccak256(bytes(want[i][j])), 17);
            }
        }
    }

    /// Row R9: a label that is not a quantity is Stuck (step 13).
    function test_R9_other_labels_are_stuck() public {
        expect(_meet("X", "Q1"), 0, STUCK, 0, 13);
        expect(_meet("Q1", "Q3"), 0, STUCK, 0, 13);
    }

    /// Row R9: a value that is not a label is Stuck.
    function test_R9_a_proof_is_stuck() public {
        Build.G memory g = Build.start();
        uint256 x = g.rfl();
        uint256 y = g.lab("Q1");
        uint256 mn = g.min(x, y);
        uint256 u = g.lab("()");
        bytes32 key = keep(g.group(g.two(g.tup(1, mn, u))));
        expect(key, 0, STUCK, 0, 13);
    }

    /// `λx0 => λx1 => (Min a b, ())`, with the argument's lazy number as `a`
    /// (`left`) or as `b`.
    function _meetLazy(bool left) internal returns (bytes32) {
        Build.G memory g = Build.start();
        uint256 x = left ? g.var_(1) : g.lab("Q1");
        uint256 y = left ? g.lab("Q1") : g.var_(1);
        uint256 mn = g.min(x, y);
        uint256 u = g.lab("()");
        return keep(g.group(g.two(g.tup(1, mn, u))));
    }

    /// Row R9: a lazy number is not a label, also when its number is the
    /// label hash of a quantity: Stuck at step 13, on either side.
    function test_R9_a_lazy_number_is_stuck() public {
        bytes32 l = _meetLazy(true);
        bytes32 r = _meetLazy(false);
        expect(l, uint256(Step.H0), STUCK, 0, 13);
        expect(l, uint256(Step.H2), STUCK, 0, 13);
        expect(r, uint256(Step.H0), STUCK, 0, 13);
        expect(r, uint256(Step.H2), STUCK, 0, 13);
    }

    /// Row E10 at Q0 and row R5: the pair at Q0 is not of the result's
    /// shape.
    function test_E10_pair_at_Q0() public {
        Build.G memory g = Build.start();
        uint256 a = g.lab("A");
        uint256 b = g.lab("()");
        bytes32 key = keep(g.group(g.two(g.tup(0, a, b))));
        expect(key, 0, STUCK, 0, 11);
    }

    // ---- section 8: the shapes of a final value ----

    function test_final_bare_label_is_stuck() public {
        Build.G memory g = Build.start();
        bytes32 key = keep(g.group(g.two(g.lab("A"))));
        expect(key, 0, STUCK, 0, 9);
    }

    function _pair(uint8 q, bool proofFirst, string memory second) internal returns (bytes32) {
        Build.G memory g = Build.start();
        uint256 a = proofFirst ? g.rfl() : g.lab("A");
        uint256 b = g.lab(second);
        return keep(g.group(g.two(g.tup(q, a, b))));
    }

    function test_final_other_shapes_are_stuck() public {
        expect(_pair(1, false, "B"), 0, STUCK, 0, 13);
        expect(_pair(2, false, "()"), 0, STUCK, 0, 13);
        expect(_pair(1, true, "()"), 0, STUCK, 0, 13);
        expect(_pair(1, false, "()"), 0, VALUE, keccak256("A"), 13);
    }

    // ---- section 5.5: the cases of an application ----

    /// `App Q1 (Prj (λ λ (x1, ()))) arg`: case A2 splits the pair and gives
    /// the first field.
    function _split(uint8 innerQ, uint256 resultVar) internal returns (Build.G memory g, uint256 fn) {
        g = Build.start();
        uint256 leaf = g.resultOf(resultVar);
        uint256 inner = g.lam(1, leaf);
        uint256 outer = g.lam(innerQ, inner);
        fn = g.prj(outer);
    }

    /// Case A2 on a pair: W7, E9, E5, R1, E10, E6, R4, E6, R5, R2 (A2), E5,
    /// R3 (A1), E5, R3 (A1), E10, E1, R4, E6, R5, R0.
    function test_A2_split_a_pair() public {
        (Build.G memory g, uint256 fn) = _split(1, 1);
        uint256 a = g.lab("A");
        uint256 b = g.lab("B");
        uint256 arg = g.tup(1, a, b);
        bytes32 key = keep(g.group(g.two(g.app(1, fn, arg))));
        expect(key, 0, VALUE, keccak256("A"), 26);
    }

    /// Case A2 on a pair at Q0: the first field is pushed with `fld(Q0, q)`,
    /// Q0, and a lambda at Q0 takes it.
    function test_A2_split_a_pair_at_Q0() public {
        (Build.G memory g, uint256 fn) = _split(0, 0);
        uint256 a = g.lab("A");
        uint256 b = g.lab("B");
        uint256 arg = g.tup(0, a, b);
        bytes32 key = keep(g.group(g.two(g.app(1, fn, arg))));
        expect(key, 0, VALUE, keccak256("B"), 24);
    }

    /// `App Q1 (Prj (λ λ (x1, ()))) x`, where `x` is `Var i`, or
    /// `Ann (Var i) Rfl` when `annotated` is true.
    function _splitLazy(uint256 i, bool annotated) internal returns (bytes32) {
        (Build.G memory g, uint256 fn) = _split(1, 1);
        uint256 arg = g.var_(i);
        if (annotated) {
            uint256 t = g.rfl();
            arg = g.ann(arg, t);
        }
        return keep(g.group(g.two(g.app(1, fn, arg))));
    }

    /// Row W2 expands the lazy number: `App Q1 (Prj ..) (Var 1)` is a match
    /// node. W6, W2 (the expansion), W1, W1, W7, E10, E1, R4, E6, R5, R0.
    function test_W2_expands_a_lazy_number() public {
        bytes32 key = _splitLazy(1, false);
        expect(key, 0, VALUE, keccak256("Zero"), 17);
        expect(key, 3, VALUE, keccak256("Succ"), 17);
        expect(key, type(uint256).max, VALUE, keccak256("Succ"), 17);
    }

    /// Row W2 expands the lazy list: the end label, or the cell label when
    /// there are parts (the part source is called).
    function test_W2_expands_a_lazy_list() public {
        bytes32 key = _splitLazy(0, false);
        expect(key, 0, VALUE, keccak256("Nil"), 17);
        partCount = 2;
        expect(key, 0, VALUE, keccak256("Con"), 17);
    }

    /// Case A2 expands the lazy number: the argument `Ann (Var 1) Rfl` is not
    /// a `Var` node, so the `App` is not a match node. W7, E9, E5, R1, E3,
    /// E1, R2 (A2, the expansion), E5, R3 (A1), E5, R3 (A1), E10, E1, R4, E6,
    /// R5, R0.
    function test_A2_expands_a_lazy_number() public {
        bytes32 key = _splitLazy(1, true);
        expect(key, 0, VALUE, keccak256("Zero"), 23);
        expect(key, 3, VALUE, keccak256("Succ"), 23);
        expect(key, type(uint256).max, VALUE, keccak256("Succ"), 23);
    }

    /// Case A2 expands the lazy list, with the argument `Ann (Var 0) Rfl`.
    function test_A2_expands_a_lazy_list() public {
        bytes32 key = _splitLazy(0, true);
        expect(key, 0, VALUE, keccak256("Nil"), 23);
        partCount = 2;
        expect(key, 0, VALUE, keccak256("Con"), 23);
    }

    function _splitOf(uint8 appQ) internal returns (bytes32) {
        Build.G memory g = Build.start();
        uint256 e = g.efq();
        uint256 fn = g.prj(e);
        uint256 x = g.lab("A");
        return keep(g.group(g.two(g.app(appQ, fn, x))));
    }

    /// Case A2 at Q0, and case A2 on a label: Stuck.
    function test_A2_stuck() public {
        expect(_splitOf(0), 0, STUCK, 0, 10);
        expect(_splitOf(1), 0, STUCK, 0, 12);
    }

    function _select(uint8 appQ, uint8 argKind) internal returns (bytes32) {
        Build.G memory g = Build.start();
        uint256 h = g.result("Hit");
        uint256 r = g.result("Miss");
        uint256 m = g.lam(1, r);
        uint256 fn = g.mat("A", h, m);
        uint256 x;
        if (argKind == 0) {
            x = g.lab("A");
        } else if (argKind == 1) {
            x = g.lab("B");
        } else if (argKind == 2) {
            x = g.rfl();
        } else if (argKind == 3) {
            x = g.var_(1);
        } else {
            uint256 v = g.var_(1);
            uint256 t = g.rfl();
            x = g.ann(v, t);
        }
        return keep(g.group(g.two(g.app(appQ, fn, x))));
    }

    /// Case A3: a hit evaluates `h`; a miss pushes the label and evaluates
    /// `m`, here a lambda that takes it.
    function test_A3_select() public {
        expect(_select(1, 0), 0, VALUE, keccak256("Hit"), 18);
        expect(_select(1, 1), 0, VALUE, keccak256("Miss"), 20);
    }

    /// Case A3: a proof, a lazy number or an argument at Q0 is Stuck. The
    /// lazy number comes as `Ann (Var 1) Rfl`, so the `App` is not a match
    /// node: W7, E9, E5, R1, E3, E1, R2 (A3, not a label).
    function test_A3_stuck() public {
        expect(_select(1, 2), 0, STUCK, 0, 12);
        expect(_select(1, 4), 0, STUCK, 0, 13);
        expect(_select(0, 0), 0, STUCK, 0, 10);
    }

    /// Row W3 on the lazy number: `App Q1 (Mat ..) (Var 1)` is a match node.
    /// W6 gives the lazy number to the `Mat`, and W3 finds no label: Stuck
    /// at step 8.
    function test_W3_lazy_number_is_stuck() public {
        expect(_select(1, 3), 0, STUCK, 0, 8);
    }

    function _applyTo(uint8 fnKind) internal returns (bytes32) {
        Build.G memory g = Build.start();
        uint256 fn;
        if (fnKind == 0) fn = g.lab("F");
        else if (fnKind == 1) fn = g.efq();
        else if (fnKind == 2) fn = g.rfl();
        else fn = g.var_(1);
        uint256 x = g.lab("A");
        return keep(g.group(g.two(g.app(1, fn, x))));
    }

    /// Case A5: a label, a closure of `Efq`, a proof and a lazy number take
    /// no argument.
    function test_A5_stuck() public {
        expect(_applyTo(0), 0, STUCK, 0, 12);
        expect(_applyTo(1), 0, STUCK, 0, 12);
        expect(_applyTo(2), 0, STUCK, 0, 12);
        expect(_applyTo(3), 0, STUCK, 0, 12);
    }

    /// Case A5 on a lazy number whose number is the node pointer of a
    /// stored `Lam` node (here the entry's own root): a lazy number is not a
    /// closure, so it takes no argument, Stuck at step 12.
    function test_A5_a_lazy_number_is_not_a_closure() public {
        bytes32 key = _applyTo(3);
        (address code,) = store.codeOf(key);
        uint256 root = Group.bodyRoot(code, 0);
        expect(key, root, STUCK, 0, 12);
    }

    /// Case A5: a pair takes no argument.
    function test_A5_a_pair_is_stuck() public {
        Build.G memory g = Build.start();
        uint256 fn = g.result("P");
        uint256 x = g.lab("A");
        bytes32 key = keep(g.group(g.two(g.app(1, fn, x))));
        expect(key, 0, STUCK, 0, 16);
    }

    // ---- mode Walk ----

    /// Row W1: the entry's first lambda at Q0 refuses the live argument.
    function test_W1_quantities_must_agree() public {
        Build.G memory g = Build.start();
        uint256 r = g.result("Done");
        uint256 inner = g.lam(1, r);
        bytes32 key = keep(g.group(g.lam(0, inner)));
        expect(key, 0, STUCK, 0, 3);
    }

    /// Row W1 at Q2 takes the lazy values as data, in one step each, for
    /// every argument and every number of parts.
    function test_W1_data_check_on_lazy_values() public {
        Build.G memory g = Build.start();
        uint256 r = g.result("Done");
        uint256 inner = g.lam(2, r);
        bytes32 key = keep(g.group(g.lam(2, inner)));
        partMode = REVERT;
        expect(key, type(uint256).max, VALUE, keccak256("Done"), 13);
        partCount = 10000;
        expect(key, 0, VALUE, keccak256("Done"), 13);
    }

    /// A call `App Q1 (Ref F) (λx => x)`: E9, E2 (by key), W5, R1, E5, R2
    /// with A4, then W1 on F's lambda.
    function _callWithClosure(uint8 lamQ) internal returns (bytes32) {
        Build.G memory f = Build.start();
        uint256 r = f.result("Done");
        bytes32 fKey = keep(f.group(f.lam(lamQ, r)));
        Build.G memory g = Build.start();
        uint256 ref = g.refKey(fKey);
        uint256 v = g.var_(0);
        uint256 x = g.lam(1, v);
        return keep(g.group(g.two(g.app(1, ref, x))));
    }

    /// Row W1: a lambda at Q2 refuses a closure (step 14); at Q1 it takes it.
    function test_W1_data_check_refuses_a_closure() public {
        expect(_callWithClosure(2), 0, STUCK, 0, 14);
        expect(_callWithClosure(1), 0, VALUE, keccak256("Done"), 21);
    }

    /// Row W2 with Q0 in the spine, from row W6 on `App Q0 (Prj λ{}) x1`.
    function test_W2_Q0_is_stuck() public {
        Build.G memory g = Build.start();
        uint256 e = g.efq();
        uint256 fn = g.prj(e);
        uint256 x = g.var_(0);
        bytes32 key = keep(g.group(g.two(g.app(0, fn, x))));
        expect(key, 0, STUCK, 0, 8);
    }

    /// Row W2 on a label: the list's end opens to `(.Nil, ())`, `Mat Nil`
    /// hits, and `Prj` meets `label(U)`.
    function test_W2_a_label_is_stuck() public {
        Build.G memory g = Build.start();
        uint256 e1 = g.efq();
        uint256 p1 = g.prj(e1);
        uint256 e2 = g.efq();
        uint256 nilArm = g.mat("Nil", p1, e2);
        bytes32 key = keep(g.group(g.lam(1, g.prj(nilArm))));
        expect(key, 0, STUCK, 0, 8);
    }

    /// Row W3 on a lazy list, which is not a label.
    function test_W3_a_lazy_value_is_stuck() public {
        Build.G memory g = Build.start();
        uint256 h = g.efq();
        uint256 m = g.efq();
        uint256 arm = g.mat("X", h, m);
        bytes32 key = keep(g.group(g.lam(1, arm)));
        expect(key, 0, STUCK, 0, 6);
    }

    /// Row W4: `λ{}` with an argument (step 1 is W5, step 2 is R3 with A4).
    function test_W4_empty_match() public {
        Build.G memory g = Build.start();
        bytes32 key = keep(g.group(g.efq()));
        expect(key, 0, STUCK, 0, 3);
    }

    /// Rows W2 (on the list, the cell and the record), W3, W1 and W6 walk to
    /// the first label of part 0: W5, R3, W1, W5, R3, W2, W3, W2, W1, W2, W1,
    /// W3, W6, W2, W3, W2, W1, W1, W7, E1, R0.
    function test_W6_walks_to_the_first_part() public {
        bytes32 key = firstPartWalk();
        partSalt = "first part";
        partCount = 1;
        expect(key, 0, VALUE, part(0)[0], 21);
        partCount = 3;
        expect(key, 9, VALUE, part(0)[0], 21);
        // With no part, `Mat Con` misses and `λ{}` with a spine is W4.
        partCount = 0;
        expect(key, 0, STUCK, 0, 8);
    }

    /// `App Q0 (Ref G) (.A)` where G's body is `λ0 x => body`: the walk of
    /// G binds the dead term of the argument.
    function _callWithDeadTerm(bool liveUse) internal returns (bytes32) {
        Build.G memory f = Build.start();
        uint256 body;
        if (liveUse) {
            uint256 e = f.efq();
            uint256 fn = f.prj(e);
            uint256 x = f.var_(0);
            body = f.app(1, fn, x);
        } else {
            uint256 r = f.result("Done");
            uint256 fn = f.lam(0, r);
            uint256 x = f.var_(0);
            body = f.app(0, fn, x);
        }
        bytes32 fKey = keep(f.group(f.lam(0, body)));
        Build.G memory g = Build.start();
        uint256 ref = g.refKey(fKey);
        uint256 a = g.lab("A");
        return keep(g.group(g.two(g.app(0, ref, a))));
    }

    /// Row W6: a dead term at a live quantity is Stuck (step 13); at Q0 the
    /// walk goes on.
    function test_W6_dead_terms() public {
        expect(_callWithDeadTerm(true), 0, STUCK, 0, 13);
        expect(_callWithDeadTerm(false), 0, VALUE, keccak256("Done"), 21);
    }

    /// Row W6 at Q0 with an index that the environment does not have (a
    /// store refuses such a body; this store runs no check): Stuck at step
    /// 7, `λx0 => λx1 => App Q0 (λ0 _ => (.Done, ())) (Var 5)`.
    function test_W6_a_too_short_environment_is_stuck() public {
        Build.G memory g = Build.start();
        uint256 r = g.result("Done");
        uint256 fn = g.lam(0, r);
        uint256 x = g.var_(5);
        bytes32 key = keep(g.group(g.two(g.app(0, fn, x))));
        expect(key, 0, STUCK, 0, 7);
    }

    /// `F = λ1 y => App Q0 f (Var 0)`, and the entry
    /// `λx0 => λx1 => App Q1 (Ref F) arg`. The walk of `F` binds the value of
    /// `arg` to `y`, and row W6 gives it to `f` at Q0: `Give(Q0, y)`, a live
    /// value at Q0.
    function _callQ0(bytes memory fGroupOf, uint8 argKind) internal returns (bytes32) {
        bytes32 fKey = keep(fGroupOf);
        Build.G memory g = Build.start();
        uint256 ref = g.refKey(fKey);
        uint256 arg;
        if (argKind == 0) {
            arg = g.lab("A");
        } else {
            uint256 a = g.lab("A");
            uint256 b = g.lab("B");
            arg = g.tup(argKind == 1 ? 1 : 0, a, b);
        }
        return keep(g.group(g.two(g.app(1, ref, arg))));
    }

    /// `Mat "A" (.Hit, ()) (λ0 _ => (.Miss, ()))`.
    function _matchA(Build.G memory g) internal pure returns (uint256) {
        uint256 h = g.result("Hit");
        uint256 r = g.result("Miss");
        uint256 m = g.lam(0, r);
        return g.mat("A", h, m);
    }

    /// Row W3 at Q0 with a label: Stuck. W7, E9, E2, W5, R1, E6, R2 (A4),
    /// W1, W6, W3 (step 16).
    function test_W3_Q0_with_a_label_is_stuck() public {
        Build.G memory f = Build.start();
        uint256 fn = _matchA(f);
        uint256 x = f.var_(0);
        uint256 body = f.app(0, fn, x);
        bytes32 key = _callQ0(f.group(f.lam(1, body)), 0);
        expect(key, 0, STUCK, 0, 16);
    }

    /// Case A3 at Q0 with a label: Stuck. In `F`, `f` is
    /// `App Q1 (λ1 z => Mat "A" ..) (.B)`: row W6 pushes `Give(Q0, y)`, row W7
    /// leaves it on the stack, and row R3 applies the closure of the `Mat`
    /// to it. W7, E9, E2, W5, R1, E6, R2 (A4), W1, W6, W7, E9, E5, R1, E6,
    /// R2 (A1), E5, R3 (A3, step 23).
    function test_A3_Q0_with_a_label_is_stuck() public {
        Build.G memory f = Build.start();
        uint256 lz = f.lam(1, _matchA(f));
        uint256 b = f.lab("B");
        uint256 inner = f.app(1, lz, b);
        uint256 x = f.var_(0);
        uint256 body = f.app(0, inner, x);
        bytes32 key = _callQ0(f.group(f.lam(1, body)), 0);
        expect(key, 0, STUCK, 0, 23);
    }

    /// Case A2 at Q0 with a value that opens (the argument's lazy number):
    /// Stuck. `λx0 => λx1 => App Q0 (App Q1 (λ1 z => Prj (λ0 a => λ0 b =>
    /// (.Split, ()))) (.B)) (Var 1)`: W6, W7, E9, E5, R1, E6, R2 (A1), E5,
    /// R3 (A2, step 15).
    function test_A2_Q0_with_a_lazy_number_is_stuck() public {
        Build.G memory g = Build.start();
        uint256 lz = g.lam(1, g.prj(g.lam(0, g.lam(0, g.result("Split")))));
        uint256 b = g.lab("B");
        uint256 inner = g.app(1, lz, b);
        uint256 x = g.var_(1);
        bytes32 key = keep(g.group(g.two(g.app(0, inner, x))));
        expect(key, 0, STUCK, 0, 15);
        expect(key, 5, STUCK, 0, 15);
    }

    /// Row W2 on a pair at Q0: the second field is pushed at the spine's
    /// quantity and the first at `fld(Q0, q)`, Q0. `F = Prj (λ0 a => λ1 b =>
    /// (b, ()))` on `(0 .A, .B)`: W7, E9, E2, W5, R1, E10, E6, R5, R2 (A4),
    /// W2, W1, W1, W7, E10, E1, R4, E6, R5, R0.
    function test_W2_splits_a_pair_at_Q0() public {
        Build.G memory f = Build.start();
        uint256 leaf = f.resultOf(0);
        uint256 lb = f.lam(1, leaf);
        uint256 la = f.lam(0, lb);
        bytes32 key = _callQ0(f.group(f.prj(la)), 2);
        expect(key, 0, VALUE, keccak256("B"), 25);
    }

    /// Section 8: a pair whose second field is a lazy number is not of the
    /// result's shape, also when the number is U: `λx0 => λx1 => (.A, x0)`.
    /// W7, E10, E6, R4, E1, R5, R0 (step 13).
    function test_final_second_field_a_lazy_number_is_stuck() public {
        Build.G memory g = Build.start();
        uint256 a = g.lab("A");
        uint256 b = g.var_(1);
        bytes32 key = keep(g.group(g.two(g.tup(1, a, b))));
        expect(key, uint256(Step.U), STUCK, 0, 13);
        expect(key, 0, STUCK, 0, 13);
    }

    // ---- row E2 ----

    /// Row E2 by key, and by position for the recursive call: the entry
    /// calls `Nat.double` of `FORMAT.md` section 14 on the argument. Double
    /// zero is `(.Zero, ())`; the double of a larger number is a successor,
    /// which is not of the result's shape. Steps for zero: W7, E9, E2, W5,
    /// R1, E1, R2 with A4, W2, W3, W3, W7, E10, E6, R4, E6, R5, R0.
    function test_E2_calls_by_key_and_by_position() public {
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
        bytes32 key = keep(g.group(g.two(g.app(1, ref, x))));
        expect(key, 0, VALUE, keccak256("Zero"), 23);
        (uint256 s1,, uint256 n1) = both(key, 1);
        (uint256 s3,, uint256 n3) = both(key, 3);
        eq(s1, STUCK, "double one is a successor");
        eq(s3, STUCK, "double three is a successor");
        check(n3 > n1 && n1 > 23, "each recursive call adds steps");
    }

    /// Row E2 by position: the member's own body, with no argument, is a
    /// waiting call, which is not of the result's shape.
    function test_E2_by_position() public {
        Build.G memory g = Build.start();
        bytes32 key = keep(g.group(g.two(g.refPos(0))));
        expect(key, 0, STUCK, 0, 10);
    }

    /// Row E2 walks the member's body in the empty environment, whatever
    /// the environment of the reference: a body `Var 0` (which a store
    /// refuses; this store runs no check) is Stuck at row E1 (step 10), and
    /// does not find the caller's `x1`. W7, E2, W7, E1.
    function test_E2_walks_in_the_empty_environment() public {
        Build.G memory f = Build.start();
        bytes32 fKey = keep(f.group(f.var_(0)));
        Build.G memory g = Build.start();
        bytes32 key = keep(g.group(g.two(g.refKey(fKey))));
        expect(key, 0, STUCK, 0, 10);
    }

    /// Row E2 with a key that the store does not hold: Stuck at step 8.
    function test_E2_unknown_key_is_stuck() public {
        Build.G memory g = Build.start();
        bytes32 key = keep(g.group(g.two(g.refKey(keccak256("not stored")))));
        expect(key, 0, STUCK, 0, 8);
    }
}
