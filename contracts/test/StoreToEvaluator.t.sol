// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.38;

import {MachineBase} from "./utils/MachineBase.sol";
import {Build} from "./utils/Build.sol";
import {Groups} from "./utils/Groups.sol";
import {IFormEvaluator} from "../src/IFormEvaluator.sol";
import {FormEvaluator} from "../src/FormEvaluator.sol";
import {FormStore} from "../src/FormStore.sol";

/// The store and the evaluator together. Each group is stored with
/// `FormStore.store`, which runs the checks of `FORMAT.md` section 12.1 and
/// keeps the group as code. A `FormEvaluator` built on that store runs each
/// entry with `begin`, `seal` and one `run` call for each step, and with
/// `evaluate`. Each run gives the status, the result and the step count that
/// the tests on `FixedStore` give, and the same as a second evaluator on a
/// `FixedStore` that holds the same groups at other addresses.
contract StoreToEvaluatorTest is MachineBase {
    using Build for Build.G;

    FormStore internal fs;

    /// The evaluator on the `FixedStore` of `MachineBase`.
    FormEvaluator internal fixedEv;

    uint256 private nextCode = 0x40000;

    function setUp() public override {
        super.setUp();
        fixedEv = ev;
        fs = new FormStore();
        // The runs of `MachineBase` (`both`, `expect`) use `ev`.
        ev = new FormEvaluator(fs);
    }

    /// Stores `g` with `FormStore.store`, and puts the same code at a new
    /// address of the `FixedStore` for each key. Returns the keys.
    function put(bytes memory g) internal returns (bytes32[] memory keys) {
        keys = fs.store(g);
        (address kept,) = fs.codeOf(keys[0]);
        assertEq(kept.code, Groups.code(g), "the store keeps the byte 0x00 and the group");
        address code = address(uint160(nextCode));
        nextCode += 1;
        vm.etch(code, Groups.code(g));
        for (uint256 p = 0; p < keys.length; ++p) {
            store.set(keys[p], code, uint32(p));
        }
    }

    /// Both ways on the store, and `evaluate` on the `FixedStore`: one
    /// status, one result and one step count.
    function same(bytes32 key, uint256 arg) internal returns (uint256 status, bytes32 result, uint256 steps) {
        (status, result, steps) = both(key, arg);
        (IFormEvaluator.RunStatus s, bytes32 r, uint256 n) = fixedEv.evaluate(key, arg, runLabels(), parts());
        eq(uint256(s), status, "the evaluator on the FixedStore: status");
        eq(r, result, "the evaluator on the FixedStore: result");
        eq(n, steps, "the evaluator on the FixedStore: steps");
    }

    /// `same`, with the status, the result and the step count that
    /// `MACHINE.md` gives.
    function want(bytes32 key, uint256 arg, uint256 status, bytes32 result, uint256 steps) internal {
        (uint256 s, bytes32 r, uint256 n) = same(key, arg);
        eq(s, status, "status");
        eq(r, result, "result");
        eq(n, steps, "steps");
    }

    // ---------------------------------------------------------------------
    // The worked examples of FORMAT.md
    // ---------------------------------------------------------------------

    function test_format_examples_have_their_keys() public {
        bytes32[] memory keys = put(Groups.nat());
        eq(keys.length, 2, "example 1 has two members");
        eq(keys[0], Groups.NAT_ARMS_KEY, "the key of Nat.arms");
        eq(keys[1], Groups.NAT_KEY, "the key of Nat");
        keys = put(Groups.natDouble());
        eq(keys.length, 1, "example 2 has one member");
        eq(keys[0], Groups.NAT_DOUBLE_KEY, "the key of Nat.double");
    }

    /// `λx0 => λx1 => Nat.double x0` on the numbers 0 to 3: the recursive
    /// calls of `Nat.double` (`FORMAT.md` section 14) go through the store's
    /// record of each key. Double 0 is `(.Zero, ())`, a Value; a larger
    /// number is `(.Succ, ...)`, whose second field is not `()`, so Stuck.
    function test_format_example_2_runs() public {
        put(Groups.nat());
        put(Groups.natDouble());
        Build.G memory g = Build.start();
        uint256 ref = g.refKey(Groups.NAT_DOUBLE_KEY);
        uint256 x = g.var_(1);
        bytes32 entry = put(g.group(g.two(g.app(1, ref, x))))[0];
        (uint256 s, bytes32 r,) = same(entry, 0);
        eq(s, VALUE, "double 0: Value");
        eq(r, keccak256("Zero"), "double 0: the zero label");
        for (uint256 a = 1; a < 4; a++) {
            (s, r,) = same(entry, a);
            eq(s, STUCK, "double of 1 or more: Stuck");
            eq(r, 0, "double of 1 or more: no result");
        }
    }

    // ---------------------------------------------------------------------
    // The worked examples of MACHINE.md section 11
    // ---------------------------------------------------------------------

    /// Section 11.1: `λx0 => λx1 => (.Done, ())`, 13 steps for every
    /// argument and every list of parts.
    function test_example_11_1() public {
        Build.G memory g = Build.start();
        bytes32 key = put(g.group(g.two(g.result("Done"))))[0];
        want(key, 0, VALUE, keccak256("Done"), 13);
        want(key, 7, VALUE, keccak256("Done"), 13);
        partCount = 3;
        want(key, type(uint256).max, VALUE, keccak256("Done"), 13);
    }

    /// Section 11.2: the list opens at step 6. With no part, 15 steps and
    /// the result `Empty`; with two parts, `Mat Nil` misses and the arm
    /// `λ{.Con: λ{}; λ{}}` ends Stuck at step 9.
    function test_example_11_2() public {
        Build.G memory g = Build.start();
        uint256 leaf = g.result("Empty");
        uint256 e1 = g.efq();
        uint256 unitArm = g.mat("()", leaf, e1);
        uint256 b = g.efq();
        uint256 e2 = g.efq();
        uint256 conArm = g.mat("Con", b, e2);
        uint256 nilArm = g.mat("Nil", unitArm, conArm);
        bytes32 key = put(g.group(g.lam(1, g.prj(nilArm))))[0];
        want(key, 5, VALUE, keccak256("Empty"), 15);
        partCount = 2;
        want(key, 3, STUCK, 0, 9);
    }

    /// Section 11.3: `λx0 => λx1 => x0`, 9 steps. The final lazy number is
    /// `(.Zero, ())` for 0, a Value, and Stuck for 1 or more.
    function test_example_11_3() public {
        Build.G memory g = Build.start();
        uint256 v = g.var_(1);
        bytes32 key = put(g.group(g.two(v)))[0];
        want(key, 0, VALUE, keccak256("Zero"), 9);
        want(key, 1, STUCK, 0, 9);
        want(key, type(uint256).max, STUCK, 0, 9);
    }

    /// The walk to the first label of part 0 (`MachineBase`): 21 steps with
    /// parts, and row W4 at step 8 with none.
    function test_first_part_walk() public {
        bytes32 key = put(firstPartWalkGroup())[0];
        partCount = 3;
        partSalt = "store";
        want(key, 0, VALUE, part(0)[0], 21);
        partCount = 0;
        want(key, 0, STUCK, 0, 8);
    }

    // ---------------------------------------------------------------------
    // Groups that the store accepts and that are not well typed
    // ---------------------------------------------------------------------

    /// `λx0 => λx1 => (.a .b)`: a label applied to a label. The group is
    /// closed and passes every check of the store, which runs no type check
    /// (`IFormStore`), but no type gives a label an argument.
    /// Steps 1 to 7 are those of section 11.1 up to `W7`; then `E9`, `E6`,
    /// `R1`, `E6`, and at step 12 row `R2` applies `label(a)` to `label(b)`:
    /// case `A5`, Stuck.
    function test_ill_typed_group_ends_stuck_through_A5() public {
        Build.G memory g = Build.start();
        uint256 a = g.lab("a");
        uint256 b = g.lab("b");
        bytes32 key = put(g.group(g.two(g.app(1, a, b))))[0];
        want(key, 0, STUCK, 0, 12);
        want(key, 9, STUCK, 0, 12);
    }

    /// `λ{(,): λ{}}`, whose type `Rfl` is not a function type: the argument
    /// opens at step 3, and step 4 is row `W4`, Stuck.
    function test_ill_typed_group_ends_stuck_through_W4() public {
        Build.G memory g = Build.start();
        uint256 e = g.efq();
        bytes32 key = put(g.group(g.prj(e)))[0];
        want(key, 4, STUCK, 0, 4);
    }

    // ---------------------------------------------------------------------
    // Keys that the store does not hold
    // ---------------------------------------------------------------------

    function test_a_key_the_store_does_not_hold() public {
        bytes32 key = keccak256("not stored");
        vm.expectRevert(abi.encodeWithSelector(IFormEvaluator.UnknownKey.selector, key));
        ev.begin(1, key, 0, runLabels());
        vm.expectRevert(abi.encodeWithSelector(IFormEvaluator.UnknownKey.selector, key));
        ev.evaluate(key, 0, runLabels(), parts());
    }
}
