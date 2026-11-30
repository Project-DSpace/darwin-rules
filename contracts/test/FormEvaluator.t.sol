// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.38;

import {TestBase} from "./utils/TestBase.sol";
import {Groups, FixedStore} from "./utils/Groups.sol";
import {Build} from "./utils/Build.sol";
import {MachineBase} from "./utils/MachineBase.sol";
import {IFormEvaluator} from "../src/IFormEvaluator.sol";
import {FormEvaluator} from "../src/FormEvaluator.sol";
import {Slots} from "../src/eval/Slots.sol";
import {Values} from "../src/eval/Values.sol";
import {Group} from "../src/eval/Group.sol";
import {Env} from "../src/eval/Env.sol";
import {Step} from "../src/eval/Step.sol";
import {Runs, Frames} from "../src/eval/Machine.sol";
import {callsShareATransaction} from "./utils/Transactions.sol";

/// `begin`, `seal` and `stateOf`, with a store that holds the group of
/// `FORMAT.md` section 13.
contract FormEvaluatorBeginTest is TestBase {
    address internal constant NAT = address(0x1000);
    address internal constant OTHER = address(0xBEEF);
    uint256 private constant PTR_BITS = (1 << 192) - 1;

    FixedStore internal store;
    FormEvaluator internal ev;

    function setUp() public {
        vm.etch(NAT, Groups.code(Groups.nat()));
        store = new FixedStore();
        store.set(Groups.NAT_ARMS_KEY, NAT, 0);
        store.set(Groups.NAT_KEY, NAT, 1);
        ev = new FormEvaluator(store);
    }

    function _labels() internal pure returns (IFormEvaluator.RunLabels memory l) {
        l.cell = keccak256("List.Cons");
        l.end = keccak256("List.Nil");
        l.record = keccak256("Record");
        l.zero = keccak256("Nat.Zero");
        l.succ = keccak256("Nat.Succ");
    }

    function _word(uint256 slot) internal view returns (bytes32) {
        return vm.load(address(ev), bytes32(slot));
    }

    function test_form_store() public view {
        check(address(ev.formStore()) == address(store), "the store given at construction");
    }

    function test_begin_keeps_the_inputs() public {
        ev.begin(7, Groups.NAT_ARMS_KEY, 42, _labels());
        IFormEvaluator.RunState memory st = ev.stateOf(address(this), 7);
        eq(uint256(st.status), uint256(IFormEvaluator.RunStatus.Begun), "Begun");
        eq(st.entryKey, Groups.NAT_ARMS_KEY, "entry key");
        eq(st.argument, 42, "argument");
        eq(st.labels.cell, keccak256("List.Cons"), "cell");
        eq(st.labels.end, keccak256("List.Nil"), "end");
        eq(st.labels.record, keccak256("Record"), "record");
        eq(st.labels.zero, keccak256("Nat.Zero"), "zero");
        eq(st.labels.succ, keccak256("Nat.Succ"), "succ");
        eq(st.count, 0, "no count before seal");
        eq(st.steps, 0, "no step");
        eq(st.result, 0, "no result");
    }

    /// The initial state of `MACHINE.md` section 5.4, read from the
    /// evaluator's storage at the slots of the layout.
    function test_begin_writes_the_initial_state() public {
        ev.begin(7, Groups.NAT_ARMS_KEY, 42, _labels());
        uint256 base = Slots.runBase(address(this), 7);
        uint256 head = uint256(_word(base + Runs.HEAD));
        eq(head & 0xff, Runs.BEGUN, "status");
        eq((head >> 8) & 0xff, Runs.WALK, "mode Walk");
        eq((head >> 16) & PTR_BITS, Group.ptr(NAT, 121), "the body root of Nat.arms");
        eq(_word(base + Runs.REF), 0, "the empty environment");
        eq(uint256(_word(base + Runs.SPINE)), 0, "the empty spine");
        eq(uint256(_word(base + Runs.DEPTH)), 2, "two frames");

        uint256 f = Slots.frameBase(base);
        bytes32 give = Frames.head(Frames.GIVE, 1, 0);
        bytes32 list0 = Values.make(Values.meta(Values.LAZY_LIST, 1, 0), 0, 0, 0);
        bytes32 nat42 = Values.make(Values.meta(Values.LAZY_NAT, 1, 0), bytes32(uint256(42)), 0, 0);
        eq(_word(f), give, "frame 0 is Give at Q1");
        eq(_word(f + 1), list0, "frame 0 holds the lazy list from 0");
        eq(_word(f + 2), give, "frame 1 is Give at Q1");
        eq(_word(f + 3), nat42, "frame 1 holds the lazy number of the argument");
        eq(uint256(_word(Slots.nodeBase(nat42))), 42, "the lazy number's word");
    }

    function test_begin_finds_the_member_of_the_key() public {
        ev.begin(1, Groups.NAT_KEY, 0, _labels());
        uint256 head = uint256(_word(Slots.runBase(address(this), 1)));
        eq((head >> 16) & PTR_BITS, Group.ptr(NAT, 191), "the body root of Nat, member 1");
    }

    function test_begin_takes_any_argument() public {
        ev.begin(1, Groups.NAT_KEY, type(uint256).max, _labels());
        eq(ev.stateOf(address(this), 1).argument, type(uint256).max, "argument");
    }

    function test_begin_refuses_a_key_the_store_does_not_hold() public {
        vm.expectRevert(abi.encodeWithSelector(IFormEvaluator.UnknownKey.selector, Groups.NAT_DOUBLE_KEY));
        ev.begin(1, Groups.NAT_DOUBLE_KEY, 0, _labels());
        eq(uint256(ev.stateOf(address(this), 1).status), 0, "no run");
    }

    function test_begin_refuses_a_used_id() public {
        ev.begin(7, Groups.NAT_ARMS_KEY, 1, _labels());
        vm.expectRevert(abi.encodeWithSelector(IFormEvaluator.AlreadyBegun.selector, uint256(7)));
        ev.begin(7, Groups.NAT_KEY, 2, _labels());
    }

    /// The key is checked first: a used id with a key that is not stored
    /// gives `UnknownKey`.
    function test_begin_checks_the_key_first() public {
        ev.begin(7, Groups.NAT_ARMS_KEY, 1, _labels());
        vm.expectRevert(abi.encodeWithSelector(IFormEvaluator.UnknownKey.selector, Groups.NAT_DOUBLE_KEY));
        ev.begin(7, Groups.NAT_DOUBLE_KEY, 2, _labels());
    }

    function test_runs_are_kept_per_owner() public {
        ev.begin(7, Groups.NAT_ARMS_KEY, 1, _labels());
        vm.prank(OTHER);
        ev.begin(7, Groups.NAT_KEY, 2, _labels());
        eq(ev.stateOf(address(this), 7).entryKey, Groups.NAT_ARMS_KEY, "this owner's run");
        eq(ev.stateOf(OTHER, 7).entryKey, Groups.NAT_KEY, "the other owner's run");
    }

    function test_seal_fixes_the_count() public {
        ev.begin(7, Groups.NAT_ARMS_KEY, 1, _labels());
        ev.seal(7, 3);
        IFormEvaluator.RunState memory st = ev.stateOf(address(this), 7);
        eq(uint256(st.status), uint256(IFormEvaluator.RunStatus.Running), "Running");
        eq(st.count, 3, "count");
        eq(st.steps, 0, "no step");
        eq(st.result, 0, "no result while Running");
        uint256 head = uint256(_word(Slots.runBase(address(this), 7)));
        eq((head >> 8) & 0xff, Runs.WALK, "the mode does not change");
        eq((head >> 16) & PTR_BITS, Group.ptr(NAT, 121), "the node does not change");
    }

    function test_seal_takes_zero_parts() public {
        ev.begin(7, Groups.NAT_ARMS_KEY, 1, _labels());
        ev.seal(7, 0);
        eq(uint256(ev.stateOf(address(this), 7).status), uint256(IFormEvaluator.RunStatus.Running), "Running");
    }

    function test_seal_refuses_a_run_not_begun() public {
        vm.expectRevert(abi.encodeWithSelector(IFormEvaluator.NotBegun.selector, uint256(8)));
        ev.seal(8, 0);
    }

    function test_seal_refuses_a_sealed_run() public {
        ev.begin(7, Groups.NAT_ARMS_KEY, 1, _labels());
        ev.seal(7, 1);
        vm.expectRevert(abi.encodeWithSelector(IFormEvaluator.AlreadySealed.selector, uint256(7)));
        ev.seal(7, 2);
    }

    function test_another_caller_cannot_seal_a_run() public {
        ev.begin(7, Groups.NAT_ARMS_KEY, 1, _labels());
        vm.expectRevert(abi.encodeWithSelector(IFormEvaluator.NotBegun.selector, uint256(7)));
        vm.prank(OTHER);
        ev.seal(7, 1);
        eq(uint256(ev.stateOf(address(this), 7).status), uint256(IFormEvaluator.RunStatus.Begun), "still Begun");
    }

    function test_state_of_a_run_that_does_not_exist() public view {
        IFormEvaluator.RunState memory st = ev.stateOf(OTHER, 123);
        eq(uint256(st.status), 0, "None");
        eq(st.entryKey, 0, "entry key");
        eq(st.argument, 0, "argument");
        eq(st.labels.cell, 0, "labels");
        eq(st.count, 0, "count");
        eq(st.steps, 0, "steps");
        eq(st.result, 0, "result");
    }
}

/// `run` and `evaluate`: the checks, the step limit, the part source, the
/// isolation of `evaluate`, and the gas of one step against the size of the
/// input.
contract FormEvaluatorRunTest is MachineBase {
    using Build for Build.G;

    address internal constant OTHER = address(0xBEEF);

    /// `λx0 => λx1 => (.Done, ())`: 13 steps (`MACHINE.md` section 11.1).
    function _constant() internal returns (bytes32) {
        Build.G memory g = Build.start();
        return keep(g.group(g.two(g.result("Done"))));
    }

    /// `MACHINE.md` section 11.2: the list opens at step 6.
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

    /// `λ{(,): λ{}}`: the argument opens at step 3, and step 4 is Stuck.
    function _natSplit() internal returns (bytes32) {
        Build.G memory g = Build.start();
        uint256 e = g.efq();
        return keep(g.group(g.prj(e)));
    }

    function test_run_is_refused_before_seal() public {
        bytes32 key = _constant();
        ev.begin(1, key, 0, runLabels());
        vm.expectRevert(abi.encodeWithSelector(IFormEvaluator.NotSealed.selector, uint256(1)));
        ev.run(1, 10);
    }

    function test_run_is_refused_for_a_run_not_begun() public {
        vm.expectRevert(abi.encodeWithSelector(IFormEvaluator.NotBegun.selector, uint256(9)));
        ev.run(9, 10);
    }

    function test_another_caller_cannot_move_a_run() public {
        uint256 id = newRun(_constant(), 0);
        vm.expectRevert(abi.encodeWithSelector(IFormEvaluator.NotBegun.selector, id));
        vm.prank(OTHER);
        ev.run(id, 10);
        eq(ev.stateOf(address(this), id).steps, 0, "no step");
    }

    function test_zero_steps_does_nothing() public {
        uint256 id = newRun(_constant(), 0);
        (IFormEvaluator.RunStatus s, bytes32 r, uint256 done) = ev.run(id, 0);
        eq(uint256(s), RUNNING, "Running");
        eq(r, 0, "no result");
        eq(done, 0, "no step");
        eq(ev.stateOf(address(this), id).steps, 0, "no step kept");
    }

    /// A call does exactly the smaller of its limit and the steps left, and
    /// a finished run does no step.
    function test_run_in_parts() public {
        uint256 id = newRun(_constant(), 0);
        (IFormEvaluator.RunStatus s, bytes32 r, uint256 done) = ev.run(id, 5);
        eq(uint256(s), RUNNING, "Running after 5 steps");
        eq(done, 5, "5 steps");
        eq(ev.stateOf(address(this), id).steps, 5, "5 steps kept");
        (s, r, done) = ev.run(id, 100);
        eq(uint256(s), VALUE, "Value");
        eq(r, keccak256("Done"), "result");
        eq(done, 8, "the 8 steps left");
        (s, r, done) = ev.run(id, 100);
        eq(uint256(s), VALUE, "still Value");
        eq(r, keccak256("Done"), "the same result");
        eq(done, 0, "no step after the end");
        IFormEvaluator.RunState memory st = ev.stateOf(address(this), id);
        eq(uint256(st.status), VALUE, "status kept");
        eq(st.steps, 13, "13 steps in all");
        eq(st.result, keccak256("Done"), "result kept");
    }

    /// A run that is still Running after a call gives the result 0, in the
    /// answer of `run` and in `stateOf`, though its mode holds a value or an
    /// environment (here, after step 5, the walk's environment).
    function test_a_running_run_has_no_result() public {
        uint256 id = newRun(_constant(), 0);
        for (uint256 k = 1; k <= 12; k++) {
            (IFormEvaluator.RunStatus s, bytes32 r, uint256 done) = ev.run(id, 1);
            eq(done, 1, "one step");
            eq(uint256(s), RUNNING, "Running");
            eq(r, 0, "no result while Running");
            eq(ev.stateOf(address(this), id).result, 0, "no result kept while Running");
        }
    }

    function test_a_stuck_run() public {
        uint256 id = newRun(_natSplit(), 4);
        (IFormEvaluator.RunStatus s, bytes32 r, uint256 done) = ev.run(id, 100);
        eq(uint256(s), STUCK, "Stuck");
        eq(r, 0, "no result");
        eq(done, 4, "4 steps");
        IFormEvaluator.RunState memory st = ev.stateOf(address(this), id);
        eq(uint256(st.status), STUCK, "status kept");
        eq(st.result, 0, "no result kept");
    }

    /// A part source that reverts makes `run` revert, and the run stays as
    /// it was before the call.
    function test_a_failed_part_source_reverts_the_call() public {
        partCount = 1;
        uint256 id = newRun(_listMatch(), 0);
        ev.run(id, 5);
        partMode = REVERT;
        vm.expectRevert(abi.encodeWithSignature("Error(string)", "no part"));
        ev.run(id, 1);
        eq(ev.stateOf(address(this), id).steps, 5, "the run as before");
        partMode = ANSWER;
        (IFormEvaluator.RunStatus s,, uint256 done) = ev.run(id, 100);
        eq(uint256(s), STUCK, "the run goes on");
        eq(done, 4, "steps 6 to 9");
    }

    /// An answer of fewer than three words makes `run` revert.
    function test_a_short_part_answer_reverts_the_call() public {
        partCount = 1;
        uint256 id = newRun(_listMatch(), 0);
        ev.run(id, 5);
        partMode = SHORT;
        vm.expectRevert(bytes(""));
        ev.run(id, 1);
        eq(ev.stateOf(address(this), id).steps, 5, "the run as before");
    }

    function test_evaluate_refuses_a_key_the_store_does_not_hold() public {
        bytes32 key = keccak256("not stored");
        vm.expectRevert(abi.encodeWithSelector(IFormEvaluator.UnknownKey.selector, key));
        ev.evaluate(key, 0, runLabels(), parts());
    }

    /// Two calls of `evaluate` in one transaction: the second gives what it
    /// gives alone, after a first call that left frames, nodes and a deeper
    /// stack in transient storage. The test turns forge's `isolate` off and
    /// checks that its calls share one transaction.
    /// forge-config: default.isolate = false
    function test_two_evaluate_calls_in_one_transaction() public {
        check(callsShareATransaction(), "the calls of this test share one transaction");
        bytes32 constantKey = _constant();
        bytes32 listKey = _listMatch();
        partCount = 2;
        (uint256 s, bytes32 r, uint256 n) = preview(listKey, 3);
        eq(s, STUCK, "first call");
        eq(n, 9, "first call steps");
        (s, r, n) = preview(constantKey, 0);
        eq(s, VALUE, "second call");
        eq(r, keccak256("Done"), "second call result");
        eq(n, 13, "second call steps");
        partCount = 0;
        (s, r, n) = preview(listKey, 3);
        eq(s, VALUE, "third call");
        eq(r, keccak256("Empty"), "third call result");
        eq(n, 15, "third call steps");
    }

    /// `evaluate` changes no view: a run kept in storage reads the same
    /// before and after it.
    function test_evaluate_keeps_nothing() public {
        bytes32 key = _constant();
        uint256 id = newRun(key, 0);
        ev.run(id, 4);
        uint256 base = Slots.runBase(address(this), id);
        bytes32 head = vm.load(address(ev), bytes32(base + Runs.HEAD));
        bytes32 ref = vm.load(address(ev), bytes32(base + Runs.REF));
        (uint256 s,, uint256 n) = preview(key, 0);
        eq(s, VALUE, "the preview ends");
        eq(n, 13, "13 steps");
        eq(vm.load(address(ev), bytes32(base + Runs.HEAD)), head, "the run's head");
        eq(vm.load(address(ev), bytes32(base + Runs.REF)), ref, "the run's reference");
        IFormEvaluator.RunState memory st = ev.stateOf(address(this), id);
        eq(uint256(st.status), RUNNING, "the run is still Running");
        eq(st.steps, 4, "its steps");
    }

    /// The gas of one `run` call that does one step, counted in the frame of
    /// the evaluator. The evaluator's storage is first made cold, so that two
    /// measured steps read and write their slots in the same state whatever
    /// an earlier call of the test read. The gas is counted in the
    /// evaluator's frame, so it leaves out what the test's own frame spends
    /// on the call: the access to the evaluator's account (after `cool`, the
    /// first call found the account warm and the next one cold), and the
    /// growth of the test's memory, which is larger at each later call.
    function _stepGas(uint256 id) internal returns (uint256 used) {
        vm.cool(address(ev));
        (,, uint256 done) = ev.run(id, 1);
        used = vm.lastCallGas().gasTotalUsed;
        eq(done, 1, "one step");
        check(used != 0, "the gas of the step");
    }

    /// Runs the run `id` to its end, one step a call. Each call writes to
    /// storage the nodes that the state after its step reaches, so the run
    /// leaves in storage every node that the state after any of its steps
    /// reaches. A short run to its end in one call writes none of them: the
    /// state of a finished run reaches no node, and only a call whose memory
    /// reaches `Arena.LIMIT` flushes in its middle.
    function _stepwise(uint256 id) internal {
        IFormEvaluator.RunStatus s = IFormEvaluator.RunStatus.Running;
        while (s == IFormEvaluator.RunStatus.Running) {
            (s,,) = ev.run(id, 1);
        }
    }

    /// The step that opens the list at index 0 (step 6 of `_listMatch`)
    /// costs the same with 100 parts as with 10,000. A first run makes the
    /// nodes that every opening shares (the labels and the rest of the list),
    /// and each measured run has part labels of its own, so both measured
    /// steps make the same number of new nodes, with the run's own slots
    /// already written.
    function test_one_step_gas_does_not_depend_on_the_number_of_parts() public {
        bytes32 key = _listMatch();
        partCount = 1;
        partSalt = "first";
        uint256 first = newRun(key, 0);
        ev.run(first, 6);
        partCount = 100;
        uint256 small = newRun(key, 0);
        ev.run(small, 5);
        partCount = 10000;
        uint256 large = newRun(key, 0);
        ev.run(large, 5);
        partSalt = "small";
        uint256 gasSmall = _stepGas(small);
        partSalt = "large";
        uint256 gasLarge = _stepGas(large);
        eq(gasSmall, gasLarge, "one step, 100 or 10,000 parts");
    }

    /// The step that opens the lazy number (step 3 of `_natSplit`) costs the
    /// same for the argument 2 as for 2^256 - 1. A first run makes the
    /// labels that every opening shares.
    function test_one_step_gas_does_not_depend_on_the_argument() public {
        bytes32 key = _natSplit();
        uint256 first = newRun(key, 5);
        ev.run(first, 3);
        uint256 small = newRun(key, 2);
        ev.run(small, 2);
        uint256 large = newRun(key, type(uint256).max);
        ev.run(large, 2);
        uint256 gasSmall = _stepGas(small);
        uint256 gasLarge = _stepGas(large);
        eq(gasSmall, gasLarge, "one step, a small or a large argument");
    }

    /// Every step of a run costs the same with 100 parts as with 10,000: the
    /// 21 steps of `firstPartWalk`, which open the list, the cell and the
    /// record of part 0. A first run, one step a call to its end
    /// (`_stepwise`), writes every node that the state after each of its
    /// steps reaches and that does not depend on the part labels; the two
    /// measured runs, also one step a call, have part labels of their own,
    /// so each of their steps writes the same number of new nodes and reads
    /// its own slots in the same state.
    function test_every_step_gas_does_not_depend_on_the_number_of_parts() public {
        bytes32 key = firstPartWalk();
        partCount = 100;
        partSalt = "first";
        uint256 first = newRun(key, 0);
        _stepwise(first);
        uint256 small = newRun(key, 0);
        partCount = 10000;
        uint256 large = newRun(key, 0);
        for (uint256 k = 1; k <= 21; k++) {
            partSalt = "small";
            uint256 gasSmall = _stepGas(small);
            partSalt = "large";
            uint256 gasLarge = _stepGas(large);
            eq(gasSmall, gasLarge, "a step costs the same with 100 or 10,000 parts");
        }
        partSalt = "small";
        eq(ev.stateOf(address(this), small).result, part(0)[0], "the small run's result");
        partSalt = "large";
        eq(ev.stateOf(address(this), large).result, part(0)[0], "the large run's result");
    }

    /// `λx0 => λx1 => !2 l = L; (.A, ())`, where `L` is a list of `n` pairs
    /// `(1 h, rest)` that ends with `()`. Each head `h` is `.A`, except the
    /// last one when `closureLast`, which is `λx => x`. The list is built in
    /// post-order: the `n` heads, then `()`, then the pairs from the last to
    /// the first.
    ///
    /// Steps: W5, R3, W1, W5, R3, W1, W7, E4 (8 steps); then 4n + 1 steps
    /// make the list (E10, E6 or E5, R4 for each pair, E6 for `()`, R5 for
    /// each pair); then row R6 at step 4n + 10; then E10, E6, R4, E6, R5 and
    /// R0, so a Value at step 4n + 16.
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

    /// The data check of row R6 reads one flag: a list of 200 data pairs is
    /// taken, and a list of 200 pairs whose last head is a lambda is Stuck at
    /// row R6, though the lambda is 200 pairs deep.
    function test_data_check_on_a_long_list() public {
        expect(_letList(200, false), 0, VALUE, keccak256("A"), 4 * 200 + 16);
        expect(_letList(200, true), 0, STUCK, 0, 4 * 200 + 10);
        expect(_letList(1, false), 0, VALUE, keccak256("A"), 4 + 16);
        expect(_letList(1, true), 0, STUCK, 0, 4 + 10);
    }

    /// The step of row R6 costs the same on a list of one pair as on a list
    /// of 200 pairs. Each measured step makes one new environment cell, whose
    /// slot is the run's own list.
    function test_data_check_gas_does_not_depend_on_the_length_of_a_list() public {
        uint256 shortRun = newRun(_letList(1, false), 0);
        uint256 longRun = newRun(_letList(200, false), 0);
        ev.run(shortRun, 4 * 1 + 9);
        ev.run(longRun, 4 * 200 + 9);
        uint256 gasShort = _stepGas(shortRun);
        uint256 gasLong = _stepGas(longRun);
        eq(gasShort, gasLong, "row R6 on 1 or 200 pairs");
        // The measured step was row R6: each run ends at its step 4n + 16.
        ev.run(shortRun, 100);
        ev.run(longRun, 1000);
        IFormEvaluator.RunState memory st = ev.stateOf(address(this), shortRun);
        eq(uint256(st.status), VALUE, "the short run ends with a value");
        eq(st.steps, 4 * 1 + 16, "the short run's steps");
        st = ev.stateOf(address(this), longRun);
        eq(uint256(st.status), VALUE, "the long run ends with a value");
        eq(st.steps, 4 * 200 + 16, "the long run's steps");
    }

    /// `λx0 => λx1 => !2 l = x_i; (.A, ())` for the variable of index `i`:
    /// 0 is the lazy list, 1 the lazy number. Row R6 is step 10, and the run
    /// ends with a Value at step 16.
    function _letVar(uint256 i) internal returns (bytes32) {
        Build.G memory g = Build.start();
        uint256 v = g.var_(i);
        uint256 f = g.result("A");
        return keep(g.group(g.two(g.let_(2, v, f))));
    }

    /// The step of row R6 on a lazy value costs the same whatever the value
    /// stands for: the lazy list with 1 or 10,000 parts, the lazy number 0 or
    /// 2^256 - 1. A first run, one step a call to its end (`_stepwise`),
    /// writes the cell that both list runs make at row R6, since their
    /// environments are equal, so neither measured step is the first to
    /// write it.
    function test_data_check_gas_on_lazy_values() public {
        bytes32 listKey = _letVar(0);
        bytes32 natKey = _letVar(1);
        partMode = REVERT; // the data check never opens the list
        uint256 pre = newRun(listKey, 0);
        _stepwise(pre);
        partCount = 1;
        uint256 a = newRun(listKey, 0);
        partCount = 10000;
        uint256 b = newRun(listKey, 0);
        ev.run(a, 9);
        ev.run(b, 9);
        uint256 gasA = _stepGas(a);
        uint256 gasB = _stepGas(b);
        eq(gasA, gasB, "row R6 on the lazy list, 1 or 10,000 parts");
        partCount = 0;
        uint256 c = newRun(natKey, 0);
        uint256 d = newRun(natKey, type(uint256).max);
        ev.run(c, 9);
        ev.run(d, 9);
        uint256 gasC = _stepGas(c);
        uint256 gasD = _stepGas(d);
        eq(gasC, gasD, "row R6 on the lazy number, 0 or 2^256 - 1");
        ev.run(b, 100);
        ev.run(d, 100);
        eq(ev.stateOf(address(this), b).steps, 16, "the list run ends at step 16");
        eq(ev.stateOf(address(this), d).steps, 16, "the number run ends at step 16");
        eq(ev.stateOf(address(this), d).result, keccak256("A"), "the number run's result");
    }

    /// The group of `Nat.double` (`FORMAT.md` section 14) and an entry that
    /// calls it on the argument: `λx0 => λx1 => Nat.double x0`.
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

    /// The run of `key` on `arg` with `run` calls of 1, 2, 3 and more steps,
    /// one more each call, to its end.
    function _inChunks(bytes32 key, uint256 arg) internal returns (uint256 status, bytes32 result, uint256 steps) {
        uint256 id = newRun(key, arg);
        IFormEvaluator.RunStatus s = IFormEvaluator.RunStatus.Running;
        uint256 chunk = 1;
        while (s == IFormEvaluator.RunStatus.Running) {
            uint256 done;
            (s, result, done) = ev.run(id, chunk);
            if (s == IFormEvaluator.RunStatus.Running) {
                eq(done, chunk, "a call that does not end the run does all its steps");
            } else {
                check(done >= 1 && done <= chunk, "the last call does the steps left");
            }
            steps += done;
            chunk += 1;
        }
        status = uint256(s);
        IFormEvaluator.RunState memory st = ev.stateOf(address(this), id);
        eq(uint256(st.status), status, "the run's status");
        eq(st.steps, steps, "the run's steps");
        eq(st.result, result, "the run's result");
    }

    /// `evaluate` gives what `begin`, `seal` and `run` give, whatever the
    /// number of steps of each `run` call: recursive calls of `Nat.double`
    /// on the numbers 0 to 3, and the walk to the first part.
    function test_evaluate_equals_runs_in_any_chunks() public {
        bytes32 dbl = _double();
        for (uint256 a = 0; a < 4; a++) {
            (uint256 s1, bytes32 r1, uint256 n1) = preview(dbl, a);
            (uint256 s2, bytes32 r2, uint256 n2) = _inChunks(dbl, a);
            eq(s1, s2, "one status");
            eq(r1, r2, "one result");
            eq(n1, n2, "one step count");
        }
        bytes32 walk = firstPartWalk();
        partCount = 3;
        partSalt = "chunks";
        (uint256 s3, bytes32 r3, uint256 n3) = preview(walk, 0);
        (uint256 s4, bytes32 r4, uint256 n4) = _inChunks(walk, 0);
        eq(s3, VALUE, "the walk gives a value");
        eq(r3, part(0)[0], "the first label of part 0");
        eq(s3, s4, "one status for the walk");
        eq(r3, r4, "one result for the walk");
        eq(n3, n4, "one step count for the walk");
        eq(n3, 21, "21 steps");
    }

    /// `evaluate` sets no limit on the steps (`MACHINE.md` section 10): a
    /// run of `Nat.double` that takes more than 100,000 steps ends in one
    /// call, with the step count that the steps of smaller numbers give.
    /// The steps of `Nat.double` on `a` grow by the same amount for each
    /// successor.
    function test_evaluate_sets_no_step_limit() public {
        bytes32 dbl = _double();
        uint256 s1 = _stepsOf(dbl, 1);
        uint256 d = _stepsOf(dbl, 2) - s1;
        eq(_stepsOf(dbl, 3) - s1, 2 * d, "the same steps for each successor");
        uint256 a = 100_000 / d + 2;
        (uint256 s, bytes32 r, uint256 n) = preview(dbl, a);
        eq(s, STUCK, "the double of a successor is not of the result's shape");
        eq(r, 0, "no result");
        eq(n, s1 + (a - 1) * d, "every step is done");
        check(n > 100_000, "more than 100,000 steps");
    }

    function _stepsOf(bytes32 key, uint256 a) internal returns (uint256 n) {
        (,, n) = preview(key, a);
    }

    /// The fields of a record from field `k`: `λ{(,): λf => λrest => f}` for
    /// `k` 0, and `λ{(,): λ_ => fields(k - 1)}` otherwise.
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

    /// `fsel = λ{(,): λ{.Rec: fields(k); λ{}}}`: label `k` (0, 1 or 2) of a
    /// part's record, as the result `(.label, ())`.
    function _fieldSel(Build.G memory g, uint256 k) internal pure returns (uint256) {
        uint256 p3 = _fields(g, k);
        uint256 e3 = g.efq();
        uint256 recArm = g.mat("Rec", p3, e3);
        return g.prj(recArm);
    }

    /// A case tree on a list that gives label `k` of the list's part `d`:
    /// `λ{(,): λ{.Con: λ{(,): λp => λ{(,): λrest => λ{(): leaf; λ{}}}};
    /// λ{}}}`, where `leaf` is `fsel p` for `d` 0, and the case tree of
    /// `d - 1` applied to `rest` otherwise.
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

    /// `evaluate` reads part `i` from its own place in the call's data, and
    /// `run` from `partLabels(i)`, and the record of a part holds its three
    /// labels in their order (`MACHINE.md` section 7): walks to each label
    /// of each of the parts 0 to 3 of a list of 4 parts.
    function test_each_part_is_read_at_its_index() public {
        partCount = 4;
        partSalt = "each part";
        for (uint256 d = 0; d < 4; d++) {
            for (uint256 k = 0; k < 3; k++) {
                Build.G memory g = Build.start();
                bytes32 key = keep(g.group(g.lam(1, _partSel(g, d, k))));
                (uint256 s, bytes32 r,) = both(key, 0);
                eq(s, VALUE, "Value");
                eq(r, part(d)[k], "label k of part d");
            }
        }
    }

    /// The gas of a step does not depend on the number of steps done before
    /// it in the same call (`MACHINE.md` section 9): for `Nat.double`, each
    /// successor adds the same steps, so each block of 50 successors adds
    /// the same gas to an `evaluate` call, within 1%.
    function test_evaluate_gas_grows_linearly_with_the_steps() public {
        bytes32 dbl = _double();
        uint256[4] memory used;
        for (uint256 i = 0; i < 4; i++) {
            preview(dbl, 50 * i);
            used[i] = vm.lastCallGas().gasTotalUsed;
        }
        uint256 d1 = used[2] - used[1];
        uint256 d2 = used[3] - used[2];
        uint256 diff = d2 > d1 ? d2 - d1 : d1 - d2;
        check(diff * 100 <= d1, "each block of steps costs the same gas");
    }

    /// Two `evaluate` calls in one transaction with other part labels at
    /// the same index: each call reads its own parts, though the first call
    /// left the nodes of its parts in transient storage. The test turns
    /// forge's `isolate` off and checks that its calls share one transaction.
    /// forge-config: default.isolate = false
    function test_evaluate_reads_the_parts_of_each_call() public {
        check(callsShareATransaction(), "the calls of this test share one transaction");
        bytes32 walk = firstPartWalk();
        partCount = 2;
        partSalt = "a";
        bytes32 wantA = part(0)[0];
        (uint256 s, bytes32 r, uint256 n) = preview(walk, 0);
        eq(s, VALUE, "first call");
        eq(r, wantA, "first call result");
        eq(n, 21, "first call steps");
        partSalt = "b";
        bytes32 wantB = part(0)[0];
        check(wantA != wantB, "the two calls have other labels");
        (s, r, n) = preview(walk, 0);
        eq(s, VALUE, "second call");
        eq(r, wantB, "the second call reads its own parts");
        eq(n, 21, "second call steps");
    }
}

/// The worked examples of `MACHINE.md` section 11, step by step. After each
/// step the test reads the run from the evaluator's storage, at the slots of
/// the layout (`Slots`, `Runs`, `Frames`), and checks the mode, the depth of
/// the stack, the length of the spine, the stored node of the mode and its
/// reference: each value, environment and frame as the node graph keeps it.
contract FormEvaluatorTraceTest is MachineBase {
    using Build for Build.G;

    uint256 private constant PTR_BITS = (1 << 192) - 1;

    /// The words of a run, as `Runs.open` reads them.
    struct S {
        uint8 status;
        uint8 mode;
        uint256 t;
        bytes32 r;
        uint256 j;
        uint256 depth;
        uint256 steps;
    }

    function _load(uint256 slot) internal view returns (bytes32) {
        return vm.load(address(ev), bytes32(slot));
    }

    function _state(uint256 id) internal view returns (S memory s) {
        uint256 base = Slots.runBase(address(this), id);
        uint256 h = uint256(_load(base + Runs.HEAD));
        s.status = uint8(h);
        s.mode = uint8(h >> 8);
        s.t = (h >> 16) & PTR_BITS;
        s.r = _load(base + Runs.REF);
        s.j = uint256(_load(base + Runs.SPINE));
        s.depth = uint256(_load(base + Runs.DEPTH));
        s.steps = uint256(_load(base + Runs.STEPS));
    }

    /// The two words of frame `i` (0 is the bottom frame).
    function _frame(uint256 id, uint256 i) internal view returns (bytes32 w0, bytes32 w1) {
        uint256 f = Slots.frameBase(Slots.runBase(address(this), id)) + 2 * i;
        w0 = _load(f);
        w1 = _load(f + 1);
    }

    /// Does one step, and checks the mode, the depth and the spine after it.
    function _step(uint256 id, uint8 mode, uint256 depth, uint256 j, string memory what) internal returns (S memory s) {
        (,, uint256 done) = ev.run(id, 1);
        eq(done, 1, what);
        s = _state(id);
        eq(s.mode, mode, what);
        eq(s.depth, depth, what);
        eq(s.j, j, what);
    }

    /// The pointer of the node at offset `off` of the node area of the group
    /// of `key`.
    function _ptr(bytes32 key, uint256 off) internal view returns (uint256) {
        (address code,) = store.codeOf(key);
        return Group.ptr(code, Build.N0 + off);
    }

    function _label(bytes32 h) internal pure returns (bytes32) {
        return Values.make(Values.meta(Values.LABEL, 1, 0), h, 0, 0);
    }

    function _pair(uint8 q, bytes32 a, bytes32 b) internal pure returns (bytes32) {
        uint256 flags = uint256(q) << 1;
        if (Values.isData(b) && (q == 0 || Values.isData(a))) flags |= 1;
        return Values.make(Values.meta(Values.PAIR, flags, 0), a, b, 0);
    }

    function _waiting(uint256 t, bytes32 e) internal pure returns (bytes32) {
        return Values.make(Values.meta(Values.WAITING, 0, 0), bytes32(t), e, 0);
    }

    function _nat(uint256 m) internal pure returns (bytes32) {
        return Values.make(Values.meta(Values.LAZY_NAT, 1, 0), bytes32(m), 0, 0);
    }

    function _list(uint256 i) internal pure returns (bytes32) {
        return Values.make(Values.meta(Values.LAZY_LIST, 1, 0), bytes32(i), 0, 0);
    }

    /// The environment cell of length `len` with `slot` at the front and
    /// `next` after it, whose jump is `next` (word 2 is 0). Both cells of the
    /// examples are such cells: the jump of the first cell is the empty
    /// environment, which is its next; the second cell's jump is the first
    /// cell, since the first cell's jump is empty (`MACHINE.md` section 4.4).
    function _cell(uint256 len, bytes32 slot, bytes32 next) internal pure returns (bytes32) {
        return Values.make(Values.meta(Values.CELL, 0, len), slot, next, 0);
    }

    /// The environments of the examples: `[lazy number(a)]` and
    /// `[lazy list(0), lazy number(a)]`.
    function _envs(uint256 a) internal pure returns (bytes32 e1, bytes32 e2) {
        e1 = _cell(1, _nat(a), Env.EMPTY);
        e2 = _cell(2, _list(0), e1);
    }

    /// Steps 1 to 5 of every entry `λx0 => λx1 => t` (`MACHINE.md` section
    /// 11.1), from the start of section 5.4.
    function _firstFive(uint256 id, uint256 a, uint256 outer, uint256 inner) internal {
        (bytes32 e1,) = _envs(a);
        S memory s = _step(id, Runs.RETURN, 2, 0, "step 1, row W5");
        eq(s.r, _waiting(outer, Env.EMPTY), "step 1: the waiting call of the root");
        s = _step(id, Runs.WALK, 2, 1, "step 2, row R3 with case A4");
        eq(s.t, outer, "step 2: the root");
        eq(s.r, Env.EMPTY, "step 2: the empty environment");
        (bytes32 w0, bytes32 w1) = _frame(id, 1);
        eq(w0, Frames.head(Frames.GIVE, 1, 0), "step 2: the spine is a Give frame at Q1");
        eq(w1, _nat(a), "step 2: the spine holds the lazy number");
        s = _step(id, Runs.WALK, 1, 0, "step 3, row W1");
        eq(s.t, inner, "step 3: the inner lambda");
        eq(s.r, e1, "step 3: [lazy number(a)]");
        s = _step(id, Runs.RETURN, 1, 0, "step 4, row W5");
        eq(s.r, _waiting(inner, e1), "step 4: the waiting call of the inner lambda");
        s = _step(id, Runs.WALK, 1, 1, "step 5, row R3 with case A4");
        eq(s.t, inner, "step 5: the inner lambda");
        eq(s.r, e1, "step 5: [lazy number(a)]");
        (w0, w1) = _frame(id, 0);
        eq(w0, Frames.head(Frames.GIVE, 1, 0), "step 5: the spine is a Give frame at Q1");
        eq(w1, _list(0), "step 5: the spine holds the lazy list");
    }

    /// Section 11.1: `λx0 => λx1 => (.Done, ())`, 13 steps.
    /// The run of section 11.1 and the node pointers its steps name.
    struct Ex111 {
        uint256 id;
        uint256 tup;
        uint256 aDone;
        uint256 aUnit;
        bytes32 e2;
        bytes32 done;
        bytes32 unit;
    }

    /// Builds `λx0 => λx1 => (.Done, ())`, begins and seals its run on 7 and
    /// runs steps 1 to 5.
    function _example111() internal returns (Ex111 memory x) {
        Build.G memory g = Build.start();
        uint256 aDone = g.lab("Done");
        uint256 aUnit = g.lab("()");
        uint256 tup = g.tup(1, aDone, aUnit);
        uint256 inner = g.lam(1, tup);
        uint256 outer = g.lam(1, inner);
        bytes32 key = keep(g.group(outer));
        x.id = newRun(key, 7);
        (, x.e2) = _envs(7);
        x.done = _label(keccak256("Done"));
        x.unit = _label(Step.U);
        x.tup = _ptr(key, tup);
        x.aDone = _ptr(key, aDone);
        x.aUnit = _ptr(key, aUnit);
        _firstFive(x.id, 7, _ptr(key, outer), _ptr(key, inner));
    }

    function test_example_11_1_step_by_step() public {
        Ex111 memory x = _example111();
        uint256 id = x.id;
        S memory s = _step(id, Runs.WALK, 0, 0, "step 6, row W1");
        eq(s.t, x.tup, "step 6: the pair");
        eq(s.r, x.e2, "step 6: [lazy list(0), lazy number(a)]");
        s = _step(id, Runs.EVAL, 0, 0, "step 7, row W7");
        eq(s.t, x.tup, "step 7: the pair");
        eq(s.r, x.e2, "step 7: the same environment");
        s = _step(id, Runs.EVAL, 1, 0, "step 8, row E10");
        eq(s.t, x.aDone, "step 8: the first field");
        (bytes32 w0, bytes32 w1) = _frame(id, 0);
        eq(w0, Frames.head(Frames.TUPA, 1, x.aUnit), "step 8: TupA(Q1, b)");
        eq(w1, x.e2, "step 8: TupA holds the environment");
        s = _step(id, Runs.RETURN, 1, 0, "step 9, row E6");
        eq(s.r, x.done, "step 9: label(Done)");
        s = _step(id, Runs.EVAL, 1, 0, "step 10, row R4");
        eq(s.t, x.aUnit, "step 10: the second field");
        (w0, w1) = _frame(id, 0);
        eq(w0, Frames.head(Frames.TUPB, 1, 0), "step 10: TupB at Q1");
        eq(w1, x.done, "step 10: TupB holds label(Done)");
        s = _step(id, Runs.RETURN, 1, 0, "step 11, row E6");
        eq(s.r, x.unit, "step 11: label(U)");
        s = _step(id, Runs.RETURN, 0, 0, "step 12, row R5");
        eq(s.r, _pair(1, x.done, x.unit), "step 12: pair(Q1, label(Done), label(U), true)");
        s = _step(id, Runs.DONE, 0, 0, "step 13, row R0");
        eq(s.status, VALUE, "step 13: Value");
        eq(s.r, keccak256("Done"), "step 13: the result");
        eq(s.steps, 13, "13 steps");
        (, bytes32 r, uint256 n) = ev.run(id, 1);
        eq(n, 0, "no step after Done");
        eq(r, keccak256("Done"), "the result after Done");
    }

    /// Section 11.2 with no part: the list opens at step 6, 15 steps.
    /// The run of section 11.2 and the node pointers its steps name.
    struct Ex112 {
        uint256 id;
        uint256 aEmpty;
        uint256 aUnit;
        uint256 leaf;
        uint256 unitArm;
        uint256 nilArm;
        bytes32 env1;
        bytes32 unit;
        bytes32 empty;
    }

    /// Builds the entry of section 11.2, begins and seals its run on 5 with
    /// no part, and runs steps 1 to 5.
    function _example112() internal returns (Ex112 memory x) {
        Build.G memory g = Build.start();
        uint256 aEmpty = g.lab("Empty");
        uint256 aUnit = g.lab("()");
        uint256 leaf = g.tup(1, aEmpty, aUnit);
        uint256 e1 = g.efq();
        uint256 unitArm = g.mat("()", leaf, e1);
        uint256 conArm = _efqArm(g, "Con");
        uint256 nilArm = g.mat("Nil", unitArm, conArm);
        uint256 prj = g.prj(nilArm);
        uint256 outer = g.lam(1, prj);
        bytes32 key = keep(g.group(outer));
        x.id = newRun(key, 5);
        (x.env1,) = _envs(5);
        x.unit = _label(Step.U);
        x.empty = _label(keccak256("Empty"));
        x.aEmpty = _ptr(key, aEmpty);
        x.aUnit = _ptr(key, aUnit);
        x.leaf = _ptr(key, leaf);
        x.unitArm = _ptr(key, unitArm);
        x.nilArm = _ptr(key, nilArm);
        _firstFive(x.id, 5, _ptr(key, outer), _ptr(key, prj));
    }

    /// `Mat k λ{} λ{}`: two `Efq` nodes, then the match node.
    function _efqArm(Build.G memory g, string memory k) internal pure returns (uint256) {
        uint256 b = g.efq();
        uint256 e = g.efq();
        return g.mat(k, b, e);
    }

    function test_example_11_2_step_by_step() public {
        Ex112 memory x = _example112();
        uint256 id = x.id;
        S memory s = _step(id, Runs.WALK, 2, 2, "step 6, row W2");
        eq(s.t, x.nilArm, "step 6: Mat Nil");
        eq(s.r, x.env1, "step 6: [lazy number(a)]");
        (bytes32 w0, bytes32 w1) = _frame(id, 1);
        eq(w0, Frames.head(Frames.GIVE, 1, 0), "step 6: the first field at fld(Q1, Q1)");
        eq(w1, _label(keccak256("Nil")), "step 6: the first field is label(end)");
        (w0, w1) = _frame(id, 0);
        eq(w0, Frames.head(Frames.GIVE, 1, 0), "step 6: the second field at Q1");
        eq(w1, x.unit, "step 6: the second field is label(U)");
        s = _step(id, Runs.WALK, 1, 1, "step 7, row W3");
        eq(s.t, x.unitArm, "step 7: Mat ()");
        s = _step(id, Runs.WALK, 0, 0, "step 8, row W3");
        eq(s.t, x.leaf, "step 8: the leaf");
        s = _step(id, Runs.EVAL, 0, 0, "step 9, row W7");
        eq(s.t, x.leaf, "step 9: the leaf");
        eq(s.r, x.env1, "step 9: [lazy number(a)]");
        s = _step(id, Runs.EVAL, 1, 0, "step 10, row E10");
        eq(s.t, x.aEmpty, "step 10: Lab Empty");
        s = _step(id, Runs.RETURN, 1, 0, "step 11, row E6");
        eq(s.r, x.empty, "step 11: label(Empty)");
        s = _step(id, Runs.EVAL, 1, 0, "step 12, row R4");
        eq(s.t, x.aUnit, "step 12: Lab ()");
        s = _step(id, Runs.RETURN, 1, 0, "step 13, row E6");
        eq(s.r, x.unit, "step 13: label(U)");
        s = _step(id, Runs.RETURN, 0, 0, "step 14, row R5");
        eq(s.r, _pair(1, x.empty, x.unit), "step 14: pair(Q1, label(Empty), label(U), true)");
        s = _step(id, Runs.DONE, 0, 0, "step 15, row R0");
        eq(s.status, VALUE, "step 15: Value");
        eq(s.r, keccak256("Empty"), "step 15: the result");
        eq(s.steps, 15, "15 steps");
    }

    /// Section 11.3: `λx0 => λx1 => x0`, 9 steps; the final lazy number is
    /// expanded at step 9.
    function _example113(uint256 a) internal returns (S memory s) {
        Build.G memory g = Build.start();
        uint256 v = g.var_(1);
        uint256 inner = g.lam(1, v);
        uint256 outer = g.lam(1, inner);
        bytes32 key = keep(g.group(outer));
        uint256 id = newRun(key, a);
        (, bytes32 e2) = _envs(a);
        _firstFive(id, a, _ptr(key, outer), _ptr(key, inner));
        s = _step(id, Runs.WALK, 0, 0, "step 6, row W1");
        eq(s.t, _ptr(key, v), "step 6: Var 1");
        eq(s.r, e2, "step 6: [lazy list(0), lazy number(a)]");
        s = _step(id, Runs.EVAL, 0, 0, "step 7, row W7");
        eq(s.t, _ptr(key, v), "step 7: Var 1");
        s = _step(id, Runs.RETURN, 0, 0, "step 8, row E1");
        eq(s.r, _nat(a), "step 8: the lazy number");
        s = _step(id, Runs.DONE, 0, 0, "step 9, row R0");
        eq(s.steps, 9, "9 steps");
    }

    function test_example_11_3_step_by_step() public {
        S memory s = _example113(0);
        eq(s.status, VALUE, "a = 0: Value");
        eq(s.r, keccak256("Zero"), "a = 0: the zero label");
        s = _example113(1);
        eq(s.status, STUCK, "a = 1: Stuck");
        eq(s.r, 0, "a = 1: no result");
        s = _example113(type(uint256).max);
        eq(s.status, STUCK, "a = 2^256 - 1: Stuck");
    }
}
