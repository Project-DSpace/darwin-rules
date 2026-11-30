// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.38;

import {TestBase} from "../utils/TestBase.sol";
import {Build} from "../utils/Build.sol";
import {FixedStore} from "../utils/Groups.sol";
import {IFormEvaluator} from "../../src/IFormEvaluator.sol";
import {FormEvaluator} from "../../src/FormEvaluator.sol";
import {Arena} from "../../src/eval/Arena.sol";
import {MeteredEvaluator, RunOwner, GroupWriter} from "./GasMeter.sol";

/// More cheat codes of forge.
interface VmGas {
    function pauseGasMetering() external;
    function resumeGasMetering() external;
    function toString(uint256 value) external pure returns (string memory);
}

/// The gas of `run` calls, and the most gas that one call can use.
///
/// The tests pin the gas of: a call of no step; a call of one step, with its
/// flush, measured cold; the largest steps of `MACHINE.md` section 9 with an
/// empty arena and with the arena at its cap; the flush in the middle of a
/// call at the cap, with the most that the state can reach that these tests
/// build (a deep stack, and a long environment); and the flush at the end of
/// a call of one step on a deep stack. A pinned figure changes when the
/// evaluator's code, the compiler or its settings change; it is then
/// measured again, and the bound below is checked again.
///
/// The work of one step (`MACHINE.md` section 9) and its gas. In a `run`
/// call, a step's gas is the gas of its work plus the price of the memory
/// it uses, and that price grows with what the earlier steps of the call
/// left in the arena, up to the cap: a step starts with less than
/// `Arena.LIMIT` bytes in the arena. Of the three cases that section 9
/// names, the longest chain of `App` nodes (row W6, 8,934 applications in a
/// group of 98,300 bytes) is the largest: 1,688,286 gas with an empty arena
/// and 1,694,389 with the arena at its cap (measured). The longest label
/// (row E6) copies the label to memory, so it gains the most from the cap:
/// 62,060 gas with an empty arena and 263,926 at the cap (measured). So one
/// step of a run whose groups have at most 98,303 bytes uses at most
/// `LARGEST_STEP` = 1,694,389 gas in a `run` call, memory included.
///
/// The bound that a sender can rely on. One call of `run` that does `n`
/// steps (`n` of 1 or more) uses at most
///
///     G(n) = NO_STEP + SAVE + n * LARGEST_STEP
///            + the sum over the call's flushes of
///              (FLUSH + WORD * w + NODE * N + FRAME * R)
///
/// gas, counted as the run's owner sees the call (`RunOwner.measure`), where
///
/// - `NO_STEP` = 16,381: a call that does no step (measured);
/// - `SAVE` = 93,400: the most that `Runs.save` can use, four of its five
///   slots written from zero (22,100 each) and the head changed (5,000)
///   (derived from the chain's prices; measured here from 9,798 to 43,998);
/// - `LARGEST_STEP` = 1,694,389 (measured, above);
/// - for each flush, `N` is the number of nodes it writes, `R` the number of
///   frames it writes, and `w` the number of words it writes: the non-zero
///   words of those nodes and both words of those frames, less the words
///   that their slots hold already. `WORD` = 22,100 is the price of the
///   first read and the first write of a slot (2,100 and 20,000), the most
///   that a flush pays for a word. `FLUSH` = 500 and `FRAME` = 500 are the
///   flush's own work for itself and for each frame, measured and rounded
///   up. `NODE` = 2,800 is its own work for each node: 2,402, derived from
///   the flush of 4,096 nodes measured at the cap
///   (`test_mid_call_flush_of_an_environment`), plus the most memory that a
///   node can add to the walk, 3 words of its stack at the highest price
///   that a word of a call's memory can have, `3 + 2 * 28,833 / 512` = 115.6
///   gas, so 347 gas, rounded up. (The memory of a call is at most
///   `1.75 * (LIMIT + RESERVE) + 160` bytes above the arena's header,
///   `Arena`, plus what is below the arena, less than 1,000 bytes by an
///   estimate from the `Machine` and `Ctx` of the call: 28,833 words.)
///
/// `N`, `R` and `w` come from the saved state. The flush at the end of the
/// call writes the nodes that the new saved state reaches and that the call
/// made after its last flush, less those already in storage, and the frames
/// from the lowest depth that the stack had after that flush up to the
/// stack's depth. A flush in the middle of the call does the same at its
/// moment. It follows only a step that leaves `Arena.LIMIT` bytes or more
/// in the arena when the call has steps left; a step adds at most
/// `Arena.RESERVE` = 2,368 bytes, and 222 is the least number of steps
/// whose bytes reach 524,288, so a call has at most `floor((n - 1) / 222)`
/// of them.
///
/// The same bound without the state. A step makes at most 17 nodes and
/// pushes at most 2 frames, a flush writes each node and frame of the arena
/// at most once and then empties the arena, and a node has 3 words. So the
/// flushes of a call write at most `17n` nodes, `2n` frames and `55n` words,
/// and
///
///     G(n) <= 109,781 + 2,958,489 * n + 500 * (1 + floor((n - 1) / 222)).
///
/// A call of at most 10 steps uses at most 29,695,171 gas, less than the
/// 32,000,000 of one transaction, whatever the run's state
/// (`test_the_bound_without_the_state`). A call of more steps can use more
/// than one transaction's gas: the flush in the middle of a call at the cap
/// used 243,384,321 gas on a deep stack (`test_mid_call_flush_of_frames`).
/// An evaluator that wrote each frame when it was pushed would have written
/// the same words over the same steps. A sender sizes a longer call by
/// simulating it, and a call that runs out of gas changes nothing.
///
/// The bound holds under these conditions. (1) Every group that the run
/// reads has at most 98,303 bytes, the largest group whose code fits under
/// the cap on code of `foundry.toml` (`FORMAT.md` section 12.3); section 9
/// bounds a step by the size of the groups it reads. (2) The owner's
/// `partLabels` and the store's `codeOf`, which the steps that open the list
/// and row E2 call, use no more gas than `LARGEST_STEP` less those steps'
/// own gas (the opening of the list used 26,139 gas here, with a part source
/// that hashes its labels and reads no storage). (3) The chain prices
/// operations as the EVM of `foundry.toml` (`cancun`). (4) The figures leave
/// out the 21,000 gas of a transaction, its calldata, the caller's own work
/// and any fee that the chain charges for the transaction's data.
///
/// How the gas is measured. Runs are prepared in `setUp`, with gas metering
/// paused. A measured call is one call of the owner, which measures the
/// evaluator call around that call (`RunOwner.measure`), or a call of
/// `runMetered` (`MeteredEvaluator`), which measures the parts of the call.
/// Each test contract below sets forge's `isolate` setting, so that each
/// call that a test makes is a transaction of its own: a measured call
/// starts with the evaluator's account, the group's code and every slot
/// cold, and with the writes of earlier calls committed, as on a chain.
/// (`cool` alone is not enough: with `isolate` off, an account that an
/// earlier call of the test read stays warm after `cool`, and the figures
/// then depend on the order of the calls.)
abstract contract GasBase is TestBase {
    VmGas internal constant vmGas = VmGas(address(uint160(uint256(keccak256("hevm cheat code")))));
    address internal constant CONSOLE = 0x000000000000000000636F6e736F6c652e6c6f67;

    /// The largest group whose code is under the cap on code that
    /// `foundry.toml` sets (`FORMAT.md` section 12.3).
    uint256 internal constant GROUP_CAP = 98_303;
    /// The most bytes the arena can hold when a step starts: under
    /// `Arena.LIMIT`, in whole words.
    uint256 internal constant CAP_FILL = Arena.LIMIT - 32;
    /// The gas of one transaction.
    uint256 internal constant TX_GAS = 32_000_000;

    // ---- the constants of the bound (see above) ----

    uint256 internal constant NO_STEP = 16_381;
    uint256 internal constant SAVE = 4 * 22_100 + 5_000;
    uint256 internal constant LARGEST_STEP = 1_694_389;
    uint256 internal constant WORD = 2_100 + 20_000;
    uint256 internal constant FLUSH = 500;
    uint256 internal constant NODE = 2_800;
    uint256 internal constant FRAME = 500;
    /// The most nodes one step makes and frames it pushes (`Arena`).
    uint256 internal constant STEP_NODES = 17;
    uint256 internal constant STEP_FRAMES = 2;
    /// The least number of steps whose bytes reach `Arena.LIMIT`:
    /// `ceil(524,288 / 2,368)`.
    uint256 internal constant STEPS_TO_LIMIT = 222;

    FixedStore internal store;
    FormEvaluator internal ev;
    MeteredEvaluator internal mev;
    RunOwner internal owner;
    RunOwner internal mowner;

    uint256 private nextRun = 1;
    uint256 private nextCode = 0x40000;

    /// The bound of one flush that writes `w` words of `nodes` nodes and
    /// `frames` frames.
    function flushBound(uint256 w, uint256 nodes, uint256 frames) internal pure returns (uint256) {
        return FLUSH + WORD * w + NODE * nodes + FRAME * frames;
    }

    /// The bound of a call of `n` steps whose `flushes` flushes write `w`
    /// words of `nodes` nodes and `frames` frames in all.
    function callBound(uint256 n, uint256 flushes, uint256 w, uint256 nodes, uint256 frames)
        internal
        pure
        returns (uint256)
    {
        return NO_STEP + SAVE + n * LARGEST_STEP + flushes * FLUSH + WORD * w + NODE * nodes + FRAME * frames;
    }

    /// The bound of a call of `n` steps, whatever the state.
    function stateFreeBound(uint256 n) internal pure returns (uint256) {
        uint256 words = STEP_NODES * 3 + STEP_FRAMES * 2;
        uint256 perStep = LARGEST_STEP + WORD * words + NODE * STEP_NODES + FRAME * STEP_FRAMES;
        return NO_STEP + SAVE + n * perStep + FLUSH * (1 + (n - 1) / STEPS_TO_LIMIT);
    }

    function _deploy() internal {
        store = new FixedStore();
        ev = new FormEvaluator(store);
        mev = new MeteredEvaluator(store);
        owner = new RunOwner(ev, "gas");
        mowner = new RunOwner(mev, "gas");
    }

    function _labels() internal pure returns (IFormEvaluator.RunLabels memory l) {
        l.cell = keccak256("Con");
        l.end = keccak256("Nil");
        l.record = keccak256("Rec");
        l.zero = keccak256("Zero");
        l.succ = keccak256("Succ");
    }

    /// Puts `group` as the code of a new address, as a store keeps it (the
    /// byte 0x00, then the group), and makes the store give it for a key.
    function _keep(bytes memory group) internal returns (bytes32 key, address code) {
        require(group.length <= GROUP_CAP, "the group does not fit");
        code = address(uint160(nextCode));
        nextCode += 1;
        vm.etch(code, bytes.concat(hex"00", group));
        key = keccak256(abi.encode("gas group", code));
        store.set(key, code, 0);
    }

    function _newRun(RunOwner o, bytes32 key, uint256 argument, uint256 count) internal returns (uint256 id) {
        id = nextRun;
        nextRun = id + 1;
        o.start(id, key, argument, _labels(), count);
    }

    /// The same run on both evaluators, each advanced `steps` steps.
    function _pair(bytes32 key, uint256 argument, uint256 count, uint256 steps)
        internal
        returns (uint256 real, uint256 metered)
    {
        real = _newRun(owner, key, argument, count);
        metered = _newRun(mowner, key, argument, count);
        if (steps != 0) {
            owner.advance(real, steps);
            mowner.advance(metered, steps);
        }
    }

    /// One call of `run(id, n)` on the `FormEvaluator`.
    function _measure(uint256 id, uint256 n) internal returns (uint256 used, uint256 done) {
        (used, done) = owner.measure(id, n);
    }

    /// One call of `runMetered(id, n, fill)`.
    function _meter(uint256 id, uint256 n, uint256 fill) internal returns (MeteredEvaluator.Meter memory mt) {
        mt = mowner.meter(id, n, fill);
    }

    /// One call of `runMetered(id, n, fill)`, and the number of storage
    /// writes of the evaluator during it, as forge records them.
    /// `Runs.save` makes 5 of them.
    function _writes(uint256 id, uint256 n, uint256 fill)
        internal
        returns (MeteredEvaluator.Meter memory mt, uint256 writes)
    {
        vm.record();
        mt = mowner.meter(id, n, fill);
        (, bytes32[] memory w) = vm.accesses(address(mev));
        writes = w.length;
    }

    function _log(string memory what, uint256 v) internal view {
        (bool sent,) =
            CONSOLE.staticcall(abi.encodeWithSignature("log(string,uint256)", string.concat("GAS ", what), v));
        if (!sent) return;
    }

    function _logMeter(string memory what, MeteredEvaluator.Meter memory mt) internal view {
        _log(string.concat(what, ": steps done"), mt.done);
        _log(string.concat(what, ": gas of the steps"), mt.stepsGas);
        _log(string.concat(what, ": gas of the largest step"), mt.stepGas);
        _log(string.concat(what, ": most bytes a step added to the arena"), mt.stepGrowth);
        _log(string.concat(what, ": mid-call flushes"), mt.midFlushes);
        _log(string.concat(what, ": gas of the largest mid-call flush"), mt.midFlushGas);
        _log(string.concat(what, ": frames at that flush"), mt.midFlushFrames);
        _log(string.concat(what, ": arena bytes at that flush"), mt.midFlushArena);
        _log(string.concat(what, ": gas of the end-of-call flush"), mt.endFlushGas);
        _log(string.concat(what, ": frames at the end-of-call flush"), mt.endFlushFrames);
        _log(string.concat(what, ": arena bytes at the end-of-call flush"), mt.endArena);
        _log(string.concat(what, ": gas of the save"), mt.saveGas);
    }
}

/// The gas of `run` calls of no step and of one step, and the bound
/// without the state.
/// forge-config: default.isolate = true
contract CallGasTest is GasBase {
    using Build for Build.G;

    bytes32 internal constantKey;
    address internal constantCode;
    bytes32 internal listKey;
    address internal listCode;

    uint256 internal zeroRun;
    uint256 internal doneRun;
    uint256 internal firstRun;
    uint256 internal mFirstRun;
    uint256 internal listRun;
    uint256 internal mListRun;

    /// `λx0 => λx1 => (.Done, ())`: 13 steps (`MACHINE.md` section 11.1).
    function _constant() internal returns (bytes32 key, address code) {
        Build.G memory g = Build.start();
        return _keep(g.group(g.two(g.result("Done"))));
    }

    /// `MACHINE.md` section 11.2: step 6 opens the list.
    function _listMatch() internal returns (bytes32 key, address code) {
        Build.G memory g = Build.start();
        uint256 leaf = g.result("Empty");
        uint256 e1 = g.efq();
        uint256 unitArm = g.mat("()", leaf, e1);
        uint256 b = g.efq();
        uint256 e2 = g.efq();
        uint256 conArm = g.mat("Con", b, e2);
        uint256 nilArm = g.mat("Nil", unitArm, conArm);
        return _keep(g.group(g.lam(1, g.prj(nilArm))));
    }

    function setUp() public {
        vmGas.pauseGasMetering();
        _deploy();
        (constantKey, constantCode) = _constant();
        (listKey, listCode) = _listMatch();
        zeroRun = _newRun(owner, constantKey, 0, 0);
        owner.advance(zeroRun, 5);
        doneRun = _newRun(owner, constantKey, 0, 0);
        owner.finish(doneRun);
        (firstRun, mFirstRun) = _pair(constantKey, 0, 0, 0);
        (listRun, mListRun) = _pair(listKey, 0, 3, 5);
        vmGas.resumeGasMetering();
    }

    /// A call with a limit of 0 steps on a Running run: it reads the run,
    /// opens an empty arena, does no step, and writes nothing.
    function test_zero_step_call() public {
        (uint256 used, uint256 done) = _measure(zeroRun, 0);
        eq(done, 0, "no step");
        _log("zero-step call", used);
        eq(used, NO_STEP, "a call of no step");
    }

    /// A call on a finished run does no step and writes nothing.
    function test_call_on_a_finished_run() public {
        (uint256 used, uint256 done) = _measure(doneRun, 1);
        eq(done, 0, "no step after the end");
        _log("call on a finished run", used);
        eq(used, 16_456, "a call on a finished run");
    }

    /// The first step of a run (row W5), in a call of its own: the flush
    /// writes the waiting call that the step makes (one node, one word),
    /// and the save writes the run's head for the first time after `begin`.
    function test_one_step_call_first_step() public {
        (uint256 used, uint256 done) = _measure(firstRun, 1);
        eq(done, 1, "one step");
        _log("one-step call, step 1", used);
        eq(used, 89_210, "the call");
        (MeteredEvaluator.Meter memory mt, uint256 writes) = _writes(mFirstRun, 1, 0);
        _logMeter("one-step call, step 1", mt);
        eq(mt.stepGas, 4_780, "the step");
        eq(mt.endFlushGas, 24_340, "the flush");
        eq(mt.saveGas, 43_998, "the save");
        eq(writes, 1 + 5, "one word of the node and the save");
        check(mt.endFlushGas <= flushBound(1, 1, 0), "the flush is within its bound");
        check(used <= callBound(1, 1, 1, 1, 0), "the call is within its bound");
    }

    /// The step that opens the list at an index below the number of parts
    /// (step 6, row W2), in a call of its own, cold. It makes 17 nodes and
    /// pushes 2 frames, which fill `Arena.RESERVE` exactly. The flush writes
    /// the 16 nodes that the two frames reach (all but the outer pair: 9
    /// pairs, 6 labels and the lazy list, 25 words) and the 2 frames, at the
    /// slots of the two frames that `begin` wrote (4 words), so 29 words.
    function test_one_step_call_opening_the_list() public {
        (uint256 used, uint256 done) = _measure(listRun, 1);
        eq(done, 1, "one step");
        _log("one-step call, the opening of the list", used);
        eq(used, 653_013, "the call");
        (MeteredEvaluator.Meter memory mt, uint256 writes) = _writes(mListRun, 1, 0);
        _logMeter("one-step call, the opening of the list", mt);
        eq(mt.stepGrowth, Arena.RESERVE, "the opening of the list fills the reserve");
        eq(mt.endFlushFrames, 2, "two frames in the arena");
        eq(writes, 29 + 5, "29 words of the flush and the save");
        eq(mt.stepGas, 26_139, "the step");
        eq(mt.endFlushGas, 598_185, "the flush");
        eq(mt.saveGas, 12_598, "the save");
        check(mt.endFlushGas <= flushBound(29, 16, 2), "the flush is within its bound");
        check(used <= callBound(1, 1, 29, 16, 2), "the call is within its bound");
    }

    /// The bound without the state (see `GasBase`): a call of 10 steps fits
    /// in one transaction, and the bound of a call of 11 steps does not.
    function test_the_bound_without_the_state() public pure {
        eq(stateFreeBound(1), 109_781 + 2_958_489 + 500, "one step");
        eq(stateFreeBound(10), 29_695_171, "ten steps");
        check(stateFreeBound(10) <= TX_GAS, "ten steps fit in one transaction");
        check(stateFreeBound(11) > TX_GAS, "the bound of eleven steps does not");
        eq(stateFreeBound(223), 109_781 + 223 * 2_958_489 + 2 * 500, "a call that can flush once in its middle");
    }
}

/// The largest steps of `MACHINE.md` section 9, in groups of `GROUP_CAP`
/// bytes, with an empty arena and with the arena at its cap.
/// forge-config: default.isolate = true
contract LargestStepGasTest is GasBase {
    using GroupWriter for GroupWriter.G;

    uint256 internal constant FRAME_BYTES = 15; // the header, one member entry and the type
    uint256 internal constant ENTRY_BYTES = 12; // `λx0 => λx1 =>`: two `Lam` nodes of 6 bytes
    uint256 internal constant PROBES = 3;

    address internal bindersCode;
    uint256 internal binders;
    uint256[PROBES] internal probeIndex;
    uint256[PROBES] internal probeRun;
    uint256[PROBES] internal mProbeRun;

    address internal chainCode;
    uint256 internal apps;
    uint256 internal chainRun;
    uint256 internal mChainRun;

    address internal labelCode;
    uint256 internal labelBytes;
    uint256 internal labelRun;
    uint256 internal mLabelRun;

    function setUp() public {
        vmGas.pauseGasMetering();
        _deploy();
        _setUpBinders();
        _setUpChain();
        _setUpLabel();
        vmGas.resumeGasMetering();
    }

    /// The deepest nest of binders above a `Var` node: `d` nested `Lam Q1`
    /// binders (6 bytes each) around `(x_a, (x_b, (x_c, ())))` in one group of
    /// at most `GROUP_CAP` bytes, applied to `d - 2` `Rfl` arguments through
    /// two helper groups plus the two initial `Give` frames (`x0` and `x1`).
    /// Each `Arg` frame takes 5 steps (`R1`, `E7`, `R2`/`A4`, `W1`, `W5`), so
    /// `12 + 6 * (d - 2)` steps leave the mode at `Eval(Var(idx[0]), env)`
    /// with `d` slots in the environment; each later probe comes 3 steps later
    /// (`E1`, `R4`, `E10`). Each variable is row E1.
    function _setUpBinders() internal {
        uint256 leafBytes = PROBES * 15 + 7;
        uint256 d = (GROUP_CAP - FRAME_BYTES - leafBytes) / 6;
        binders = d;
        uint256 slots = d;
        uint256[PROBES] memory idx = [slots / 2, slots - 2, slots - 1];
        GroupWriter.G memory g = GroupWriter.start(GROUP_CAP);
        uint256[PROBES] memory vars;
        for (uint256 p = 0; p < PROBES; p++) {
            vars[p] = g.var_(idx[p]);
        }
        uint256 node = g.lab("()");
        for (uint256 p = PROBES; p > 0; p--) {
            node = g.tup(1, vars[p - 1], node);
        }
        for (uint256 i = d; i > 0; i--) {
            node = g.lam(1, node);
        }
        bytes32 targetKey;
        (targetKey, bindersCode) = _keep(g.finish(node));

        uint256 extra = d - 2;
        uint256 firstHalf = extra / 2;
        uint256 secondHalf = extra - firstHalf;
        bytes32 halfKey = _applyRfls(targetKey, firstHalf);
        bytes32 entryKey = _applyRfls(halfKey, secondHalf);
        for (uint256 p = 0; p < PROBES; p++) {
            probeIndex[p] = idx[p];
            (probeRun[p], mProbeRun[p]) = _pair(entryKey, 1, 0, 12 + 6 * extra + 3 * p);
        }
    }

    /// A group whose body applies `targetKey` to `n` `Rfl` arguments at Q1.
    function _applyRfls(bytes32 targetKey, uint256 n) internal returns (bytes32 key) {
        GroupWriter.G memory g = GroupWriter.start(FRAME_BYTES + 33 + 11 * n);
        uint256 f = g.refKey(targetKey);
        for (uint256 i = 0; i < n; i++) {
            uint256 r = g.rfl();
            f = g.app(1, f, r);
        }
        (key,) = _keep(g.finish(f));
    }

    /// The longest chain of `App` nodes before a head:
    /// `λx0 => (... ((λ{} {==}) ... {==}) x0)` with `inner` inner `App Q1`
    /// nodes on `Rfl` (11 bytes each) above an `Efq` head (1 byte) and one
    /// outer `App Q1` on `Var 0` (15 bytes). Step 4 is row W6 on the
    /// outermost `App`, which follows every `f` child to the `Efq` head.
    function _setUpChain() internal {
        uint256 outerBytes = 6 + 15 + 1; // outer `Lam Q1`, outer `App Q1` + `Var 0`, head `Efq`
        uint256 inner = (GROUP_CAP - FRAME_BYTES - outerBytes) / 11;
        apps = inner + 1;
        GroupWriter.G memory g = GroupWriter.start(GROUP_CAP);
        uint256 f = g.efq();
        for (uint256 i = 0; i < inner; i++) {
            uint256 r = g.rfl();
            f = g.app(1, f, r);
        }
        uint256 x = g.var_(0);
        f = g.app(1, f, x);
        uint256 body = g.lam(1, f);
        bytes32 key;
        (key, chainCode) = _keep(g.finish(body));
        (chainRun, mChainRun) = _pair(key, 3, 0, 3);
    }

    /// The longest label: `λx0 => λx1 => .aaa...`. Step 7 is W7, step 8 is
    /// row E6, which copies the label to memory and hashes it.
    function _setUpLabel() internal {
        uint256 n = GROUP_CAP - FRAME_BYTES - ENTRY_BYTES - 5;
        labelBytes = n;
        GroupWriter.G memory g = GroupWriter.start(GROUP_CAP);
        uint256 lab = g.longLab(n);
        uint256 body = g.lam(1, g.lam(1, lab));
        bytes32 key;
        (key, labelCode) = _keep(g.finish(body));
        (labelRun, mLabelRun) = _pair(key, 4, 0, 7);
    }

    struct Three {
        uint256 call; // one call of the `FormEvaluator` that does the step
        uint256 empty; // the step, with an empty arena
        uint256 atCap; // the step, with the arena at its cap
        uint256 flushAtCap; // the end-of-call flush after it
    }

    /// The step of `id` and `mid`: one call of the `FormEvaluator`, and
    /// `runMetered` with an empty arena and with `CAP_FILL` bytes in the
    /// arena (`MeteredEvaluator`, `fill`).
    function _three(string memory what, uint256 id, uint256 mid) internal returns (Three memory t) {
        uint256 done;
        (t.call, done) = _measure(id, 1);
        eq(done, 1, "one step");
        uint256 snap = vm.snapshotState();
        MeteredEvaluator.Meter memory a = _meter(mid, 1, 0);
        vm.revertToState(snap);
        MeteredEvaluator.Meter memory b = _meter(mid, 1, CAP_FILL);
        eq(a.done, 1, "one step, empty arena");
        eq(b.done, 1, "one step, arena at its cap");
        eq(b.midFlushes, 0, "no flush in the middle of a call of one step");
        t.empty = a.stepGas;
        t.atCap = b.stepGas;
        t.flushAtCap = b.endFlushGas;
        _log(string.concat(what, ": one-step call"), t.call);
        _log(string.concat(what, ": the step, empty arena"), t.empty);
        _log(string.concat(what, ": the step, arena at its cap"), t.atCap);
        _log(string.concat(what, ": end-of-call flush, arena at its cap"), t.flushAtCap);
    }

    function test_largest_steps() public {
        eq(binders, 16_372, "the deepest nest");
        eq(apps, 8_934, "the longest chain");
        eq(labelBytes, 98_271, "the longest label");
        uint256[PROBES] memory callPin = [uint256(88_246), 153_446, 158_555];
        uint256[PROBES] memory emptyPin = [uint256(61_900), 127_104, 132_213];
        uint256[PROBES] memory capPin = [uint256(71_435), 141_439, 146_932];
        for (uint256 p = 0; p < PROBES; p++) {
            Three memory e =
                _three(string.concat("E1 at index ", vmGas.toString(probeIndex[p])), probeRun[p], mProbeRun[p]);
            eq(e.call, callPin[p], "E1: the call");
            eq(e.empty, emptyPin[p], "E1: the step, empty arena");
            eq(e.atCap, capPin[p], "E1: the step, arena at its cap");
        }
        Three memory w = _three("W6 on the longest App chain", chainRun, mChainRun);
        eq(w.call, 1_739_307, "W6: the call");
        eq(w.empty, 1_688_286, "W6: the step, empty arena");
        eq(w.atCap, LARGEST_STEP, "W6: the step, arena at its cap");
        Three memory l = _three("E6 on the longest label", labelRun, mLabelRun);
        eq(l.call, 111_961, "E6: the call");
        eq(l.empty, 62_060, "E6: the step, empty arena");
        eq(l.atCap, 263_926, "E6: the step, arena at its cap");
        check(w.atCap > l.atCap && w.atCap > capPin[PROBES - 1], "the App chain is the largest step");
        // Each call of one step is within the bound, with the most that a
        // flush after one step can write (17 nodes, 2 frames, 55 words).
        check(w.call <= callBound(1, 1, 55, 17, 2), "the W6 call is within its bound");
        check(w.call <= stateFreeBound(1), "the W6 call is within the bound without the state");
    }
}

/// The flushes: in the middle of a call at the cap, with the most that the
/// state can reach, and at the end of a call of one step on a deep stack.
/// forge-config: default.isolate = true
contract FlushGasTest is GasBase {
    using GroupWriter for GroupWriter.G;

    /// The steps after which a call whose steps each push one frame and
    /// make no node first has `Arena.LIMIT` bytes or more in its arena:
    /// `ceil(524,288 / 96)`.
    uint256 internal constant FRAME_STEPS = 5462;
    /// The same for steps that each make two nodes: `524,288 / 256`.
    uint256 internal constant ENV_STEPS = 2048;
    uint256 internal constant DEEP = 4000;
    uint256 internal constant SHALLOW = 8;

    address internal tupCode;
    address internal letCode;
    uint256 internal framesRun;
    uint256 internal mFramesRun;
    uint256 internal envRun;
    uint256 internal mEnvRun;
    uint256 internal deepRun;
    uint256 internal mDeepRun;
    uint256 internal shallowRun;
    uint256 internal mShallowRun;

    /// `λx0 => λx1 => Tup Q1 (... (Tup Q1 () {==}) ...) {==}` with `n`
    /// pairs nested in their first field. Steps 1 to 6 bind x0 and x1, step
    /// 7 is W7, and each of the next `n` steps is row E10, which pushes
    /// `TupA` and makes no node: after `7 + k` steps the stack holds `k`
    /// frames, each with the environment of x0 and x1 in its word 1.
    function _tupChain(uint256 n) internal returns (bytes32 key, address code) {
        GroupWriter.G memory g = GroupWriter.start(16 + 11 * n + 32);
        uint256 node = g.lab("()");
        for (uint256 i = 0; i < n; i++) {
            uint256 b = g.rfl();
            node = g.tup(1, node, b);
        }
        return _keep(g.finish(g.lam(1, g.lam(1, node))));
    }

    /// `λx0 => λx1 => let0 _ = {==}; ... let0 _ = {==}; (.A, ())` with `n`
    /// `let`s at Q0. Steps 1 to 6 bind x0 and x1, step 7 is W7, and each of
    /// the next `n` steps is row E4 at Q0, which makes a dead term and an
    /// environment cell (256 bytes of the arena) and pushes no frame: the
    /// environment grows by one slot a step, and every cell and dead term
    /// stays reachable from the mode.
    function _letNest(uint256 n) internal returns (bytes32 key, address code) {
        GroupWriter.G memory g = GroupWriter.start(16 + 11 * n + 64);
        uint256 a = g.lab("A");
        uint256 u = g.lab("()");
        uint256 node = g.tup(1, a, u);
        for (uint256 i = 0; i < n; i++) {
            uint256 v = g.rfl();
            node = g.let_(0, v, node);
        }
        return _keep(g.finish(g.lam(1, g.lam(1, node))));
    }

    function setUp() public {
        vmGas.pauseGasMetering();
        _deploy();
        bytes32 tupKey;
        bytes32 letKey;
        (tupKey, tupCode) = _tupChain(FRAME_STEPS + 100);
        (letKey, letCode) = _letNest(ENV_STEPS + 100);
        (framesRun, mFramesRun) = _pair(tupKey, 0, 0, 7);
        (envRun, mEnvRun) = _pair(letKey, 0, 0, 7);
        (deepRun, mDeepRun) = _pair(tupKey, 1, 0, 7 + DEEP);
        (shallowRun, mShallowRun) = _pair(tupKey, 2, 0, 7 + SHALLOW);
        vmGas.resumeGasMetering();
    }

    /// A deep stack: a call of 5,463 steps of row E10 from an empty arena.
    /// After step 5,462 the arena holds 5,462 frames (524,352 bytes), all
    /// on the stack, so the call flushes in its middle and writes them all:
    /// 2 new words each (word 1, the environment, is a stored reference).
    /// These are the most words a flush writes for each byte of the arena
    /// in these tests: 2 words for 96 bytes, against about 4.5 words for 256
    /// bytes in the environment below.
    function test_mid_call_flush_of_frames() public {
        uint256 n = FRAME_STEPS + 1;
        (uint256 used, uint256 done) = _measure(framesRun, n);
        eq(done, n, "every step");
        _log("frames: call", used);
        eq(used, 256_260_319, "the call");
        (MeteredEvaluator.Meter memory mt, uint256 writes) = _writes(mFramesRun, n, 0);
        _logMeter("frames", mt);
        _log("frames: words written", writes);
        eq(mt.midFlushes, 1, "one mid-call flush");
        eq(mt.midFlushFrames, FRAME_STEPS, "every frame is in the arena at the flush");
        eq(mt.midFlushArena, FRAME_STEPS * 96, "the arena at the flush");
        eq(mt.endFlushFrames, 1, "the frame of the last step");
        eq(writes, 2 * FRAME_STEPS + 2 + 5, "the words of the frames and the save");
        eq(mt.midFlushGas, 243_384_321, "the mid-call flush");
        eq(mt.endFlushGas, 45_032, "the end-of-call flush");
        check(mt.midFlushGas <= flushBound(2 * FRAME_STEPS, 0, FRAME_STEPS), "the mid-call flush is within its bound");
        check(used <= callBound(n, 2, 2 * n, 0, n), "the call is within its bound");
        check(mt.midFlushGas > TX_GAS, "the mid-call flush alone needs more than one transaction");
    }

    /// A long environment: a call of 2,049 steps of row E4 at Q0 from an
    /// empty arena. After step 2,048 the arena holds 2,048 dead terms and
    /// 2,048 cells (524,288 bytes), all reachable from the mode, so the call
    /// flushes in its middle and writes them all. The same steps less one
    /// write the same nodes in the flush at the end of the call: 9,216
    /// words, 2 for each dead term (its node and its environment), 2 for
    /// each cell (its slot and the next cell) and a third for the 1,024
    /// cells whose jump is not the next cell. The walk of these 4,096 nodes
    /// gives the constant `NODE` its measured part:
    /// `(213,511,825 - 9,216 * 22,100 - 500) / 4,096` = 2,402, rounded up.
    function test_mid_call_flush_of_an_environment() public {
        uint256 n = ENV_STEPS + 1;
        (uint256 used, uint256 done) = _measure(envRun, n);
        eq(done, n, "every step");
        _log("environment: call", used);
        eq(used, 219_856_158, "the call");
        uint256 snap = vm.snapshotState();
        (MeteredEvaluator.Meter memory mt, uint256 writes) = _writes(mEnvRun, n, 0);
        _logMeter("environment", mt);
        _log("environment: words written", writes);
        eq(mt.midFlushes, 1, "one mid-call flush");
        eq(mt.midFlushArena, ENV_STEPS * 256, "the arena at the flush");
        eq(mt.midFlushGas, 213_511_822, "the mid-call flush");
        vm.revertToState(snap);
        (MeteredEvaluator.Meter memory less, uint256 lessWrites) = _writes(mEnvRun, ENV_STEPS, 0);
        _logMeter("environment, one step less", less);
        _log("environment, one step less: words written", lessWrites);
        eq(less.midFlushes, 0, "no mid-call flush");
        eq(less.endArena, ENV_STEPS * 256, "the arena at the end");
        eq(lessWrites, 9_216 + 5, "the words of the nodes and the save");
        eq(less.endFlushGas, 213_511_825, "the end-of-call flush");
        // The call of 2,049 steps writes 4 words more at its end: the dead
        // term and the cell of its last step.
        eq(writes, lessWrites + 4, "the last step's two nodes");
        check(mt.midFlushGas <= flushBound(9_216, 4_096, 0), "the mid-call flush is within its bound");
        check(used <= callBound(n, 2, 9_216 + 4, 4_096 + 2, 0), "the call is within its bound");
    }

    /// The flush at the end of a call of one step on a deep stack writes
    /// only what that step made: the frame that row E10 pushes. The frames
    /// below the depth that the call started at are not read or written, so
    /// the call costs the same with 4,000 frames below as with 8.
    function test_one_step_on_a_deep_stack() public {
        (uint256 deep,) = _measure(deepRun, 1);
        (uint256 shallow,) = _measure(shallowRun, 1);
        _log("one step at depth 4,000: call", deep);
        _log("one step at depth 8: call", shallow);
        eq(deep, shallow, "one step costs the same at depth 4,000 and 8");
        eq(deep, 76_208, "the call");
        (MeteredEvaluator.Meter memory a, uint256 writes) = _writes(mDeepRun, 1, 0);
        _logMeter("one step at depth 4,000", a);
        eq(a.endFlushFrames, 1, "one frame in the arena");
        eq(writes, 2 + 5, "the frame's two words and the save");
        eq(a.stepGas, 5_286, "the step");
        eq(a.endFlushGas, 45_032, "the end-of-call flush");
        check(a.endFlushGas <= flushBound(2, 0, 1), "the flush is within its bound");
        check(deep <= callBound(1, 1, 2, 0, 1), "the call is within its bound");
    }
}
