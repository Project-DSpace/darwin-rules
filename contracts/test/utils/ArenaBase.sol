// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.38;

import {TestBase} from "./TestBase.sol";
import {Build} from "./Build.sol";
import {Groups, FixedStore} from "./Groups.sol";
import {ArenaProbe, IArenaHook} from "./ArenaProbe.sol";
import {IFormEvaluator, IFormPartSource} from "../../src/IFormEvaluator.sol";
import {FormEvaluator} from "../../src/FormEvaluator.sol";
import {Slots} from "../../src/eval/Slots.sol";
import {Values} from "../../src/eval/Values.sol";
import {Env} from "../../src/eval/Env.sol";
import {Runs, Frames} from "../../src/eval/Machine.sol";
import {Arena} from "../../src/eval/Arena.sol";
import {TransientFlag} from "./Transactions.sol";

/// The cheat codes that read the environment and pause the metering of gas.
interface VmMore {
    function envOr(string calldata name, uint256 defaultValue) external view returns (uint256);
    function pauseGasMetering() external;
    function resumeGasMetering() external;
}

/// A base for the tests of the arena and its flushes, with:
///
/// - the books: a walk over the whole list of parts, the same walk keeping
///   nodes of every kind on the stack, a projection applied to the list
///   (case A2), and `Nat.double`;
/// - a checker of a saved state in an evaluator's storage, from given roots
///   or from the run's slots, that keeps its tables in memory, so that it
///   also runs inside a static call;
/// - the hook of `ArenaProbe`, which checks storage right after each flush
///   in the middle of a call;
/// - a check of storage inside `partLabels`, which a `run` call calls while
///   it steps;
/// - the flush points of any call, computed from the growth of each step.
///
/// The test contract owns the runs, so it is their part source: part `i`
/// has the label hashes `keccak256(abi.encode(partSalt, i, k))` for `k` 0,
/// 1 and 2.
abstract contract ArenaBase is TestBase, IFormPartSource, IArenaHook {
    using Build for Build.G;

    VmMore internal constant vmMore = VmMore(address(uint160(uint256(keccak256("hevm cheat code")))));

    uint256 internal constant RUNNING = 2;
    uint256 internal constant VALUE = 3;
    uint256 internal constant STUCK = 4;
    uint256 internal constant ALL = type(uint256).max;

    /// The meta bits of a reference without the memory tag.
    uint256 internal constant META = ~uint256((1 << 208) - 1) & ~uint256(1 << 247);

    FixedStore internal store;
    FormEvaluator internal ev;

    uint256 internal partCount;
    bytes32 internal partSalt;
    /// `partLabels` reverts for every index from this one on.
    uint256 internal revertFrom = type(uint256).max;

    /// When set, `partLabels` checks the saved state of the run at
    /// `checkBase` in the storage of `checkTarget` before it answers.
    address internal checkTarget;
    uint256 internal checkBase;

    /// The flushes that the hook saw: their number and the step count after
    /// each.
    uint256 internal hookCount;
    uint256[] internal hookSteps;

    address[] internal codes;
    uint256 private nextCode = 0x20000;

    struct Out {
        uint256 status;
        bytes32 result;
        uint256 steps;
    }

    function setUp() public virtual {
        store = new FixedStore();
        ev = new FormEvaluator(store);
    }

    // ---- the parts, the books and the runs ----

    function partLabels(uint256 index) external view returns (bytes32, bytes32, bytes32) {
        if (index >= revertFrom) revert("no part at this index");
        if (checkTarget != address(0)) _checkSlots(checkTarget, checkBase);
        bytes32[3] memory p = part(index);
        return (p[0], p[1], p[2]);
    }

    function part(uint256 i) internal view returns (bytes32[3] memory p) {
        p[0] = keccak256(abi.encode(partSalt, i, uint256(0)));
        p[1] = keccak256(abi.encode(partSalt, i, uint256(1)));
        p[2] = keccak256(abi.encode(partSalt, i, uint256(2)));
    }

    function parts() internal view returns (bytes32[3][] memory ps) {
        ps = new bytes32[3][](partCount);
        for (uint256 i = 0; i < partCount; i++) {
            ps[i] = part(i);
        }
    }

    function runLabels() internal pure returns (IFormEvaluator.RunLabels memory l) {
        l.cell = keccak256("Con");
        l.end = keccak256("Nil");
        l.record = keccak256("Rec");
        l.zero = keccak256("Zero");
        l.succ = keccak256("Succ");
    }

    /// Puts the code of `group` at a new address, and makes the store give
    /// that address and position 0 for the returned key.
    function keep(bytes memory group) internal returns (bytes32 key) {
        address code = address(uint160(nextCode));
        nextCode += 1;
        vm.etch(code, Groups.code(group));
        codes.push(code);
        key = keccak256(abi.encode("test group", code));
        store.set(key, code, 0);
    }

    /// The walk over the whole list of parts, which calls itself by
    /// position for the rest of the list:
    /// `W = λn => λ{(,): λ{.Nil: λ{(): (.Done, ()); λ{}}; λ{.Con: λ{(,): λh => λ{(,): λt => λ{(): W n t; λ{}}}}; λ{}}}}`.
    ///
    /// Its steps, row by row from `MACHINE.md`: W5, R3, W1, W5, R3 (5 steps)
    /// to the walk of the list; then for each part 21 steps: W2 (the list
    /// opens), W3 (not `Nil`), W3 (`Con`), W2, W1 (`h`), W2, W1 (`t`), W3
    /// (`()`), W7, E9, E9, E2, W5, R1, E1, R2 with A4, W1 (`n`), W5, R1, E1,
    /// R2 with A4; then W2 (the list at its end opens), W3 (`Nil`), W3
    /// (`()`), W7, E10, E6, R4, E6, R5 and R0 (10 steps). So `N` parts give
    /// `Done(Value, Done)` in `21N + 15` steps. Each part opens the list at
    /// row W2: 17 nodes and two frames, the largest step.
    function listWalk() internal returns (bytes32) {
        Build.G memory g = Build.start();
        uint256 done = g.result("Done");
        uint256 nilUnit = g.mat("()", done, g.efq());
        uint256 self = g.app(1, g.app(1, g.refPos(0), g.var_(2)), g.var_(0));
        uint256 tUnit = g.mat("()", self, g.efq());
        uint256 ph = g.prj(g.lam(1, g.prj(g.lam(1, tUnit))));
        uint256 conArm = g.mat("Con", ph, g.efq());
        uint256 nilArm = g.mat("Nil", nilUnit, conArm);
        return keep(g.group(g.lam(1, g.prj(nilArm))));
    }

    /// What the reference machine gives for `listWalk` with `n` parts.
    function listWalkRef(uint256 n) internal pure returns (Out memory o) {
        o.status = VALUE;
        o.result = keccak256("Done");
        o.steps = 21 * n + 15;
    }

    /// The walk over the list that keeps, for each part, an environment of
    /// six slots with a dead term and two closures on the stack until the
    /// end of the run, so that the state saved at a flush holds nodes of
    /// every kind with children, and cells whose `jump` is a reference:
    /// `W = λn => λ{(,): λ{.Nil: λ{(): (.Done, ()); λ{}}; λ{.Con: λ{(,): λh =>
    /// λ{(,): λt => λ{(): L; λ{}}}}; λ{}}}}`, where `L` is
    /// `!d = x (Q0); !+f = λz => d; !+g = λz => f; !+r = W n t; r`.
    ///
    /// Its steps, as for `listWalk`: 5, then for each part 29: W2, W3, W3,
    /// W2, W1, W2, W1, W3, W7, E4 (`d`), E4, E5 and R6 (`f`), E4, E5 and R6
    /// (`g`), E4 (`r`), E9, E9, E2, W5, R1, E1, R2 with A4, W1, W5, R1, E1,
    /// R2 with A4; then W2, W3, W3, W7, E10, E6, R4, E6, R5 (9), then R6 and
    /// E1 for each part as the values return through the frames of `r`, and
    /// R0. So `N` parts give `Done(Value, Done)` in `31N + 15` steps. The
    /// slot `g` is the sixth of its environment, and its cell's `jump` is
    /// the cell of `t`, the third.
    function walkKeep() internal returns (bytes32) {
        Build.G memory g = Build.start();
        uint256 done = g.result("Done");
        uint256 nilUnit = g.mat("()", done, g.efq());
        uint256 tUnit = g.mat("()", _keepLeaf(g), g.efq());
        uint256 ph = g.prj(g.lam(1, g.prj(g.lam(1, tUnit))));
        uint256 conArm = g.mat("Con", ph, g.efq());
        uint256 nilArm = g.mat("Nil", nilUnit, conArm);
        return keep(g.group(g.lam(1, g.prj(nilArm))));
    }

    /// `L` of `walkKeep`, in the environment `[t, h, n]`.
    function _keepLeaf(Build.G memory g) private pure returns (uint256) {
        uint256 self = g.app(1, g.app(1, g.refPos(0), g.var_(5)), g.var_(3));
        uint256 lr = g.let_(1, self, g.var_(0));
        uint256 lg = g.let_(1, g.lam(1, g.var_(1)), lr);
        uint256 lf = g.let_(1, g.lam(1, g.var_(1)), lg);
        return g.let_(0, g.lab("x"), lf);
    }

    /// What the reference machine gives for `walkKeep` with `n` parts.
    function walkKeepRef(uint256 n) internal pure returns (Out memory o) {
        o.status = VALUE;
        o.result = keccak256("Done");
        o.steps = 31 * n + 15;
    }

    /// A projection applied to the list, so that the list opens in case A2
    /// of row R2: `λn => λl => (λ{(,): λh => λt => (.Done, ())} {l : Rfl})`.
    /// The annotation keeps the application from being a match node. Steps:
    /// W5, R3, W1, W5, R3, W1, W7, E9, E5, R1, E3, E1, R2 with A2 (step 13:
    /// the list opens and two frames are pushed), E5, R3, E5, R3, E10, E6,
    /// R4, E6, R5, R0: `Done(Value, Done)` in 23 steps.
    function applyList() internal returns (bytes32) {
        Build.G memory g = Build.start();
        uint256 h = g.lam(1, g.lam(1, g.result("Done")));
        uint256 p = g.prj(h);
        uint256 x = g.ann(g.var_(0), g.rfl());
        return keep(g.group(g.two(g.app(1, p, x))));
    }

    /// The group of `Nat.double` (`FORMAT.md` section 14) and an entry that
    /// calls it on the argument: `λx0 => λx1 => Nat.double x0`. Its result
    /// for every argument of 1 or more is a successor, which is not of the
    /// result's shape: `Done(Stuck, 0)`. Its stack grows with the argument.
    function double() internal returns (bytes32) {
        address nat = address(0x30000);
        address dbl = address(0x30001);
        vm.etch(nat, Groups.code(Groups.nat()));
        vm.etch(dbl, Groups.code(Groups.natDouble()));
        codes.push(nat);
        codes.push(dbl);
        store.set(Groups.NAT_ARMS_KEY, nat, 0);
        store.set(Groups.NAT_KEY, nat, 1);
        store.set(Groups.NAT_DOUBLE_KEY, dbl, 0);
        Build.G memory g = Build.start();
        uint256 ref = g.refKey(Groups.NAT_DOUBLE_KEY);
        uint256 x = g.var_(1);
        return keep(g.group(g.two(g.app(1, ref, x))));
    }

    /// Begins and seals the run `id` of `key` on `arg` with `partCount`
    /// parts, in the evaluator at `t`.
    function begin(address t, uint256 id, bytes32 key, uint256 arg) internal {
        IFormEvaluator(t).begin(id, key, arg, runLabels());
        IFormEvaluator(t).seal(id, partCount);
    }

    /// The run of `key` on `arg` with `evaluate`.
    function preview(bytes32 key, uint256 arg) internal returns (Out memory o) {
        IFormEvaluator.RunStatus s;
        (s, o.result, o.steps) = ev.evaluate(key, arg, runLabels(), parts());
        o.status = uint256(s);
    }

    /// One `run` call; `steps` is the number of steps it did.
    function call_(address t, uint256 id, uint256 k) internal returns (Out memory o) {
        IFormEvaluator.RunStatus s;
        (s, o.result, o.steps) = IFormEvaluator(t).run(id, k);
        o.status = uint256(s);
    }

    /// A new evaluator with the run `id` of `key` on `arg`, run in one call.
    function uncut(bytes32 key, uint256 arg) internal returns (Out memory o) {
        FormEvaluator e = new FormEvaluator(store);
        begin(address(e), 1, key, arg);
        o = call_(address(e), 1, ALL);
        checkSaved(address(e), 1);
    }

    function same(Out memory a, Out memory b, string memory what) internal pure {
        eq(a.status, b.status, what);
        eq(a.result, b.result, what);
        eq(a.steps, b.steps, what);
    }

    /// Marks the evaluator at `t`, the store, the codes of the groups and
    /// this contract cold, as at the start of a transaction, so that two
    /// calls made on equal states use equal gas.
    function coolAll(address t) internal {
        vm.cool(t);
        vm.cool(address(store));
        vm.cool(address(this));
        for (uint256 i = 0; i < codes.length; i++) {
            vm.cool(codes[i]);
        }
    }

    // ---- transactions ----

    /// Whether two calls of this test run in separate transactions.
    function isolated() internal returns (bool) {
        TransientFlag f = new TransientFlag();
        f.set();
        return f.get() == 0;
    }

    /// With the variable `ARENA_ISOLATE` at 1, the test must run with each
    /// call in a transaction of its own (`forge test --isolate`).
    function requireIsolationWhenAsked() internal {
        if (vmMore.envOr("ARENA_ISOLATE", uint256(0)) == 1) {
            check(isolated(), "each call of the test is a transaction of its own");
        }
    }

    /// Calls `t` with `data` and exactly `gasLimit` gas, and returns whether
    /// the call succeeded, what it returned and the gas the call used with
    /// the cost of making it, without reverting. An external call of this
    /// contract, so that the gas the call gets does not depend on how the
    /// test's calls are made into transactions.
    function callWithGas(address t, bytes calldata data, uint256 gasLimit)
        external
        returns (bool ok, bytes memory out, uint256 used)
    {
        check(msg.sender == address(this), "called by the test");
        uint256 g = gasleft();
        (ok, out) = t.call{gas: gasLimit}(data);
        used = g - gasleft();
    }

    /// In one transaction: the call `failing` with `gasLimit` gas and with
    /// `partLabels` reverting from index `revertFrom_` on, which must fail;
    /// a check that the run's words in storage are `wordsBefore`; then the
    /// call `next` with all the gas, which must succeed. Returns what `next`
    /// returned.
    function failThenGo(
        address t,
        uint256 id,
        bytes calldata failing,
        uint256 gasLimit,
        uint256 revertFrom_,
        bytes32 wordsBefore,
        bytes calldata next
    ) external returns (bytes memory out) {
        check(msg.sender == address(this), "called by the test");
        revertFrom = revertFrom_;
        (bool ok,) = t.call{gas: gasLimit}(failing);
        revertFrom = type(uint256).max;
        check(!ok, "the call fails");
        eq(runWords(t, id), wordsBefore, "after a failed call the run's words are as before it");
        checkSaved(t, id);
        bool ok2;
        (ok2, out) = t.call(next);
        check(ok2, "the next call in the same transaction succeeds");
    }

    // ---- the saved state ----

    function load(address t, uint256 slot) internal view returns (bytes32) {
        return vm.load(t, bytes32(slot));
    }

    /// A digest of the words of run `id` in the evaluator at `t`: its slots
    /// `B + 0` to `B + 12`, and the slots of frames 0 to `depth + 63`, so
    /// also frames above the depth that a call could have written. Not
    /// metered.
    function runWords(address t, uint256 id) internal returns (bytes32 d) {
        vmMore.pauseGasMetering();
        uint256 base = Slots.runBase(address(this), id);
        for (uint256 i = 0; i <= Runs.LABELS + 4; i++) {
            d = keccak256(abi.encode(d, load(t, base + i)));
        }
        uint256 depth = uint256(load(t, base + Runs.DEPTH));
        uint256 f = Slots.frameBase(base);
        for (uint256 i = 0; i < 2 * (depth + 64); i++) {
            d = keccak256(abi.encode(d, load(t, f + i)));
        }
        vmMore.resumeGasMetering();
    }

    /// The saved state of run `id` in the evaluator at `t`, from its slots:
    /// every node it reaches reads back (`checkState`). The checks of the
    /// tests' own state are not metered, so that a test's gas is that of
    /// the calls it makes.
    function checkSaved(address t, uint256 id) internal returns (uint256 n) {
        vmMore.pauseGasMetering();
        n = _checkSavedView(t, id);
        vmMore.resumeGasMetering();
    }

    function _checkSavedView(address t, uint256 id) internal view returns (uint256) {
        uint256 base = Slots.runBase(address(this), id);
        uint256 h = uint256(load(t, base + Runs.HEAD));
        uint256 depth = uint256(load(t, base + Runs.DEPTH));
        return checkState(t, base, uint8(h >> 8), load(t, base + Runs.REF), depth);
    }

    /// Every node that the state (`mode`, `r`, and frames 0 to `depth - 1`
    /// in the slots of the run at `base`) reaches reads back from the
    /// storage of `t`: the words at its slot, read with `vm.load`, hash to
    /// its reference (`Values.make`), so the node is there whole. No
    /// reference that it reaches has the memory tag, and each frame has a
    /// kind. A finished run (`Done`) has no root. Returns the number of
    /// nodes. The tables are in memory, and the memory is given back at the
    /// end.
    function checkState(address t, uint256 base, uint8 mode, bytes32 r, uint256 depth)
        internal
        view
        returns (uint256 nodes)
    {
        nodes = _checkStateSized(t, base, mode, r, depth, 1 << 13);
    }

    /// `checkState` with a stack of at least `size` entries (a power of
    /// two) and a table of four times as many, smaller for a check whose
    /// memory is metered.
    function _checkStateSized(address t, uint256 base, uint8 mode, bytes32 r, uint256 depth, uint256 size)
        internal
        view
        returns (uint256 nodes)
    {
        if (mode == Runs.DONE) return 0;
        uint256 free;
        assembly ("memory-safe") {
            free := mload(0x40)
        }
        while (size < 4 * (depth + 64)) size <<= 1;
        bytes32[] memory todo = new bytes32[](size);
        uint256 n = 0;
        check(uint256(r) & Values.MEM == 0, "the mode's reference has no memory tag");
        todo[n++] = r;
        uint256 f = Slots.frameBase(base);
        for (uint256 i = 0; i < depth; i++) {
            uint8 k = Frames.kindOf(load(t, f + 2 * i));
            check(k >= Frames.ARG && k <= Frames.MINB, "a frame below the depth has a kind");
            todo[n++] = load(t, f + 2 * i + 1);
        }
        nodes = _walk(t, todo, n, new bytes32[](4 * size));
        assembly ("memory-safe") {
            mstore(0x40, free)
        }
    }

    function _walk(address t, bytes32[] memory todo, uint256 n, bytes32[] memory seen)
        private
        view
        returns (uint256 nodes)
    {
        while (n != 0) {
            bytes32 x = todo[--n];
            if (x == 0 || x == Values.PROOF_REF || !_insert(seen, x)) continue;
            nodes += 1;
            check(2 * nodes < seen.length, "the checker's table holds the nodes");
            check(uint256(x) & Values.MEM == 0, "no memory reference in storage");
            uint8 k = Values.kind(x);
            check(k >= Values.LABEL && k <= Values.CELL && k != Values.PROOF, "a reference has a kind");
            uint256 nb = Slots.nodeBase(x);
            bytes32 w0 = load(t, nb);
            bytes32 w1 = load(t, nb + 1);
            bytes32 w2 = load(t, nb + 2);
            eq(Values.make(uint256(x) & META, w0, w1, w2), x, "a reachable node reads back from storage");
            check(n + 3 <= todo.length, "the checker's stack holds the nodes");
            if (k == Values.PAIR || k == Values.CELL) todo[n++] = w0;
            if (k == Values.PAIR || k == Values.CELL || k == Values.CLOSURE || k == Values.WAITING || k == Values.DEAD)
            {
                todo[n++] = w1;
            }
            if (k == Values.CELL && w2 != Env.JUMP_EMPTY) todo[n++] = w2;
        }
    }

    /// Adds `x` to the open-addressed table `seen`; false if it was there.
    function _insert(bytes32[] memory seen, bytes32 x) private pure returns (bool) {
        uint256 mask = seen.length - 1;
        uint256 i = uint256(x) & mask;
        while (true) {
            bytes32 y = seen[i];
            if (y == x) return false;
            if (y == 0) {
                seen[i] = x;
                return true;
            }
            i = (i + 1) & mask;
        }
        return false;
    }

    /// The check of `partLabels`, inside a `run` call: the head of the run
    /// as the last call saved it, and every frame slot that holds a frame
    /// (frames are written from slot 0 up, so the first empty slot ends
    /// them), reach only nodes that read back. Storage changes only when a
    /// flush writes, so it is here as the last flush of the call (or the
    /// end of the call before) left it.
    function _checkSlots(address t, uint256 base) internal view {
        uint256 depth = 0;
        uint256 f = Slots.frameBase(base);
        while (Frames.kindOf(load(t, f + 2 * depth)) != 0) depth += 1;
        uint256 h = uint256(load(t, base + Runs.HEAD));
        bytes32 r = load(t, base + Runs.REF);
        // A finished run has no root in its reference; its frames are
        // checked through a mode that has one, with the reference 0 (the
        // empty environment).
        uint8 mode = uint8(h >> 8);
        if (mode == Runs.DONE) {
            mode = Runs.RETURN;
            r = 0;
        }
        _checkStateSized(t, base, mode, r, depth, 1 << 9);
    }

    // ---- the hook of the probe ----

    /// Right after each flush in the middle of a probe's call: the state
    /// that the flush saved has the digest of the state before it (the same
    /// frames, the same kinds and meta bits), and every node that it reaches
    /// reads back from the probe's storage. Not metered.
    function afterMidFlush(uint256 runId, uint256 steps, uint8 mode, bytes32 r, uint256 depth, bytes32 digest)
        external
    {
        vmMore.pauseGasMetering();
        uint256 base = Slots.runBase(address(this), runId);
        eq(_digestFromSlots(msg.sender, base, mode, r, depth), digest, "the flush wrote the frames that were there");
        checkState(msg.sender, base, mode, r, depth);
        hookCount += 1;
        hookSteps.push(steps);
        vmMore.resumeGasMetering();
    }

    /// `ArenaProbe`'s digest of a state, read from the slots of `t`.
    function _digestFromSlots(address t, uint256 base, uint8 mode, bytes32 r, uint256 depth)
        internal
        view
        returns (bytes32 d)
    {
        d = keccak256(abi.encode(uint256(mode), uint256(r) & META));
        uint256 f = Slots.frameBase(base);
        for (uint256 i = depth; i > 0; i--) {
            uint256 s = f + 2 * (i - 1);
            d = keccak256(abi.encode(d, load(t, s), uint256(load(t, s + 1)) & META));
        }
    }

    function resetHook() internal {
        hookCount = 0;
        delete hookSteps;
    }

    // ---- the growth of steps and the flush points ----

    /// A new probe with run 1 of `key` on `arg`, run in one call that keeps
    /// the growth of every step; the hook is on.
    function growthOf(bytes32 key, uint256 arg, uint256 total) internal returns (ArenaProbe.Report memory rep) {
        ArenaProbe p = new ArenaProbe(store);
        begin(address(p), 1, key, arg);
        resetHook();
        rep = p.runProbe(1, ALL, total, true);
        eq(rep.done, total, "the probe does the whole run");
        eq(hookCount, rep.flushes, "the hook runs after each flush in the middle of the call");
        uint256[] memory sim = flushPoints(rep.growth, 0, ALL, total);
        eq(sim.length, rep.flushes, "the flushes are where the growth of the steps puts them");
        for (uint256 i = 0; i < sim.length; i++) {
            eq(sim[i], rep.flushAt[i], "a flush is after the step the growth gives");
            eq(sim[i], hookSteps[i], "the hook runs after that step");
        }
        checkSaved(address(p), 1);
    }

    /// The bytes that step `s` (1 for the first step of the run) added to
    /// the arena.
    function growthAt(bytes memory g, uint256 s) internal pure returns (uint256) {
        return (uint256(uint8(g[2 * (s - 1)])) << 8) | uint256(uint8(g[2 * (s - 1) + 1]));
    }

    /// The step counts after which a call that starts after step `from`,
    /// with a limit of `max` steps, flushes in its middle, for a run of
    /// `total` steps: the arena holds what the steps since the call's start
    /// or the last flush added, and a step that leaves it at `Arena.LIMIT`
    /// bytes or more is followed by a flush when the call has steps left and
    /// the run is not finished. The growth of a step depends only on its
    /// row, never on where its inputs are kept: every node and every pushed
    /// frame takes new memory, and a pop frees none.
    function flushPoints(bytes memory g, uint256 from, uint256 max, uint256 total)
        internal
        pure
        returns (uint256[] memory pts)
    {
        uint256 end = max >= total - from ? total : from + max;
        uint256[] memory tmp = new uint256[](64);
        uint256 n = 0;
        uint256 acc = 0;
        for (uint256 s = from + 1; s <= end; s++) {
            acc += growthAt(g, s);
            if (s < end && acc >= Arena.LIMIT) {
                tmp[n++] = s;
                acc = 0;
            }
        }
        pts = new uint256[](n);
        for (uint256 i = 0; i < n; i++) {
            pts[i] = tmp[i];
        }
    }
}
