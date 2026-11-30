// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.38;

import {IFormStore} from "../IFormStore.sol";
import {IFormPartSource} from "../IFormEvaluator.sol";
import {Slots} from "./Slots.sol";
import {Values} from "./Values.sol";
import {Env} from "./Env.sol";
import {Group} from "./Group.sol";
import {Machine, Runs, Frames} from "./Machine.sol";
import {Arena} from "./Arena.sol";

/// The inputs of a run that a step reads and that are not kept in the run's
/// slots (`MACHINE.md` section 2): the store, and where the part labels come
/// from. The run labels and the number of parts are in the run's slots.
struct Ctx {
    IFormStore store; // the store of every key (row E2)
    address owner; // for `run`: the run's owner, whose `partLabels` gives the parts
    bool fromCalldata; // true for `evaluate`: the parts are in the call's data
    uint256 parts; // with `fromCalldata`: the calldata offset of `parts[0]`
}

/// @title The steps of the machine
/// @notice One call of `one` is one step of `MACHINE.md` section 5.2: one row
/// of the tables of section 5.3, with the case of section 5.5 that rows R1,
/// R2 and R3 use. The rows are tried in the order of the tables, and each
/// row is marked in a comment next to the code that does it. Where to find
/// each row:
///
/// | Rows               | Function                                           |
/// | ------------------ | -------------------------------------------------- |
/// | E1 to E11          | `_eval`, and `_ref` for E2                         |
/// | R0                 | `_return`, then `_finish` (section 8)              |
/// | R1 to R8           | `_return`                                          |
/// | R9                 | `_meet`                                            |
/// | A1 to A5           | `_apply`, `_beta` (A1), `_split` (A2), `_select` (A3) |
/// | W1 to W7           | `_walk`, `_walkLam` (W1), `_walkPrj` (W2),         |
/// |                    | `_walkMat` (W3), `_walkApp` (W6 and W7)            |
/// | expansion (sec. 7) | `_open`, `_expandNat`, `_expandList`, `_record`    |
///
/// "Stuck" in a row is `Runs.toStuck`: the mode becomes `Done(Stuck, 0)`.
/// Every step adds 1 to the step count, the step that sets the mode to
/// `Done` too.
///
/// The work of one step is the work that section 9 allows: at most one
/// stored node read with its children found by their distances (and, for
/// rows W6 and W7, the `f` children of `App` nodes up to the head and the
/// `Var` child), at most one label hashed, at most one environment lookup,
/// at most one key looked up in the store, the labels of at most one part,
/// a fixed number of new nodes (at most `Arena.STEP_NODES`, when the list is
/// opened), at most one pop and two pushes (`Arena.STEP_FRAMES`); a change
/// that raises either must raise the constant in `Arena`. No step reads
/// the gas that is left, the caller, the time or the block.
library Step {
    /// The label hash of the label `()` (`MACHINE.md` section 1).
    bytes32 internal constant U = 0x861731d50c3880a2ca1994d5ec287b94b2f4bd832a67d3e41c08177bdd5674fe;
    /// The label hashes of the labels `Q0`, `Q1` and `Q2` (`MACHINE.md` section 1).
    bytes32 internal constant H0 = 0x486ae9bb832dcd7e3f55ca8343cce851e67d0c081c5de35a1fab86f2d63dfea4;
    bytes32 internal constant H1 = 0xb2f912b4047b734180970feaadfa8c61ac3599eda687195d1975ff444e5ccb78;
    bytes32 internal constant H2 = 0x077c631b4adba29ee04e53952bdf71225db5e5041eae90184f1b231cb45c6f60;

    /// The offsets of the run labels from `Runs.LABELS`, in the order of
    /// `IFormEvaluator.RunLabels`.
    uint256 private constant CELL = 0;
    uint256 private constant END = 1;
    uint256 private constant RECORD = 2;
    uint256 private constant ZERO = 3;
    uint256 private constant SUCC = 4;

    /// The size in calldata of one part of `evaluate`: three words.
    uint256 private constant PART_SIZE = 96;

    /// Does steps until `max` steps are done or the mode is `Done`, and
    /// returns the number of steps done: exactly the smaller of `max` and the
    /// steps left (`MACHINE.md` section 10).
    ///
    /// The memory that a step takes (the fields of a stored node, the inputs
    /// of a hash, the data of a call) is not used after the step, since `m`
    /// and `c` hold only words. So, without an arena (`evaluate`), the free
    /// memory pointer is set back after each step, and the cost of memory in
    /// one step does not grow with the number of steps done before it in the
    /// same call. With an arena (`run`), see `_manyInArena`.
    function many(Machine memory m, Ctx memory c, uint256 max) internal returns (uint256 done) {
        if (m.sp > Values.TRANSIENT) return _manyInArena(m, c, max);
        while (done < max && m.mode != Runs.DONE) {
            uint256 free = _freeMemory();
            one(m, c);
            _setFreeMemory(free);
            unchecked {
                ++done;
            }
        }
    }

    /// `many` with an arena (`Arena`). The steps and their count are those
    /// of `many` without an arena; only where the nodes and frames are kept
    /// differs.
    ///
    /// The reserve. Before each step the free memory pointer is set
    /// `Arena.RESERVE` bytes above the arena's top, so that the nodes and
    /// frames that the step makes (at most `Arena.STEP_NODES` nodes and
    /// `Arena.STEP_FRAMES` frames) go below it and the step's own memory goes
    /// above it, and neither writes over the other. After the step the arena
    /// is checked against the reserve. A step within the bounds of
    /// `Arena.STEP_NODES` and `Arena.STEP_FRAMES` never fails the check; a
    /// step that did would have written over its own memory, and its call
    /// reverts with no data, so nothing it did is kept.
    ///
    /// The mid-call flush. After a step that leaves the arena at
    /// `Arena.LIMIT` bytes or more, if the call has steps left, the arena is
    /// flushed and the steps go on in the same call with the arena empty.
    /// The last step of a call is never followed by one: the flush at the
    /// end of `run` writes what it leaves. At the end the free memory
    /// pointer is the arena's first free byte.
    ///
    /// The loop reads the arena's top once after each step, and keeps the
    /// top plus `Arena.RESERVE` in a local for the check. After a step it
    /// tests the arena's size first, since that test is false after almost
    /// every step; the three tests before a flush read memory only, so their
    /// order changes nothing but the gas.
    function _manyInArena(Machine memory m, Ctx memory c, uint256 max) private returns (uint256 done) {
        uint256 sp = m.sp;
        uint256 full = Arena.fullAt(sp);
        while (done < max && m.mode != Runs.DONE) {
            uint256 reserve = Arena.top(sp) + Arena.RESERVE;
            _setFreeMemory(reserve);
            one(m, c);
            uint256 t = Arena.top(sp);
            if (t > reserve) revert();
            unchecked {
                ++done;
            }
            if (t >= full && done < max && m.mode != Runs.DONE) {
                // The step's own memory is not read again: the flush's
                // buffer and stack start at the arena's top.
                _setFreeMemory(t);
                Arena.flush(m);
            }
        }
        _setFreeMemory(Arena.top(sp));
    }

    /// One step (`MACHINE.md` section 5.2). The mode must not be `Done`.
    function one(Machine memory m, Ctx memory c) internal {
        uint8 mode = m.mode;
        if (mode == Runs.EVAL) _eval(m, c);
        else if (mode == Runs.RETURN) _return(m, c);
        else if (mode == Runs.WALK) _walk(m, c);
        else Runs.toStuck(m); // no other mode is ever saved for a run that is not Done
        // Unchecked: the step count starts at 0 (`Runs.start`), only this
        // contract writes it (`Runs.save`), and it grows by 1 a step. Each
        // step costs gas, so it stays far below 2^256 - 1.
        unchecked {
            m.steps += 1;
        }
    }

    // ---- mode Eval(t, e): rows E1 to E11 ----

    function _eval(Machine memory m, Ctx memory c) private {
        uint256 sp = m.sp;
        bytes32 e = m.r;
        Group.Node memory n = Group.read(m.t);
        uint8 tag = n.tag;
        if (tag == Group.VAR) {
            // Row E1: the slot at index i of e; a value gives Return, a dead
            // term or a too short environment is Stuck.
            (bytes32 s, bool ok) = Env.at(sp, e, n.n);
            if (ok && Values.isValue(s)) Runs.toReturn(m, s);
            else Runs.toStuck(m);
        } else if (tag == Group.REF_KEY || tag == Group.REF_POS) {
            // Row E2.
            _ref(m, c, n);
        } else if (tag == Group.ANN) {
            // Row E3: Eval(x, e).
            Runs.toEval(m, n.c0, e);
        } else if (tag == Group.LET) {
            // Row E4.
            if (n.q != 0) {
                Frames.pushLetV(m, n.q, n.c1, e);
                Runs.toEval(m, n.c0, e);
            } else {
                Runs.toEval(m, n.c1, Env.push(sp, e, Values.dead(sp, n.c0, e)));
            }
        } else if (_makesClosure(tag)) {
            // Row E5: Lam, Prj, Mat, Efq, Typ, All, Sig, Enu, Eql.
            Runs.toReturn(m, Values.closure(sp, n.p, e));
        } else if (tag == Group.LAB) {
            // Row E6: label(keccak256(k)).
            Runs.toReturn(m, Values.label(sp, Group.labelHash(n)));
        } else if (tag == Group.RFL) {
            // Row E7.
            Runs.toReturn(m, Values.PROOF_REF);
        } else if (tag == Group.MIN) {
            // Row E8: push MinA(b, e), Eval(a, e).
            Frames.pushMinA(m, n.c1, e);
            Runs.toEval(m, n.c0, e);
        } else if (tag == Group.APP) {
            // Row E9: push Arg(q, x, e), Eval(f, e).
            Frames.pushArg(m, n.q, n.c1, e);
            Runs.toEval(m, n.c0, e);
        } else if (tag == Group.TUP) {
            // Row E10.
            if (n.q != 0) {
                Frames.pushTupA(m, n.q, n.c1, e);
                Runs.toEval(m, n.c0, e);
            } else {
                Frames.pushTupB(m, 0, Values.dead(sp, n.c0, e));
                Runs.toEval(m, n.c1, e);
            }
        } else if (tag == Group.RWT) {
            // Row E11: push RwtE(f, e), Eval(x, e).
            Frames.pushRwtE(m, n.c2, e);
            Runs.toEval(m, n.c0, e);
        } else {
            // No other tag is in a stored group (`FORMAT.md` section 6).
            Runs.toStuck(m);
        }
    }

    /// Row E2: find the member and walk its body, `Walk(r, [], [])`. For tag
    /// 0x01 the store gives the group and the position of the key; for tag
    /// 0x13 the position is in the same group. A tag 0x01 key that the store
    /// does not hold is Stuck: no rule of `Eval` unfolds a reference to a
    /// definition that is not in the book. A store that ran the checks of
    /// `FORMAT.md` section 12.1 never keeps such a key.
    function _ref(Machine memory m, Ctx memory c, Group.Node memory n) private view {
        address code;
        uint32 position;
        if (n.tag == Group.REF_KEY) {
            (code, position) = Group.find(c.store, n.key);
            if (code == address(0)) {
                Runs.toStuck(m);
                return;
            }
        } else {
            code = Group.codeAt(n.p);
            position = uint32(n.n);
        }
        Runs.toWalk(m, Group.bodyRoot(code, position), Env.EMPTY, 0);
    }

    /// Whether a node of this tag evaluates to a closure (row E5).
    function _makesClosure(uint8 tag) private pure returns (bool) {
        return Group.inSet(tag, Group.SET_CLOSURE);
    }

    // ---- mode Return(v): rows R0 to R9 ----

    function _return(Machine memory m, Ctx memory c) private {
        bytes32 v = m.r;
        if (m.depth == 0) {
            // Row R0: the stack is empty; the run finishes (section 8).
            _finish(m, c, v);
            return;
        }
        (bytes32 w0, bytes32 w1) = Frames.top(m);
        Frames.pop(m);
        uint8 kind = Frames.kindOf(w0);
        uint8 q = Frames.qOf(w0);
        uint256 node = Frames.nodeOf(w0);
        if (kind == Frames.ARG) {
            // Row R1: Arg(q, x, e).
            if (q != 0) {
                Frames.pushFun(m, q, v);
                Runs.toEval(m, node, w1);
            } else {
                _apply(m, c, v, 0, Values.dead(m.sp, node, w1));
            }
        } else if (kind == Frames.FUN) {
            // Row R2: Fun(q, f); apply f to (q, v).
            _apply(m, c, w1, q, v);
        } else if (kind == Frames.GIVE) {
            // Row R3: Give(q, s); apply v to (q, s).
            _apply(m, c, v, q, w1);
        } else if (kind == Frames.TUPA) {
            // Row R4: TupA(q, b, e); push TupB(q, v), Eval(b, e).
            Frames.pushTupB(m, q, v);
            Runs.toEval(m, node, w1);
        } else if (kind == Frames.TUPB) {
            // Row R5: TupB(q, s); Return(pair(q, s, v, d)), d as section 4.3.
            Runs.toReturn(m, Values.pair(m.sp, q, w1, v));
        } else if (kind == Frames.LETV) {
            // Row R6: LetV(q, f, e); the data check at Q2 is one flag read.
            if (q == 2 && !Values.isData(v)) Runs.toStuck(m);
            else Runs.toEval(m, node, Env.push(m.sp, w1, v));
        } else if (kind == Frames.RWTE) {
            // Row R7: RwtE(f, e); only a proof goes on.
            if (Values.kind(v) == Values.PROOF) Runs.toEval(m, node, w1);
            else Runs.toStuck(m);
        } else if (kind == Frames.MINA) {
            // Row R8: MinA(b, e); push MinB(v), Eval(b, e).
            Frames.pushMinB(m, v);
            Runs.toEval(m, node, w1);
        } else if (kind == Frames.MINB) {
            // Row R9.
            _meet(m, w1, v);
        } else {
            // No other kind of frame is ever pushed.
            Runs.toStuck(m);
        }
    }

    /// Row R9: `MinB(a)` with the value `v`. Both must be labels whose label
    /// hashes are H0, H1 or H2; the result is `Term.qmin`. Otherwise Stuck.
    function _meet(Machine memory m, bytes32 a, bytes32 v) private {
        if (Values.kind(a) != Values.LABEL || Values.kind(v) != Values.LABEL) {
            Runs.toStuck(m);
            return;
        }
        bytes32 i = Values.labelOf(m.sp, a);
        bytes32 j = Values.labelOf(m.sp, v);
        if (!_isQuantity(i) || !_isQuantity(j)) {
            Runs.toStuck(m);
            return;
        }
        bytes32 r;
        if (i == H2) r = j;
        else if (j == H2) r = i;
        else if (i == H0 || j == H0) r = H0;
        else r = H1;
        Runs.toReturn(m, Values.label(m.sp, r));
    }

    function _isQuantity(bytes32 h) private pure returns (bool) {
        return h == H0 || h == H1 || h == H2;
    }

    /// Section 8, with row R0: the end of a run with the value `v` and an
    /// empty stack. A lazy value is first expanded. `pair(Q1, label(h),
    /// label(U), d)` gives Value with the result `h`; every other value gives
    /// Stuck with the result 0.
    function _finish(Machine memory m, Ctx memory c, bytes32 v) private {
        (bool ok, uint8 r, bytes32 a, bytes32 b) = _open(m, c, v);
        if (
            ok && r == 1 && Values.kind(a) == Values.LABEL && Values.kind(b) == Values.LABEL
                && Values.labelOf(m.sp, b) == U
        ) {
            Runs.toValue(m, Values.labelOf(m.sp, a));
        } else {
            Runs.toStuck(m);
        }
    }

    // ---- section 5.5: apply a value to an argument, cases A1 to A5 ----

    /// Applies the value `f` to the argument `(q, s)`, in the step of row R1,
    /// R2 or R3 that calls it. If `q` is live, `s` is a value.
    function _apply(Machine memory m, Ctx memory c, bytes32 f, uint8 q, bytes32 s) private {
        uint8 k = Values.kind(f);
        if (k != Values.CLOSURE && k != Values.WAITING) {
            // Case A5: a label, a proof, a pair or a lazy value.
            Runs.toStuck(m);
            return;
        }
        (uint256 t, bytes32 e) = Values.termOf(m.sp, f);
        if (k == Values.WAITING) {
            // Case A4: push Give(q, s), Walk(t, e, [(q, s)]); the spine is that one frame.
            Frames.pushGive(m, q, s);
            Runs.toWalk(m, t, e, 1);
            return;
        }
        Group.Node memory n = Group.read(t);
        if (n.tag == Group.LAM) {
            _beta(m, n, e, q, s); // case A1
        } else if (n.tag == Group.PRJ) {
            _split(m, c, n, e, q, s); // case A2
        } else if (n.tag == Group.MAT) {
            _select(m, n, e, q, s); // case A3
        } else {
            Runs.toStuck(m); // case A5: a closure of Efq, Typ, All, Sig, Enu or Eql
        }
    }

    /// Case A1: `closure(Lam p b, e)`. The quantities of the lambda and the
    /// argument must be both live or both Q0, and a Q2 lambda needs data
    /// (one flag read). Then Eval(b, e') with `s` added at the front of `e`.
    function _beta(Machine memory m, Group.Node memory n, bytes32 e, uint8 q, bytes32 s) private {
        if (!_admits(n.q, q, s)) {
            Runs.toStuck(m);
            return;
        }
        Runs.toEval(m, n.c0, Env.push(m.sp, e, s));
    }

    /// Case A2: `closure(Prj h, e)`. Q0 is Stuck; a lazy value is expanded
    /// (section 7); a pair `pair(r, a, b, d)` pushes Give(q, b) and then
    /// Give(fld(r, q), a), and the mode becomes Eval(h, e); any other value
    /// is Stuck.
    function _split(Machine memory m, Ctx memory c, Group.Node memory n, bytes32 e, uint8 q, bytes32 s) private {
        if (q == 0) {
            Runs.toStuck(m);
            return;
        }
        (bool ok, uint8 r, bytes32 a, bytes32 b) = _open(m, c, s);
        if (!ok) {
            Runs.toStuck(m);
            return;
        }
        _pushFields(m, q, r, a, b);
        Runs.toEval(m, n.c0, e);
    }

    /// Case A3: `closure(Mat k h m, e)`. Q0 or a value that is not a label is
    /// Stuck. `label(keccak256(k))` gives Eval(h, e); another label pushes
    /// Give(q, s) and gives Eval(m, e).
    function _select(Machine memory m, Group.Node memory n, bytes32 e, uint8 q, bytes32 s) private {
        if (q == 0 || Values.kind(s) != Values.LABEL) {
            Runs.toStuck(m);
            return;
        }
        if (Values.labelOf(m.sp, s) == Group.labelHash(n)) {
            Runs.toEval(m, n.c0, e);
        } else {
            Frames.pushGive(m, q, s);
            Runs.toEval(m, n.c1, e);
        }
    }

    // ---- mode Walk(t, e, S): rows W1 to W7 ----

    function _walk(Machine memory m, Ctx memory c) private {
        Group.Node memory n = Group.read(m.t);
        uint8 tag = n.tag;
        if (Group.isCaseTree(tag)) {
            if (m.j == 0) {
                // Row W5: a case tree node and an empty spine.
                Runs.toReturn(m, Values.waiting(m.sp, n.p, m.r));
            } else if (tag == Group.MAT) {
                // Rows W3, W2 and W1 are tested in the order of how often
                // they come; their tags differ, so the order changes nothing
                // but the gas.
                _walkMat(m, n); // row W3
            } else if (tag == Group.PRJ) {
                _walkPrj(m, c, n); // row W2
            } else if (tag == Group.LAM) {
                _walkLam(m, n); // row W1
            } else {
                // Row W4: Efq with a spine that is not empty.
                Runs.toStuck(m);
            }
        } else if (tag == Group.APP) {
            _walkApp(m, n); // row W6, or row W7 if it is not a match node
        } else {
            // Row W7: the leaf. Eval(t, e); the frames of the spine stay on
            // the stack as ordinary frames, and no frame is pushed or popped.
            Runs.toEval(m, n.p, m.r);
        }
    }

    /// Row W1: `Lam p f` and the spine `(q, s)` then `S'`. The checks of case
    /// A1, then pop and Walk(f, e', S'), with `s` added at the front of `e`.
    function _walkLam(Machine memory m, Group.Node memory n) private {
        (uint8 q, bytes32 s) = Frames.spineTop(m);
        if (!_admits(n.q, q, s)) {
            Runs.toStuck(m);
            return;
        }
        Frames.pop(m);
        // Unchecked: `_walk` comes here only with `m.j` 1 or more (row W5
        // takes `m.j` 0).
        uint256 j;
        unchecked {
            j = m.j - 1;
        }
        Runs.toWalk(m, n.c0, Env.push(m.sp, m.r, s), j);
    }

    /// Row W2: `Prj h` and the spine `(q, s)` then `S'`. Q0 is Stuck; a lazy
    /// value is expanded (section 7); a pair `pair(r, a, b, d)` pops, pushes
    /// Give(q, b) and then Give(fld(r, q), a), and the mode becomes
    /// Walk(h, e, S'') with a spine one longer; any other value is Stuck.
    function _walkPrj(Machine memory m, Ctx memory c, Group.Node memory n) private {
        (uint8 q, bytes32 s) = Frames.spineTop(m);
        if (q == 0) {
            Runs.toStuck(m);
            return;
        }
        (bool ok, uint8 r, bytes32 a, bytes32 b) = _open(m, c, s);
        if (!ok) {
            Runs.toStuck(m);
            return;
        }
        Frames.pop(m);
        _pushFields(m, q, r, a, b);
        Runs.toWalk(m, n.c0, m.r, m.j + 1);
    }

    /// Row W3: `Mat k h m` and the spine `(q, s)` then `S'`. Q0 or a value
    /// that is not a label is Stuck. `label(keccak256(k))` pops and gives
    /// Walk(h, e, S'); another label gives Walk(m, e, S), with the stack as it
    /// is.
    function _walkMat(Machine memory m, Group.Node memory n) private {
        (uint8 q, bytes32 s) = Frames.spineTop(m);
        if (q == 0 || Values.kind(s) != Values.LABEL) {
            Runs.toStuck(m);
            return;
        }
        if (Values.labelOf(m.sp, s) == Group.labelHash(n)) {
            Frames.pop(m);
            // Unchecked: as in `_walkLam`, `m.j` is 1 or more here.
            uint256 j;
            unchecked {
                j = m.j - 1;
            }
            Runs.toWalk(m, n.c0, m.r, j);
        } else {
            Runs.toWalk(m, n.c1, m.r, m.j);
        }
    }

    /// Rows W6 and W7 for an `App q f x` node. It is a match node when `x` is
    /// a `Var v` node and the head of `f` is a case tree node (`MACHINE.md`
    /// section 1). Row W6: the slot `s` at index `v` of `e`; a too short
    /// environment, or a dead term at a live `q`, is Stuck; otherwise push
    /// Give(q, s) and Walk(f, e, (q, s) then S). Any other `App` node is row
    /// W7: Eval(t, e) with the spine left on the stack.
    function _walkApp(Machine memory m, Group.Node memory n) private {
        Group.Node memory x = Group.read(n.c1);
        if (x.tag == Group.VAR) {
            (, uint8 headTag) = Group.head(n.c0);
            if (Group.isCaseTree(headTag)) {
                // Row W6.
                (bytes32 s, bool ok) = Env.at(m.sp, m.r, x.n);
                if (!ok || (n.q != 0 && !Values.isValue(s))) {
                    Runs.toStuck(m);
                    return;
                }
                Frames.pushGive(m, n.q, s);
                Runs.toWalk(m, n.c0, m.r, m.j + 1);
                return;
            }
        }
        // Row W7.
        Runs.toEval(m, n.p, m.r);
    }

    // ---- the parts that rows share ----

    /// The checks of a lambda `p` that receives the argument `(q, s)`, as
    /// rows W1 and A1 give them: `p` and `q` are both live or both Q0, and if
    /// `p` is Q2 the data flag of `s` is true. A dead term has the data flag
    /// false, and it comes only with `q` Q0, which the first check already
    /// refuses for a Q2 lambda.
    function _admits(uint8 p, uint8 q, bytes32 s) private pure returns (bool) {
        if ((p != 0) != (q != 0)) return false;
        if (p == 2 && !Values.isData(s)) return false;
        return true;
    }

    /// `fld(r, q)` (`Quan.fld`): Q0 for `r` Q0, `q` for `r` Q1, Q2 for `r` Q2.
    function _fld(uint8 r, uint8 q) private pure returns (uint8) {
        return r == 1 ? q : r;
    }

    /// The pushes of rows W2 and A2: Give(q, b), then Give(fld(r, q), a) on
    /// the top.
    function _pushFields(Machine memory m, uint8 q, uint8 r, bytes32 a, bytes32 b) private {
        Frames.pushGive(m, q, b);
        Frames.pushGive(m, _fld(r, q), a);
    }

    // ---- section 7: lazy values open ----

    /// The parts of `s` as a pair, with a lazy value first expanded (section
    /// 7). `ok` is false when `s`, after the expansion, is not a pair.
    function _open(Machine memory m, Ctx memory c, bytes32 s) private returns (bool ok, uint8 r, bytes32 a, bytes32 b) {
        uint8 k = Values.kind(s);
        if (k == Values.LAZY_NAT) s = _expandNat(m, Values.lazyOf(m.sp, s));
        else if (k == Values.LAZY_LIST) s = _expandList(m, c, Values.lazyOf(m.sp, s));
        else if (k != Values.PAIR) return (false, 0, 0, 0);
        r = Values.pairQ(s);
        (a, b) = Values.pairOf(m.sp, s);
        ok = true;
    }

    /// The expansion of `lazy number(x)` (section 7):
    /// `pair(Q1, label(zero), label(U), true)` for `x` 0, and
    /// `pair(Q1, label(succ), pair(Q1, lazy number(x - 1), label(U), true), true)`
    /// otherwise. It makes at most two pairs, one lazy number and two labels.
    function _expandNat(Machine memory m, uint256 x) private returns (bytes32) {
        uint256 sp = m.sp;
        bytes32 unit = Values.label(sp, U);
        if (x == 0) return Values.pair(sp, 1, Values.label(sp, _runLabel(m, ZERO)), unit);
        bytes32 rest = Values.pair(sp, 1, Values.lazyNat(sp, x - 1), unit);
        return Values.pair(sp, 1, Values.label(sp, _runLabel(m, SUCC)), rest);
    }

    /// The expansion of `lazy list(i)` (section 7). For `i` equal to the
    /// number of parts `n`: `pair(Q1, label(end), label(U), true)`. For `i`
    /// less than `n`: `pair(Q1, label(cell), pair(Q1, P, pair(Q1,
    /// lazy list(i + 1), label(U), true), true), true)`, where `P` is the
    /// record of part `i` (`_record`). That is 10 pairs and one lazy list,
    /// with the labels in them (section 9). A lazy list is made only with an
    /// index from 0 to `n`, so `i` is never more than `n`.
    function _expandList(Machine memory m, Ctx memory c, uint256 i) private returns (bytes32) {
        uint256 sp = m.sp;
        bytes32 unit = Values.label(sp, U);
        if (i >= Runs.count(m)) return Values.pair(sp, 1, Values.label(sp, _runLabel(m, END)), unit);
        bytes32 rec = _record(m, c, i, unit);
        bytes32 tail = Values.pair(sp, 1, Values.lazyList(sp, i + 1), unit);
        tail = Values.pair(sp, 1, rec, tail);
        return Values.pair(sp, 1, Values.label(sp, _runLabel(m, CELL)), tail);
    }

    /// The record `P` of part `i`, with its three label hashes `x`, `y`, `z`
    /// (section 7): `pair(Q1, label(record), pair(Q1, F(x), pair(Q1, F(y),
    /// pair(Q1, F(z), label(U), true), true), true), true)`, where `F(h)` is
    /// `pair(Q1, label(h), label(U), true)`. That is 7 pairs.
    function _record(Machine memory m, Ctx memory c, uint256 i, bytes32 unit) private returns (bytes32 p) {
        (bytes32 x, bytes32 y, bytes32 z) = _part(c, i);
        p = _field(m.sp, z, unit, unit);
        p = _field(m.sp, y, unit, p);
        p = _field(m.sp, x, unit, p);
        p = Values.pair(m.sp, 1, Values.label(m.sp, _runLabel(m, RECORD)), p);
    }

    /// `pair(Q1, F(h), rest, true)`, where `F(h) = pair(Q1, label(h),
    /// label(U), true)` is a constructor with no fields. Two pairs.
    function _field(uint256 sp, bytes32 h, bytes32 unit, bytes32 rest) private returns (bytes32) {
        bytes32 f = Values.pair(sp, 1, Values.label(sp, h), unit);
        return Values.pair(sp, 1, f, rest);
    }

    /// The run label at offset `i` from `Runs.LABELS`.
    function _runLabel(Machine memory m, uint256 i) private view returns (bytes32) {
        return Slots.load(m.tr, m.base + Runs.LABELS + i);
    }

    /// The three label hashes of part `i`: from the call's data for
    /// `evaluate`, or from the owner's `partLabels(i)` for `run`. The call to
    /// `partLabels` is a static call (the function is a view); a revert, or an
    /// answer shorter than three words, reverts the whole `run`.
    function _part(Ctx memory c, uint256 i) private view returns (bytes32 x, bytes32 y, bytes32 z) {
        if (c.fromCalldata) {
            uint256 at = c.parts + PART_SIZE * i;
            assembly ("memory-safe") {
                x := calldataload(at)
                y := calldataload(add(at, 32))
                z := calldataload(add(at, 64))
            }
        } else {
            (x, y, z) = IFormPartSource(c.owner).partLabels(i);
        }
    }

    // ---- memory ----

    function _freeMemory() private pure returns (uint256 p) {
        assembly ("memory-safe") {
            p := mload(0x40)
        }
    }

    /// Sets the free memory pointer to `p`: back to a value that
    /// `_freeMemory` read before the step, or, with an arena, to the arena's
    /// top or the top plus `Arena.RESERVE`. Nothing that a step put above `p`
    /// outside the arena is read again. Not marked memory-safe, since `p` can
    /// be below the pointer's value, and a block so marked may only leave the
    /// pointer as it was or raise it.
    function _setFreeMemory(uint256 p) private pure {
        assembly {
            mstore(0x40, p)
        }
    }
}
