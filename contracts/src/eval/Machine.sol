// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.38;

import {IFormEvaluator} from "../IFormEvaluator.sol";
import {Slots} from "./Slots.sol";
import {Values} from "./Values.sol";
import {Env} from "./Env.sol";

// The size in bytes of a frame in the arena of a `run` call (`Arena`): three
// words, the frame's word 0, its word 1, and the memory address of the frame
// below it in the arena (0 when the frame below is in its slots, or there
// is none).
uint256 constant ARENA_FRAME_SIZE = 0x60;
// The offset in bytes of the address of the frame below, in a frame of the
// arena: its third word.
uint256 constant ARENA_FRAME_BELOW = 0x40;

/// The state of a run while a call works on it, in memory: the mode and the
/// stack's depth of `MACHINE.md` section 5.1, and where the run is kept.
/// `Runs.open` reads it from the run's slots and `Runs.save` writes it back.
/// Without an arena (`begin`, `evaluate`), the frames stay in their slots and
/// `Frames` reads and writes them at once. With an arena (`run`), the frames
/// that the call pushes are in the arena until the flush (`Arena.flush`)
/// writes them to their slots.
struct Machine {
    bool tr; // false: the run is in storage; true: in transient storage
    uint256 base; // the run's base slot `B` (`Slots`, part 1)
    uint256 frames; // the slot `F` of frame 0 (`Slots`, part 2)
    uint8 status; // a code of `IFormEvaluator.RunStatus`
    uint8 mode; // `Runs.EVAL`, `RETURN`, `WALK` or `DONE`
    uint256 t; // the node pointer of `Eval(t, e)` and `Walk(t, e, j)`; 0 otherwise
    bytes32 r; // `e` of `Eval` and `Walk`; `v` of `Return(v)`; the result of `Done`
    uint256 j; // the length of the spine in the mode `Walk`; 0 otherwise
    uint256 depth; // the number of frames on the stack
    uint256 steps; // the steps done so far
    // Where a step keeps the nodes and frames it makes (`Values`, the
    // spaces): `STORAGE` or `TRANSIENT` as `tr` says, or the address of the
    // header of an arena in memory (`Arena`).
    uint256 sp;
    // With an arena: the frames 0 to `low - 1` are in their slots and have
    // not changed in this call; the frames `low` to `depth - 1` are in the
    // arena, a list linked from the top frame at address `ftop` down to the
    // frame at `low`, whose address of the frame below is 0. So the list
    // holds exactly `depth - low` frames, and `ftop` is 0 when it is empty.
    // `Runs.open` and every flush set `low` to `depth` and `ftop` to 0.
    // Without an arena, `low` and `ftop` are not used.
    uint256 low;
    uint256 ftop;
}

/// @title A run's slots: open, start, seal, save, and the modes
/// @notice The layout of a run is part 1 of `Slots`:
///
/// | Slot     | Field (constant)  | Content                                      |
/// | -------- | ----------------- | -------------------------------------------- |
/// | `B + 0`  | `HEAD`            | status (bits 0 to 7), mode (bits 8 to 15),   |
/// |          |                   | node pointer `t` (bits 16 to 207)            |
/// | `B + 1`  | `REF`             | `Machine.r`                                  |
/// | `B + 2`  | `SPINE`           | `Machine.j`                                  |
/// | `B + 3`  | `DEPTH`           | `Machine.depth`                              |
/// | `B + 4`  | `STEPS`           | `Machine.steps`                              |
/// | `B + 5`  | `COUNT`           | the number of parts                          |
/// | `B + 6`  | `ENTRY`           | the entry key                                |
/// | `B + 7`  | `ARGUMENT`        | the argument                                 |
/// | `B + 8`  | `LABELS` to `+ 4` | `cell`, `end`, `record`, `zero`, `succ`      |
///
/// The status is `NONE` (0) for a run that was never begun: all its slots
/// read 0. `start` writes every slot of a run, zeros included, so a run in
/// transient storage never reads a word that an earlier run of the same
/// transaction left there.
library Runs {
    uint8 internal constant NONE = 0;
    uint8 internal constant BEGUN = 1;
    uint8 internal constant RUNNING = 2;
    uint8 internal constant VALUE = 3;
    uint8 internal constant STUCK = 4;

    uint8 internal constant EVAL = 1;
    uint8 internal constant RETURN = 2;
    uint8 internal constant WALK = 3;
    uint8 internal constant DONE = 4;

    uint256 internal constant HEAD = 0;
    uint256 internal constant REF = 1;
    uint256 internal constant SPINE = 2;
    uint256 internal constant DEPTH = 3;
    uint256 internal constant STEPS = 4;
    uint256 internal constant COUNT = 5;
    uint256 internal constant ENTRY = 6;
    uint256 internal constant ARGUMENT = 7;
    uint256 internal constant LABELS = 8;

    uint256 private constant PTR_BITS = (1 << 192) - 1;

    /// The status of the run at `base`, with one read.
    function statusAt(bool tr, uint256 base) internal view returns (uint8) {
        return uint8(uint256(Slots.load(tr, base + HEAD)));
    }

    /// Reads the run at `base` into memory.
    function open(bool tr, uint256 base) internal view returns (Machine memory m) {
        uint256 h = uint256(Slots.load(tr, base + HEAD));
        m.tr = tr;
        m.sp = tr ? Values.TRANSIENT : Values.STORAGE;
        m.base = base;
        m.frames = Slots.frameBase(base);
        m.status = uint8(h);
        m.mode = uint8(h >> 8);
        m.t = (h >> 16) & PTR_BITS;
        m.r = Slots.load(tr, base + REF);
        m.j = uint256(Slots.load(tr, base + SPINE));
        m.depth = uint256(Slots.load(tr, base + DEPTH));
        m.steps = uint256(Slots.load(tr, base + STEPS));
        m.low = m.depth;
    }

    /// Writes the mode, the depth, the steps and the status of `m` back to
    /// the run's slots. With an arena, `Arena.flush` must run first: it
    /// writes the frames of the arena, and it replaces `m.r`, when it is a
    /// reference, by a stored reference, so that no memory reference is
    /// written to storage. (In the mode `Done`, `m.r` is the result, a label
    /// hash or 0, and not a reference.)
    function save(Machine memory m) internal {
        uint256 h = uint256(m.status) | (uint256(m.mode) << 8) | ((m.t & PTR_BITS) << 16);
        Slots.save(m.tr, m.base + HEAD, bytes32(h));
        Slots.save(m.tr, m.base + REF, m.r);
        Slots.save(m.tr, m.base + SPINE, bytes32(m.j));
        Slots.save(m.tr, m.base + DEPTH, bytes32(m.depth));
        Slots.save(m.tr, m.base + STEPS, bytes32(m.steps));
    }

    /// Writes a new run at `m.base` in the state Begun, with the initial
    /// state of `MACHINE.md` section 5.4: the mode `Walk(root, [], [])`
    /// with an empty spine, the stack `Give(Q1, lazy number(argument))` at
    /// the top and `Give(Q1, lazy list(0))` below it, the step count 0, and
    /// the number of parts 0. `root` is the node pointer of the root of the
    /// entry member's body. `m.tr` and `m.base` must be set (`open`).
    function start(
        Machine memory m,
        uint256 root,
        bytes32 entryKey,
        uint256 argument,
        IFormEvaluator.RunLabels memory l
    ) internal {
        m.frames = Slots.frameBase(m.base);
        m.status = BEGUN;
        m.mode = WALK;
        m.t = root;
        m.r = Env.EMPTY;
        m.j = 0;
        m.depth = 0;
        m.steps = 0;
        Frames.pushGive(m, 1, Values.lazyList(m.tr, 0));
        Frames.pushGive(m, 1, Values.lazyNat(m.tr, argument));
        save(m);
        Slots.save(m.tr, m.base + COUNT, bytes32(0));
        Slots.save(m.tr, m.base + ENTRY, entryKey);
        Slots.save(m.tr, m.base + ARGUMENT, bytes32(argument));
        Slots.save(m.tr, m.base + LABELS, l.cell);
        Slots.save(m.tr, m.base + LABELS + 1, l.end);
        Slots.save(m.tr, m.base + LABELS + 2, l.record);
        Slots.save(m.tr, m.base + LABELS + 3, l.zero);
        Slots.save(m.tr, m.base + LABELS + 4, l.succ);
    }

    /// Fixes the number of parts `n` of the run at `base` and makes it Running.
    /// The mode and the stack do not change.
    function seal(bool tr, uint256 base, uint256 n) internal {
        uint256 h = uint256(Slots.load(tr, base + HEAD));
        h = (h & ~uint256(0xff)) | RUNNING;
        Slots.save(tr, base + HEAD, bytes32(h));
        Slots.save(tr, base + COUNT, bytes32(n));
    }

    /// The number of parts of the run.
    function count(Machine memory m) internal view returns (uint256) {
        return uint256(Slots.load(m.tr, m.base + COUNT));
    }

    /// The run labels of the run.
    function labels(Machine memory m) internal view returns (IFormEvaluator.RunLabels memory l) {
        uint256 s = m.base + LABELS;
        l.cell = Slots.load(m.tr, s);
        l.end = Slots.load(m.tr, s + 1);
        l.record = Slots.load(m.tr, s + 2);
        l.zero = Slots.load(m.tr, s + 3);
        l.succ = Slots.load(m.tr, s + 4);
    }

    /// The `RunState` view of the run at `base`. For a run that was never
    /// begun, every field is 0 (status None). `result` is 0 unless the
    /// status is Value.
    function state(bool tr, uint256 base) internal view returns (IFormEvaluator.RunState memory st) {
        Machine memory m = open(tr, base);
        st.status = IFormEvaluator.RunStatus(m.status);
        st.entryKey = Slots.load(tr, base + ENTRY);
        st.argument = uint256(Slots.load(tr, base + ARGUMENT));
        st.labels = labels(m);
        st.count = count(m);
        st.steps = m.steps;
        if (m.status == VALUE) st.result = m.r;
    }

    // ---- the modes of `MACHINE.md` section 5.1 ----

    /// The mode becomes `Eval(t, e)`.
    function toEval(Machine memory m, uint256 t, bytes32 e) internal pure {
        m.mode = EVAL;
        m.t = t;
        m.r = e;
        m.j = 0;
    }

    /// The mode becomes `Return(v)`.
    function toReturn(Machine memory m, bytes32 v) internal pure {
        m.mode = RETURN;
        m.t = 0;
        m.r = v;
        m.j = 0;
    }

    /// The mode becomes `Walk(t, e, S)`, where `S` is the top `j` frames.
    function toWalk(Machine memory m, uint256 t, bytes32 e, uint256 j) internal pure {
        m.mode = WALK;
        m.t = t;
        m.r = e;
        m.j = j;
    }

    /// The mode becomes `Done(Value, result)`.
    function toValue(Machine memory m, bytes32 result) internal pure {
        m.mode = DONE;
        m.status = VALUE;
        m.t = 0;
        m.r = result;
        m.j = 0;
    }

    /// The mode becomes `Done(Stuck, 0)`.
    function toStuck(Machine memory m) internal pure {
        m.mode = DONE;
        m.status = STUCK;
        m.t = 0;
        m.r = 0;
        m.j = 0;
    }
}

/// @title The frames of a run's stack, and the spine of a walk
/// @notice `MACHINE.md` section 5.1 defines the frames. The stack is part 2
/// of `Slots`: frame `i` (0 at the bottom) is the words at `F + 2i` and
/// `F + 2i + 1`, and `Machine.depth` frames are on it. The top frame is frame
/// `depth - 1`.
///
/// The two words of a frame:
///
/// - Word 0: bits 248 to 255 the kind (the constants `ARG` to `MINB`), bits
///   240 to 247 the quantity `q` (0, 1 or 2; 0 for kinds without one), bits
///   0 to 191 the node pointer of the stored node (0 for kinds without one).
/// - Word 1: the reference: an environment, a value or a slot.
///
/// | Frame          | Kind   | `q` | Node pointer | Word 1          |
/// | -------------- | ------ | --- | ------------ | --------------- |
/// | `Arg(q, x, e)` | `ARG`  | q   | `x`          | the environment `e` |
/// | `Fun(q, f)`    | `FUN`  | q   | 0            | the value `f`   |
/// | `Give(q, s)`   | `GIVE` | q   | 0            | the slot `s`    |
/// | `TupA(q, b, e)`| `TUPA` | q   | `b`          | the environment `e` |
/// | `TupB(q, s)`   | `TUPB` | q   | 0            | the slot `s`    |
/// | `LetV(q, f, e)`| `LETV` | q   | `f`          | the environment `e` |
/// | `RwtE(f, e)`   | `RWTE` | 0   | `f`          | the environment `e` |
/// | `MinA(b, e)`   | `MINA` | 0   | `b`          | the environment `e` |
/// | `MinB(a)`      | `MINB` | 0   | 0            | the value `a`   |
///
/// The spine of the mode `Walk(t, e, j)` is the top `j` frames, each a
/// `Give` frame; the first pair of the spine is the top frame. `push` always
/// writes both words, word 1 too when it is 0 (an empty environment), so a
/// frame never reads a word that an earlier frame at the same slot left.
///
/// Word 0 never holds a reference; word 1 is always a reference or 0. So the
/// references that the stack holds are exactly the words 1 of its frames,
/// which the flush takes as roots (`Arena`).
///
/// With an arena (`Machine.sp` above `Values.TRANSIENT`), the frames that a
/// call pushes are kept in the arena (`ARENA_FRAME_SIZE` bytes each) and
/// linked from the top (`Machine.low` and `Machine.ftop`). The top frame is
/// the frame at `ftop` while the arena holds one, and otherwise the frame at
/// slot `depth - 1`. A pop of a frame of the arena moves `ftop` to the frame
/// below and leaves the frame's memory behind (memory is freed only by a
/// flush); a pop when the arena holds no frame lowers `low` with the depth.
/// The flush writes the frames `low` to `depth - 1` to their slots, in the
/// layout above.
library Frames {
    uint8 internal constant ARG = 1;
    uint8 internal constant FUN = 2;
    uint8 internal constant GIVE = 3;
    uint8 internal constant TUPA = 4;
    uint8 internal constant TUPB = 5;
    uint8 internal constant LETV = 6;
    uint8 internal constant RWTE = 7;
    uint8 internal constant MINA = 8;
    uint8 internal constant MINB = 9;

    uint256 private constant PTR_BITS = (1 << 192) - 1;

    /// Word 0 of a frame.
    function head(uint8 kind_, uint8 q, uint256 node) internal pure returns (bytes32) {
        return bytes32((uint256(kind_) << 248) | (uint256(q) << 240) | (node & PTR_BITS));
    }

    /// The kind of a frame, from its word 0.
    function kindOf(bytes32 w0) internal pure returns (uint8) {
        return uint8(uint256(w0) >> 248);
    }

    /// The quantity `q` of a frame, from its word 0.
    function qOf(bytes32 w0) internal pure returns (uint8) {
        return uint8(uint256(w0) >> 240);
    }

    /// The node pointer of a frame, from its word 0.
    function nodeOf(bytes32 w0) internal pure returns (uint256) {
        return uint256(w0) & PTR_BITS;
    }

    /// Puts a frame on the top of the stack: in its slots, or, with an
    /// arena, as the next `ARENA_FRAME_SIZE` bytes of the arena, linked to
    /// the frame below.
    function push(Machine memory m, bytes32 w0, bytes32 w1) internal {
        uint256 sp = m.sp;
        if (sp > Values.TRANSIENT) {
            uint256 below = m.ftop;
            uint256 p;
            assembly ("memory-safe") {
                p := mload(sp)
                mstore(p, w0)
                mstore(add(p, 0x20), w1)
                mstore(add(p, ARENA_FRAME_BELOW), below)
                mstore(sp, add(p, ARENA_FRAME_SIZE))
            }
            m.ftop = p;
        } else {
            uint256 s = m.frames + 2 * m.depth;
            Slots.save(m.tr, s, w0);
            Slots.save(m.tr, s + 1, w1);
        }
        // Unchecked: the depth is at most `2 + 2 * steps`. `Runs.start`
        // makes it 2 with the step count 0, every step adds 1 to the step
        // count (`Step.one`) and pushes at most two frames (rows W2 and A2,
        // `Arena.STEP_FRAMES`), and only this contract writes the depth and
        // the step count (`Runs.save`). Each step costs gas, so the step
        // count stays far below 2^254 and the sum cannot wrap.
        unchecked {
            m.depth += 1;
        }
    }

    /// Removes the frame at the top of the stack. The stack must not be
    /// empty. With an arena: a frame of the arena's list is left behind; a
    /// frame in its slots (the arena's list is empty) lowers `low`.
    ///
    /// Unchecked, the three subtractions: the depth is 1 or more at every
    /// pop. In the first branch `depth > low`, so `depth` is 1 or more. For
    /// the other two this rests on the callers in `Step`: rows R1 to R9 pop
    /// only after row R0 has taken the case of depth 0 (`_return`), and rows
    /// W1, W2 and W3 pop only with a spine of length `j` of 1 or more
    /// (`_walk` takes `j` 0 as row W5), and `j` is at most the depth. Every
    /// change of mode keeps `j <= depth`: `Runs.start` has `j` 0, the modes
    /// `Eval`, `Return` and `Done` have `j` 0, row E2 starts a walk with `j`
    /// 0, case A4 pushes one frame and sets `j` to 1, row W6 pushes one
    /// frame and adds 1 to `j`, row W2 pops one frame, pushes two and adds 1
    /// to `j`, rows W1 and W3 with a match pop one frame and take 1 from `j`,
    /// and row W3 without a match changes neither. Only this contract writes
    /// `j` and the depth (`Runs.save`).
    function pop(Machine memory m) internal pure {
        unchecked {
            if (m.sp > Values.TRANSIENT) {
                if (m.depth > m.low) {
                    uint256 p = m.ftop;
                    uint256 below;
                    assembly ("memory-safe") {
                        below := mload(add(p, ARENA_FRAME_BELOW))
                    }
                    m.ftop = below;
                    m.depth -= 1;
                } else {
                    m.depth -= 1;
                    m.low = m.depth;
                }
            } else {
                m.depth -= 1;
            }
        }
    }

    /// The two words of the frame at the top of the stack. The stack must
    /// not be empty.
    function top(Machine memory m) internal view returns (bytes32 w0, bytes32 w1) {
        if (m.sp > Values.TRANSIENT && m.depth > m.low) {
            uint256 p = m.ftop;
            assembly ("memory-safe") {
                w0 := mload(p)
                w1 := mload(add(p, 0x20))
            }
        } else {
            uint256 s = m.frames + 2 * (m.depth - 1);
            w0 = Slots.load(m.tr, s);
            w1 = Slots.load(m.tr, s + 1);
        }
    }

    /// The first pair `(q, s)` of the spine of a walk: the `Give` frame at
    /// the top. The spine must not be empty (`m.j` is 1 or more).
    function spineTop(Machine memory m) internal view returns (uint8 q, bytes32 s) {
        bytes32 w0;
        (w0, s) = top(m);
        q = qOf(w0);
    }

    function pushArg(Machine memory m, uint8 q, uint256 x, bytes32 e) internal {
        push(m, head(ARG, q, x), e);
    }

    function pushFun(Machine memory m, uint8 q, bytes32 f) internal {
        push(m, head(FUN, q, 0), f);
    }

    function pushGive(Machine memory m, uint8 q, bytes32 s) internal {
        push(m, head(GIVE, q, 0), s);
    }

    function pushTupA(Machine memory m, uint8 q, uint256 b, bytes32 e) internal {
        push(m, head(TUPA, q, b), e);
    }

    function pushTupB(Machine memory m, uint8 q, bytes32 s) internal {
        push(m, head(TUPB, q, 0), s);
    }

    function pushLetV(Machine memory m, uint8 q, uint256 f, bytes32 e) internal {
        push(m, head(LETV, q, f), e);
    }

    function pushRwtE(Machine memory m, uint256 f, bytes32 e) internal {
        push(m, head(RWTE, 0, f), e);
    }

    function pushMinA(Machine memory m, uint256 b, bytes32 e) internal {
        push(m, head(MINA, 0, b), e);
    }

    function pushMinB(Machine memory m, bytes32 a) internal {
        push(m, head(MINB, 0, 0), a);
    }
}
