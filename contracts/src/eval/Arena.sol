// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.38;

import {Slots} from "./Slots.sol";
import {Values, ARENA_NODE_SIZE, ARENA_NODE_STORED} from "./Values.sol";
import {Machine, Runs, ARENA_FRAME_SIZE, ARENA_FRAME_BELOW} from "./Machine.sol";

/// @title The arena of a `run` call: nodes and frames in memory, and the flush
/// @notice A call of `run` keeps the nodes and the frames that its steps make
/// in an arena in the call's memory, and writes to storage only those that
/// the saved state reaches (the flush). The storage layout is that of
/// `Slots`, unchanged: a node that the flush writes has the reference and
/// the slot that `Values.put` with `tr` false gives it, and a frame has the
/// slot `F + 2i` that `Frames.push` without an arena gives it. A node that
/// no state reaches when the call ends is never written.
///
/// The arena. Its header is one word at memory address `sp` (`Machine.sp`):
/// the address of the arena's first free byte. The arena starts at
/// `sp + HEADER` and is filled upward, with no freeing until a flush, which
/// empties it:
///
/// - a node (`Values.put`): `ARENA_NODE_SIZE` bytes, the words `w0`, `w1`,
///   `w2` and the stored reference that the flush gives it (0 before);
/// - a frame (`Frames.push`): `ARENA_FRAME_SIZE` bytes, its word 0, its
///   word 1 and the address of the frame below it in the arena (0 for none).
///
/// `run` opens the arena after `Runs.open`, so the `Machine` and the `Ctx`
/// of the call are below it, and nothing that a step or the flush writes
/// above the arena can reach them.
///
/// Memory references (`Values`, "Memory references"). A memory reference
/// has bit 247 set, keeps the meta bits of the node's stored reference (the
/// kind, the data flag, the quantity, the length of a cell), and holds the
/// node's address in its low 32 bits. Every test of a row that reads only a
/// reference reads the meta bits, and every read of a word goes through
/// `Values.word` or `Values.words01`, which read memory or storage as the
/// tag says. So a step does the same with a node in the arena as with the
/// same node in storage, with one condition: no step may decide anything by
/// comparing two references, since one node can have a memory reference and
/// a stored reference, and two equal nodes made in one call have two memory
/// references.
///
/// No step compares two references. The tests of the rows (`Step`) are of
/// four sorts. (1) The kind, the data flag, the quantity of a pair or the
/// length of an environment, all in the meta bits (rows R6, R7, A1, A3, A5,
/// W1, W3, W6, E1 and the expansion of section 7). (2) A label hash, which
/// is word 0 of a label node and is read by `Values.labelOf` from memory or
/// storage, compared with a hash that is not a reference: the hash of a
/// label of a stored group (case A3, row W3), the constants H0, H1 and H2
/// (row R9), and `U` (the end of a run, section 8). Equal labels give equal
/// hashes in either form. (3) Lengths and the constants 0 and `JUMP_EMPTY`
/// in `Env`. (4) One comparison of two references, `jump != e` in
/// `Env.push`, which is decided by the lengths that both forms carry (see
/// there). A change to `Step` or `Env` that compares two references to test
/// whether two nodes are equal must compare their stored references instead.
///
/// What the state of a run is. Between two steps, a step can reach a node
/// only through the `Machine` (its reference `m.r`) or through word 1 of a
/// frame: no other field of the `Machine` or of the `Ctx` holds a reference,
/// and word 0 of a frame never does (`Frames`). The frames `0` to `low - 1`
/// are in their slots, unchanged in this call since the last flush or the
/// call's start, and reach only stored nodes, because a stored node reaches
/// only stored nodes (the flush writes children before parents). So the
/// roots below are the whole of what a later step can reach in the arena.
///
/// The flush starts from these roots: the reference of the mode (the
/// environment of `Eval` and `Walk`, the value of `Return`) and word 1 of
/// each frame in the arena (`low` to `depth - 1`). It walks the memory nodes
/// that the roots reach, children first, with an explicit stack (no function
/// calls itself). For each node it replaces each child that is a memory
/// reference by the child's stored reference, computes the node's stored
/// reference as `Values.make` does, writes each non-zero word that its slot
/// does not hold yet, and keeps the stored reference in the node's fourth
/// word, so that a node reached twice is hashed and written once. Then it
/// writes each frame of the arena to its slot, with word 1 replaced by its
/// stored reference, and replaces the mode's reference. Every memory
/// reference that the state reaches is replaced, and the flush writes every
/// node before any reference to it is written, so after a flush every word
/// that the saved state reaches in storage is a stored reference whose node
/// is whole in storage. A finished run (`Done`) writes nothing: its
/// reference is the result (a label hash or 0), and no step reads its
/// frames again.
///
/// Order. In `run`, `flush` runs after the steps and before `Runs.save`,
/// which writes `m.r`; saved before the flush, `m.r` could be a memory
/// reference. A call that runs out of gas or reverts undoes its flushes with
/// its steps, so the run is as it was before the call.
///
/// Nothing passes from one call to the next except storage: memory belongs
/// to one call, and the arena uses no transient storage. So a later call, in
/// the same transaction or another, from any sender, and of the same run or
/// of another, finds what the saved state reaches in storage. Runs share the
/// node graph: a node is written only at the slot its content gives and with
/// its content, so the order of two runs' calls changes which call writes a
/// shared node first, never a word of either run's state.
///
/// The mid-call flush. After a step that leaves the arena at `LIMIT` bytes
/// or more, if the call has steps left, `Step.many` flushes (as above, with
/// the head kept in the `Machine`) and the steps go on in the same call with
/// the arena empty. So a call still does exactly the smaller of its limit and
/// the steps left (`MACHINE.md` section 10), and no step, result or step
/// count changes; only the time at which nodes are written does.
///
/// The memory of one call. At the start of each step the arena holds less
/// than `LIMIT` bytes, and a step adds at most `RESERVE` bytes, so the arena
/// holds less than `LIMIT + RESERVE` bytes. Above it are: during a step, the
/// step's own memory, which starts `RESERVE` bytes above the arena's top at
/// the step's start and is the same as without an arena; during a flush,
/// `HASH_BUFFER` bytes and the walk's stack of 32 bytes an entry. In one walk
/// a node pushes its children (at most three) once, since when it is next on
/// top they are written, and a written node is never pushed; so for `n`
/// memory nodes the stack holds at most `1 + 3n` entries. Each node takes
/// `ARENA_NODE_SIZE` (128) bytes of the arena, so the stack takes at most
/// 32 bytes plus three quarters of the arena's bytes.
///
/// The writes of a flush. A flush writes a node of the arena, which a step
/// of the call made, and a frame of the arena, which a step pushed. An
/// evaluator that wrote each node and each frame when it was made would
/// write the same words at the same slots in the same call. So the storage
/// that a flush writes is part of what the steps since the last flush would
/// have written that way, and no more.
library Arena {
    /// The size in bytes of the arena at or above which a step that leaves
    /// steps in the call is followed by a mid-call flush: 512 KiB, 16,384
    /// words. The price of `w` words of memory is `3w + w^2 / 512` gas, so
    /// an arena of `LIMIT` bytes costs `3 * 16,384 + 16,384^2 / 512 =
    /// 573,440` gas of memory. A flush writes what the state reaches at that
    /// moment, often nodes that later steps would have left behind, so this
    /// is a cap on the memory of a long call and not a frequent flush. It is
    /// a setting of this contract and not a limit of the machine: it changes
    /// no step, no result and no answer of any call.
    uint256 internal constant LIMIT = 524288;

    /// The most nodes that one step makes: the opening of the list at an
    /// index below the number of parts (`MACHINE.md` section 7, `Step`'s
    /// `_expandList`): the record of the part (seven pairs and four labels:
    /// `record` and the three part labels), the pair of the lazy list of the
    /// next index (one pair and the lazy list), the pair of the record and
    /// that rest, and the cell constructor (one pair and the label `cell`),
    /// with the label `U` made once: 10 pairs, 6 labels and one lazy list.
    /// No other step makes more: the expansion of a lazy number makes at most
    /// 5 nodes, that of the list at its end 3, and a row makes at most 2
    /// nodes of its own (row E4, or row R1 with Q0 followed by case A1). The
    /// end of a run (section 8) may open the list too, and pushes no frame.
    uint256 internal constant STEP_NODES = 17;
    /// The most frames that one step pushes: rows W2 and A2 push two, and no
    /// row pushes more (`Step`, section 9 of `MACHINE.md`). A pop frees no
    /// memory of the arena, so a step that pops and pushes counts its pushes.
    uint256 internal constant STEP_FRAMES = 2;
    /// The memory kept free above the arena for the nodes and frames of one
    /// step: `17 * 128 + 2 * 96 = 2,368` bytes. The step's own memory goes
    /// above it. A step that passed it would revert every time (`Step`), and
    /// its run could not go on, so a change of `MACHINE.md` that makes a step
    /// make more nodes or push more frames must raise `STEP_NODES` or
    /// `STEP_FRAMES`.
    uint256 internal constant RESERVE = STEP_NODES * ARENA_NODE_SIZE + STEP_FRAMES * ARENA_FRAME_SIZE;

    /// The header of the arena: one word, the address of its first free byte.
    uint256 private constant HEADER = 0x20;
    /// The memory for the four words that `_writeNode` hashes.
    uint256 private constant HASH_BUFFER = 0x80;
    uint256 private constant HASH_BITS = (1 << 208) - 1;
    /// The meta bits of a reference without the memory tag: bits 208 to 255
    /// with bit 247 cleared, as `Values.meta` gives them.
    uint256 private constant META_BITS = ~uint256((1 << 208) - 1) & ~uint256(1 << 247);

    /// Opens an empty arena at the free memory of the call and sets `m.sp`,
    /// `m.low` and `m.ftop` for it. `m` must be in memory below the free
    /// memory pointer.
    function open(Machine memory m) internal pure {
        uint256 sp;
        assembly ("memory-safe") {
            sp := mload(0x40)
            mstore(sp, add(sp, HEADER))
            mstore(0x40, add(sp, HEADER))
        }
        m.sp = sp;
        m.low = m.depth;
        m.ftop = 0;
    }

    /// The address of the arena's first free byte.
    function top(uint256 sp) internal pure returns (uint256 t) {
        assembly ("memory-safe") {
            t := mload(sp)
        }
    }

    /// The address at which the arena's first free byte is when the arena
    /// holds `LIMIT` bytes: the arena holds `LIMIT` bytes or more exactly when
    /// `top(sp)` is at this address or above, since the arena starts at
    /// `sp + HEADER` and `top(sp)` is never below it.
    function fullAt(uint256 sp) internal pure returns (uint256) {
        return sp + HEADER + LIMIT;
    }

    /// Writes the nodes and frames of the arena that the saved state reaches
    /// to storage, replaces the mode's reference by its stored reference, and
    /// empties the arena; for a finished run (`Done`) it writes nothing. The
    /// free memory pointer is left at the arena's start. `Runs.save` then
    /// writes the head of the run.
    function flush(Machine memory m) internal {
        uint256 sp = m.sp;
        // The buffer for hashing and the walk's stack are above the arena;
        // nothing below allocates memory. The caller sets the free memory
        // pointer to the arena's top before a flush (`Step.many`), so both
        // are memory at or above the free memory pointer.
        uint256 buf = top(sp);
        uint256 stack = buf + HASH_BUFFER;
        uint256 i = m.low;
        if (m.mode != Runs.DONE) {
            m.r = _persist(m.r, buf, stack);
            i = m.depth;
        }
        // The frames `low` to `depth - 1`, from the top of the arena's list.
        uint256 p = m.ftop;
        uint256 f = m.frames;
        while (i > m.low) {
            i -= 1;
            bytes32 w0;
            bytes32 w1;
            uint256 below;
            assembly ("memory-safe") {
                w0 := mload(p)
                w1 := mload(add(p, 0x20))
                below := mload(add(p, ARENA_FRAME_BELOW))
            }
            w1 = _persist(w1, buf, stack);
            uint256 s = f + 2 * i;
            assembly ("memory-safe") {
                sstore(s, w0)
                sstore(add(s, 1), w1)
            }
            p = below;
        }
        m.low = m.depth;
        m.ftop = 0;
        // The arena is empty: nothing above its start is read again.
        assembly ("memory-safe") {
            mstore(sp, add(sp, HEADER))
        }
        // The free memory pointer goes down to the arena's start. Not marked
        // memory-safe: a block so marked may only leave the pointer as it was
        // or raise it.
        assembly {
            mstore(0x40, add(sp, HEADER))
        }
    }

    /// The stored reference of `ref`, writing the memory nodes it reaches
    /// that are not written yet. A reference without the memory tag (a
    /// stored reference, `Values.PROOF_REF`, 0 for the empty environment) is
    /// its own stored reference.
    function _persist(bytes32 ref, uint256 buf, uint256 stack) private returns (bytes32 out) {
        if (uint256(ref) & Values.MEM == 0) return ref;
        uint256 rp = uint256(ref) & Values.ADDR;
        assembly ("memory-safe") {
            out := mload(add(rp, ARENA_NODE_STORED))
        }
        if (out != 0) return out;
        // The stack holds memory references: `sz` entries from `stack`.
        uint256 sz = 1;
        assembly ("memory-safe") {
            mstore(stack, ref)
        }
        while (sz != 0) {
            bytes32 x;
            assembly ("memory-safe") {
                x := mload(add(stack, shl(5, sub(sz, 1))))
            }
            uint256 p = uint256(x) & Values.ADDR;
            bytes32 written;
            assembly ("memory-safe") {
                written := mload(add(p, ARENA_NODE_STORED))
            }
            if (written != 0) {
                sz -= 1;
                continue;
            }
            // Push the children that are memory nodes not yet written; when
            // there is none, write this node.
            uint256 more = _pushChildren(p, Values.kind(x), stack, sz);
            if (more != sz) {
                sz = more;
                continue;
            }
            _writeNode(p, uint256(x) & META_BITS, buf);
            sz -= 1;
        }
        assembly ("memory-safe") {
            out := mload(add(rp, ARENA_NODE_STORED))
        }
    }

    /// Which words of a node of kind `k` are references (`Values`): words 0
    /// and 1 of a pair and of a cell, word 1 of a closure, a waiting call and
    /// a dead term, word 2 of a cell (where 0 and `Env.JUMP_EMPTY` are codes
    /// and have no memory tag). The words of a label, a lazy number and a
    /// lazy list are numbers, never references, whatever their bits.
    function _refWords(uint8 k) private pure returns (bool r0, bool r1, bool r2) {
        r0 = k == Values.PAIR || k == Values.CELL;
        r1 = r0 || k == Values.CLOSURE || k == Values.WAITING || k == Values.DEAD;
        r2 = k == Values.CELL;
    }

    /// Pushes the children of the memory node at `p` that are memory nodes
    /// not yet written, and returns the new size of the stack.
    function _pushChildren(uint256 p, uint8 k, uint256 stack, uint256 sz) private pure returns (uint256) {
        (bool r0, bool r1, bool r2) = _refWords(k);
        bytes32 w0;
        bytes32 w1;
        bytes32 w2;
        assembly ("memory-safe") {
            w0 := mload(p)
            w1 := mload(add(p, 0x20))
            w2 := mload(add(p, 0x40))
        }
        if (r0) sz = _pushChild(w0, stack, sz);
        if (r1) sz = _pushChild(w1, stack, sz);
        if (r2) sz = _pushChild(w2, stack, sz);
        return sz;
    }

    /// Writes the memory node at `p`, whose children all have their stored
    /// reference: its stored reference, as `Values.make` computes it from the
    /// meta bits without the memory tag (`meta_`) and the words with each
    /// child replaced, and its non-zero words at its slot, as `Values.put`
    /// writes them. Keeps the stored reference in the node's fourth word.
    function _writeNode(uint256 p, uint256 meta_, uint256 buf) private {
        (bool r0, bool r1, bool r2) = _refWords(uint8(meta_ >> 248));
        bytes32 w0;
        bytes32 w1;
        bytes32 w2;
        assembly ("memory-safe") {
            w0 := mload(p)
            w1 := mload(add(p, 0x20))
            w2 := mload(add(p, 0x40))
        }
        if (r0) w0 = _stored(w0);
        if (r1) w1 = _stored(w1);
        if (r2) w2 = _stored(w2);
        bytes32 seed = Slots.NODES;
        bytes32 r;
        uint256 n;
        assembly ("memory-safe") {
            // meta | (keccak256(abi.encode(meta, w0, w1, w2)) & HASH_BITS)
            mstore(buf, meta_)
            mstore(add(buf, 0x20), w0)
            mstore(add(buf, 0x40), w1)
            mstore(add(buf, 0x60), w2)
            r := or(meta_, and(keccak256(buf, HASH_BUFFER), HASH_BITS))
            // the slot `keccak256(abi.encode(r, NODES))`, in the scratch space
            mstore(0, r)
            mstore(0x20, seed)
            n := keccak256(0, 0x40)
        }
        _write(n, w0);
        _write(n + 1, w1);
        _write(n + 2, w2);
        assembly ("memory-safe") {
            mstore(add(p, ARENA_NODE_STORED), r)
        }
    }

    /// Pushes `w` on the walk's stack if it is a memory node not yet written.
    function _pushChild(bytes32 w, uint256 stack, uint256 sz) private pure returns (uint256) {
        if (uint256(w) & Values.MEM == 0) return sz;
        uint256 p = uint256(w) & Values.ADDR;
        bytes32 d;
        assembly ("memory-safe") {
            d := mload(add(p, ARENA_NODE_STORED))
        }
        if (d != 0) return sz;
        assembly ("memory-safe") {
            mstore(add(stack, shl(5, sz)), w)
        }
        return sz + 1;
    }

    /// The stored reference of a child word: the word itself, or, for a
    /// memory reference, the stored reference that the flush gave its node.
    function _stored(bytes32 w) private pure returns (bytes32 r) {
        if (uint256(w) & Values.MEM == 0) return w;
        uint256 p = uint256(w) & Values.ADDR;
        assembly ("memory-safe") {
            r := mload(add(p, ARENA_NODE_STORED))
        }
    }

    /// Writes a non-zero word to `slot` unless the slot holds it already.
    function _write(uint256 slot, bytes32 w) private {
        if (w == 0) return;
        assembly ("memory-safe") {
            if iszero(eq(sload(slot), w)) { sstore(slot, w) }
        }
    }
}
