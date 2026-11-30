// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.38;

import {Slots} from "./Slots.sol";

// The size in bytes of a node in the arena of a `run` call (`Arena`): four
// words, `w0`, `w1`, `w2` and the stored reference that the flush gives the
// node (0 until then).
uint256 constant ARENA_NODE_SIZE = 0x80;
// The offset in bytes of the stored reference in a node of the arena: its
// fourth word.
uint256 constant ARENA_NODE_STORED = 0x60;

/// @title The nodes of the node graph: values, dead terms and environment cells
/// @notice `MACHINE.md` section 4 defines the values, the slots and the data
/// flag. This library keeps each of them as a node of the node graph
/// (`Slots`, part 3).
///
/// A stored or transient reference is one 32-byte word (arena memory
/// references are laid out under "Memory references" below):
///
/// | Bits       | Content                                                     |
/// | ---------- | ----------------------------------------------------------- |
/// | 248 to 255 | the kind (the constants `LABEL` to `CELL` below)            |
/// | 240        | the data flag (`MACHINE.md` section 4.3)                    |
/// | 241 to 242 | the quantity `q` of a pair (0, 1 or 2 for `Q0`, `Q1`, `Q2`) |
/// | 208 to 239 | the length `len` of an environment cell                     |
/// | 0 to 207   | the low 208 bits of `keccak256(abi.encode(meta, w0, w1, w2))` |
///
/// `meta` is bits 208 to 255 of the reference, with bits 0 to 207 zero, and
/// `w0`, `w1`, `w2` are the node's words, 0 where a kind has fewer words.
/// So the kind, the data flag, the quantity of a pair and the length of an
/// environment are read from the reference with no storage read, and for
/// stored and transient references equal nodes have equal references. The
/// data check reads one bit.
///
/// The words of each kind (at slots `N + 0` to `N + 2` of `Slots`):
///
/// | Kind        | Value of `MACHINE.md` | `w0`                  | `w1`             | `w2`         |
/// | ----------- | --------------------- | --------------------- | ---------------- | ------------ |
/// | `LABEL`     | `label(h)`            | `h`                   | 0                | 0            |
/// | `PROOF`     | `proof`               | none: the reference is the constant `PROOF_REF`, and no word is written |
/// | `PAIR`      | `pair(q, a, b, d)`    | the slot `a`          | the value `b`    | 0            |
/// | `CLOSURE`   | `closure(t, e)`       | the node pointer `t`  | the environment `e` | 0         |
/// | `WAITING`   | `waiting call(t, e)`  | the node pointer `t`  | the environment `e` | 0         |
/// | `LAZY_NAT`  | `lazy number(m)`      | `m`                   | 0                | 0            |
/// | `LAZY_LIST` | `lazy list(i)`        | `i`                   | 0                | 0            |
/// | `DEAD`      | the dead term `(t, e)` | the node pointer `t` | the environment `e` | 0         |
/// | `CELL`      | an environment cell   | the slot              | `next`           | `jump`, coded as the library `Env` gives |
///
/// A node pointer `t` is a stored node: the address of a group's code and an
/// offset in the group (the library `Group`). An environment is the reference
/// of its first cell, or 0 for the empty environment (the library `Env`).
/// A slot is a reference of a value or of a dead term.
///
/// For stored and transient writes (`put(bool tr, ...)`), a zero word is
/// never written: a slot that was never written reads 0, which is the word
/// itself. Every other word is written each time the node is made; writing
/// a word with the value it already holds changes nothing, so making a node
/// that exists is a check of its slots and not a second copy. Arena writes
/// (`put(uint256 sp, ...)`, below) instead write all four words into a new
/// memory slot, and `Arena` writes only reachable non-zero words that differ
/// from storage when it flushes.
///
/// Spaces. Every maker and reader below comes in two forms. The form with
/// `bool tr` keeps the node in storage (`tr` false) or in transient storage
/// (`tr` true), at the slots above. The form with `uint256 sp` takes a
/// space: `STORAGE`, `TRANSIENT`, or the memory address of the header of an
/// arena (`Arena`), for any value above `TRANSIENT`. `run` steps with an
/// arena, `evaluate` with `TRANSIENT`, and `begin` writes its two nodes with
/// `tr` false.
///
/// Memory references. In an arena, a new node is four words of memory
/// (`ARENA_NODE_SIZE`) and its reference is a memory reference:
///
/// | Bits       | Content                                                     |
/// | ---------- | ----------------------------------------------------------- |
/// | 248 to 255 | the kind, as above                                          |
/// | 247        | 1: the memory tag `MEM`                                     |
/// | 240 to 242 | the data flag and the quantity, as above                    |
/// | 208 to 239 | the length of an environment cell, as above                 |
/// | 32 to 207  | 0                                                           |
/// | 0 to 31    | the memory address of the node's words (`ADDR`)             |
///
/// No stored reference has bit 247 set: `meta` takes flags of at most three
/// bits (bits 240 to 242), so bits 243 to 247 of a stored reference are 0.
/// The meta bits of a memory reference are the meta bits that the stored
/// reference of the same node has: each is computed from the node's own
/// fields (the kind, the quantity) or from the meta bits of its children (the
/// data flag of a pair, the length of a cell), and a child keeps its meta
/// bits in either form. So every test that reads only a reference (`kind`,
/// `isData`, `isValue`, `isLazy`, `pairQ`, `Env.len`) gives the same answer
/// for both forms of one node, and every read of a word goes through `word`
/// or `words01`, which read memory for a memory reference and the node's
/// slots otherwise.
///
/// A memory reference lives only in the call that made it. Two memory
/// references of equal nodes made twice in one call differ, and differ from
/// the node's stored reference, so a reference is never compared with
/// another reference to decide whether two nodes are equal (`Arena` gives
/// the argument for each row). The flush replaces every memory reference
/// that the saved state reaches by the node's stored reference before any
/// reference to it is written, so no memory reference is ever written to
/// storage.
library Values {
    uint8 internal constant LABEL = 1;
    uint8 internal constant PROOF = 2;
    uint8 internal constant PAIR = 3;
    uint8 internal constant CLOSURE = 4;
    uint8 internal constant WAITING = 5;
    uint8 internal constant LAZY_NAT = 6;
    uint8 internal constant LAZY_LIST = 7;
    uint8 internal constant DEAD = 8;
    uint8 internal constant CELL = 9;

    /// The data flag, bit 240 of a reference.
    uint256 internal constant DATA = 1 << 240;
    uint256 private constant HASH_BITS = (1 << 208) - 1;

    /// The memory tag, bit 247 of a reference, which no stored reference sets.
    /// A reference with this bit is a node in the arena of the call that runs
    /// (`Arena`); see "Memory references" above.
    uint256 internal constant MEM = 1 << 247;
    /// The low 32 bits of a memory reference: the memory address of the
    /// node's words. A call's memory never reaches 2^32 bytes, since its
    /// price would pass any block's gas.
    uint256 internal constant ADDR = 0xffffffff;

    /// The spaces where a step keeps the nodes it makes (`uint256 sp`):
    /// storage, transient storage, or, for any value above `TRANSIENT`, the
    /// arena whose header word is at memory address `sp` (`Arena`). A memory
    /// address is never 0 or 1, since Solidity reserves the first 128 bytes.
    uint256 internal constant STORAGE = 0;
    uint256 internal constant TRANSIENT = 1;

    /// The value `proof`. It has no words.
    bytes32 internal constant PROOF_REF = bytes32((uint256(PROOF) << 248) | DATA);

    /// The meta bits of a reference: the kind, the flags (bit 0 the data
    /// flag, bits 1 and 2 the quantity of a pair) and the length of an
    /// environment cell. `flags` is masked to three bits and `len_` to 32
    /// bits so no caller can set bit 247 (`MEM`) or overwrite another field.
    function meta(uint8 kind_, uint256 flags, uint256 len_) internal pure returns (uint256) {
        return (uint256(kind_) << 248) | ((flags & 7) << 240) | ((len_ & 0xffffffff) << 208);
    }

    /// The reference of the node with these meta bits and words. It writes
    /// nothing.
    function make(uint256 meta_, bytes32 w0, bytes32 w1, bytes32 w2) internal pure returns (bytes32) {
        return bytes32(meta_ | (uint256(keccak256(abi.encode(meta_, w0, w1, w2))) & HASH_BITS));
    }

    /// Makes the node with these meta bits and words, and returns its
    /// reference.
    function put(bool tr, uint256 meta_, bytes32 w0, bytes32 w1, bytes32 w2) internal returns (bytes32 ref) {
        ref = make(meta_, w0, w1, w2);
        uint256 n = Slots.nodeBase(ref);
        if (w0 != 0) Slots.save(tr, n, w0);
        if (w1 != 0) Slots.save(tr, n + 1, w1);
        if (w2 != 0) Slots.save(tr, n + 2, w2);
    }

    /// Word `i` (0, 1 or 2) of the node `ref`.
    function word(bool tr, bytes32 ref, uint256 i) internal view returns (bytes32) {
        return Slots.load(tr, Slots.nodeBase(ref) + i);
    }

    // ---- the same in a space `sp` (storage, transient storage or an arena) ----

    /// Makes the node in the space `sp`. In an arena, the node is the next
    /// `ARENA_NODE_SIZE` bytes of the arena: its three words and its stored
    /// reference, 0 until a flush. No hash is computed and nothing is
    /// written to storage; the reference is the meta bits with the memory tag
    /// and the node's address. The memory is inside the reserve that
    /// `Step` keeps above the arena for one step (`Arena.RESERVE`).
    function put(uint256 sp, uint256 meta_, bytes32 w0, bytes32 w1, bytes32 w2) internal returns (bytes32 ref) {
        if (sp > TRANSIENT) {
            assembly ("memory-safe") {
                let p := mload(sp)
                mstore(p, w0)
                mstore(add(p, 0x20), w1)
                mstore(add(p, 0x40), w2)
                mstore(add(p, ARENA_NODE_STORED), 0)
                mstore(sp, add(p, ARENA_NODE_SIZE))
                ref := or(or(meta_, MEM), p)
            }
        } else {
            ref = put(sp == TRANSIENT, meta_, w0, w1, w2);
        }
    }

    /// Word `i` (0, 1 or 2) of the node `ref`: from memory for a memory
    /// reference; otherwise from the node's slots, in transient storage when
    /// `sp` is `TRANSIENT` and in storage for `STORAGE` or an arena (what
    /// earlier calls saved).
    function word(uint256 sp, bytes32 ref, uint256 i) internal view returns (bytes32 w) {
        if (uint256(ref) & MEM != 0) {
            assembly ("memory-safe") {
                w := mload(add(and(ref, ADDR), shl(5, i)))
            }
        } else {
            w = Slots.load(sp == TRANSIENT, Slots.nodeBase(ref) + i);
        }
    }

    /// Words 0 and 1 of the node `ref`, as `word` reads them.
    function words01(uint256 sp, bytes32 ref) internal view returns (bytes32 w0, bytes32 w1) {
        if (uint256(ref) & MEM != 0) {
            assembly ("memory-safe") {
                let p := and(ref, ADDR)
                w0 := mload(p)
                w1 := mload(add(p, 0x20))
            }
        } else {
            uint256 n = Slots.nodeBase(ref);
            bool tr = sp == TRANSIENT;
            w0 = Slots.load(tr, n);
            w1 = Slots.load(tr, n + 1);
        }
    }

    function label(uint256 sp, bytes32 h) internal returns (bytes32) {
        return put(sp, meta(LABEL, 1, 0), h, 0, 0);
    }

    function pair(uint256 sp, uint8 q, bytes32 a, bytes32 b) internal returns (bytes32) {
        uint256 flags = uint256(q) << 1;
        if (isData(b) && (q == 0 || isData(a))) flags |= 1;
        return put(sp, meta(PAIR, flags, 0), a, b, 0);
    }

    function closure(uint256 sp, uint256 t, bytes32 e) internal returns (bytes32) {
        return put(sp, meta(CLOSURE, 0, 0), bytes32(t), e, 0);
    }

    function waiting(uint256 sp, uint256 t, bytes32 e) internal returns (bytes32) {
        return put(sp, meta(WAITING, 0, 0), bytes32(t), e, 0);
    }

    function dead(uint256 sp, uint256 t, bytes32 e) internal returns (bytes32) {
        return put(sp, meta(DEAD, 0, 0), bytes32(t), e, 0);
    }

    function lazyNat(uint256 sp, uint256 m) internal returns (bytes32) {
        return put(sp, meta(LAZY_NAT, 1, 0), bytes32(m), 0, 0);
    }

    function lazyList(uint256 sp, uint256 i) internal returns (bytes32) {
        return put(sp, meta(LAZY_LIST, 1, 0), bytes32(i), 0, 0);
    }

    function labelOf(uint256 sp, bytes32 v) internal view returns (bytes32) {
        return word(sp, v, 0);
    }

    function pairOf(uint256 sp, bytes32 v) internal view returns (bytes32 a, bytes32 b) {
        return words01(sp, v);
    }

    function termOf(uint256 sp, bytes32 v) internal view returns (uint256 t, bytes32 e) {
        bytes32 w0;
        (w0, e) = words01(sp, v);
        t = uint256(w0);
    }

    function lazyOf(uint256 sp, bytes32 v) internal view returns (uint256) {
        return uint256(word(sp, v, 0));
    }

    /// The kind of a reference; 0 for the empty environment.
    function kind(bytes32 ref) internal pure returns (uint8) {
        return uint8(uint256(ref) >> 248);
    }

    /// The data flag of a value.
    function isData(bytes32 ref) internal pure returns (bool) {
        return (uint256(ref) & DATA) != 0;
    }

    /// Whether a reference is a value (and not a dead term, a cell or 0).
    function isValue(bytes32 ref) internal pure returns (bool) {
        uint8 k = kind(ref);
        return k >= LABEL && k <= LAZY_LIST;
    }

    /// Whether a value is a lazy number or a lazy list.
    function isLazy(bytes32 ref) internal pure returns (bool) {
        uint8 k = kind(ref);
        return k == LAZY_NAT || k == LAZY_LIST;
    }

    /// The quantity `q` of a pair: 0, 1 or 2.
    function pairQ(bytes32 ref) internal pure returns (uint8) {
        return uint8((uint256(ref) >> 241) & 3);
    }

    // ---- makers ----

    /// The value `label(h)`.
    function label(bool tr, bytes32 h) internal returns (bytes32) {
        return put(tr, meta(LABEL, 1, 0), h, 0, 0);
    }

    /// The value `pair(q, a, b, d)`, with the data flag `d` of
    /// `MACHINE.md` section 4.3: true when `b` has the data flag true and,
    /// if `q` is live, `a` has the data flag true. `q` is 0, 1 or 2.
    function pair(bool tr, uint8 q, bytes32 a, bytes32 b) internal returns (bytes32) {
        uint256 flags = uint256(q) << 1;
        if (isData(b) && (q == 0 || isData(a))) flags |= 1;
        return put(tr, meta(PAIR, flags, 0), a, b, 0);
    }

    /// The value `closure(t, e)`.
    function closure(bool tr, uint256 t, bytes32 e) internal returns (bytes32) {
        return put(tr, meta(CLOSURE, 0, 0), bytes32(t), e, 0);
    }

    /// The value `waiting call(t, e)`.
    function waiting(bool tr, uint256 t, bytes32 e) internal returns (bytes32) {
        return put(tr, meta(WAITING, 0, 0), bytes32(t), e, 0);
    }

    /// The dead term `(t, e)`, a slot that is not a value.
    function dead(bool tr, uint256 t, bytes32 e) internal returns (bytes32) {
        return put(tr, meta(DEAD, 0, 0), bytes32(t), e, 0);
    }

    /// The value `lazy number(m)`.
    function lazyNat(bool tr, uint256 m) internal returns (bytes32) {
        return put(tr, meta(LAZY_NAT, 1, 0), bytes32(m), 0, 0);
    }

    /// The value `lazy list(i)`.
    function lazyList(bool tr, uint256 i) internal returns (bytes32) {
        return put(tr, meta(LAZY_LIST, 1, 0), bytes32(i), 0, 0);
    }

    // ---- readers ----

    /// The label hash `h` of `label(h)`.
    function labelOf(bool tr, bytes32 v) internal view returns (bytes32) {
        return word(tr, v, 0);
    }

    /// The slot `a` and the value `b` of a pair.
    function pairOf(bool tr, bytes32 v) internal view returns (bytes32 a, bytes32 b) {
        uint256 n = Slots.nodeBase(v);
        a = Slots.load(tr, n);
        b = Slots.load(tr, n + 1);
    }

    /// The node pointer `t` and the environment `e` of a closure, a waiting
    /// call or a dead term.
    function termOf(bool tr, bytes32 v) internal view returns (uint256 t, bytes32 e) {
        uint256 n = Slots.nodeBase(v);
        t = uint256(Slots.load(tr, n));
        e = Slots.load(tr, n + 1);
    }

    /// The number `m` of a lazy number, or the index `i` of a lazy list.
    function lazyOf(bool tr, bytes32 v) internal view returns (uint256) {
        return uint256(word(tr, v, 0));
    }
}
