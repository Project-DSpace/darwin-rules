// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.38;

import {IFormStore} from "../IFormStore.sol";

/// @title Reading stored groups from their code
/// @notice A store keeps each group as the runtime code of a contract: the
/// byte 0x00 and then the group's bytes (`FORMAT.md` section 12.4). The
/// evaluator finds a group's code through the store's `codeOf` and reads its
/// bytes with EXTCODECOPY from byte 1 of the code (`START`). It does not
/// decode or check a group again: the store checked it before it kept it, so
/// every child distance, tag and position that this library reads is valid.
///
/// The layout:
///
/// - A **node pointer** is one word that names a stored node: bits 32 to 191
///   the address of the group's code, bits 0 to 31 the offset of the node in
///   the group (the offset in the code minus `START`). Bits 192 to 255 are 0.
///   A node pointer is never 0, because the address of a group's code is not
///   0.
/// - A child's pointer has the same address and the offset `o - d`, where
///   `o` is the offset of the node and `d` the child's distance
///   (`FORMAT.md` section 4.2).
/// - The body root of member `p` is the `u32` at offset `5 + 9p + 5` of the
///   group (`FORMAT.md` section 5).
/// - `read` gives the fields of one node in a `Node`. It reads 32 bytes of
///   code at the node's offset, and 32 more for the key of a tag 0x01 node.
///   The label of a `Lab` or `Mat` node is hashed only by `labelHash`, when a
///   row of `MACHINE.md` needs it.
library Group {
    /// The offset in a group's code of the group's first byte.
    uint256 internal constant START = 1;

    uint8 internal constant VAR = 0x00;
    uint8 internal constant REF_KEY = 0x01;
    uint8 internal constant ANN = 0x02;
    uint8 internal constant LET = 0x03;
    uint8 internal constant TYP = 0x04;
    uint8 internal constant MIN = 0x05;
    uint8 internal constant ALL = 0x06;
    uint8 internal constant LAM = 0x07;
    uint8 internal constant APP = 0x08;
    uint8 internal constant SIG = 0x09;
    uint8 internal constant TUP = 0x0A;
    uint8 internal constant PRJ = 0x0B;
    uint8 internal constant ENU = 0x0C;
    uint8 internal constant LAB = 0x0D;
    uint8 internal constant MAT = 0x0E;
    uint8 internal constant EFQ = 0x0F;
    uint8 internal constant EQL = 0x10;
    uint8 internal constant RFL = 0x11;
    uint8 internal constant RWT = 0x12;
    uint8 internal constant REF_POS = 0x13;

    uint256 private constant OFFSET_BITS = 0xffffffff;

    /// Sets of tags as bit masks: bit `t` is set for the tag `t`. A tag is a
    /// byte, so `(set >> tag) & 1` is one test of the set, with the same
    /// answer as the comparisons with each tag of the set.
    uint256 internal constant SET_INDEX = (uint256(1) << VAR) | (uint256(1) << REF_POS) | (uint256(1) << ENU);
    uint256 internal constant SET_Q_TWO =
        (uint256(1) << LET) | (uint256(1) << ALL) | (uint256(1) << APP) | (uint256(1) << SIG) | (uint256(1) << TUP);
    uint256 internal constant SET_ONE = (uint256(1) << TYP) | (uint256(1) << PRJ);
    uint256 internal constant SET_TWO = (uint256(1) << ANN) | (uint256(1) << MIN);
    uint256 internal constant SET_THREE = (uint256(1) << EQL) | (uint256(1) << RWT);
    /// The case tree tags: `Lam`, `Prj`, `Mat` and `Efq` (`Term.takes`).
    uint256 internal constant SET_CASE_TREE =
        (uint256(1) << LAM) | (uint256(1) << PRJ) | (uint256(1) << MAT) | (uint256(1) << EFQ);
    /// The tags whose node evaluates to a closure (row E5): `Lam`, `Prj`,
    /// `Mat`, `Efq`, `Typ`, `All`, `Sig`, `Enu` and `Eql`.
    uint256 internal constant SET_CLOSURE = SET_CASE_TREE | (uint256(1) << TYP) | (uint256(1) << ALL)
        | (uint256(1) << SIG) | (uint256(1) << ENU) | (uint256(1) << EQL);

    /// Whether `tag` is in the set `set` (a mask of the constants above).
    function inSet(uint8 tag, uint256 set) internal pure returns (bool) {
        return (set >> tag) & 1 != 0;
    }

    /// The fields of one stored node. A field that the node's kind does not
    /// have is 0.
    struct Node {
        uint256 p; // the node's own pointer
        uint8 tag; // the tag, 0x00 to 0x13 (`FORMAT.md` section 4.1)
        uint8 q; // the quantity of `Let`, `All`, `Lam`, `App`, `Sig` and `Tup`: 0, 1 or 2
        uint256 c0; // the pointer of the first child, in the order of `FORMAT.md` section 4.1
        uint256 c1; // the pointer of the second child
        uint256 c2; // the pointer of the third child (`Eql`, `Rwt`)
        uint256 n; // `Var`: the index; tag 0x13: the position; `Enu`: the count; `Lab`, `Mat`: the label's length
        uint256 lab; // `Lab`, `Mat`: the offset of the label's length field
        bytes32 key; // tag 0x01: the key
    }

    /// The pointer of the node at offset `off` of the group whose code is at
    /// `code`.
    function ptr(address code, uint256 off) internal pure returns (uint256) {
        return (uint256(uint160(code)) << 32) | off;
    }

    /// The address of the code of a pointer's group.
    function codeAt(uint256 p) internal pure returns (address) {
        return address(uint160(p >> 32));
    }

    /// The offset in the group of a pointer's node.
    function offsetOf(uint256 p) internal pure returns (uint256) {
        return p & OFFSET_BITS;
    }

    /// The 32 bytes of the group at offsets `off` to `off + 31`, as one word
    /// whose first byte is the byte at `off`. Bytes after the end of the code
    /// read as 0.
    function window(address code, uint256 off) internal view returns (bytes32 w) {
        assembly ("memory-safe") {
            extcodecopy(code, 0, add(off, START), 32)
            w := mload(0)
        }
    }

    /// The tag of the node at `p`.
    function tagAt(uint256 p) internal view returns (uint8) {
        return u8At(window(codeAt(p), offsetOf(p)), 0);
    }

    /// The fields of the node at `p`.
    function read(uint256 p) internal view returns (Node memory n) {
        address code = codeAt(p);
        uint256 o = offsetOf(p);
        uint256 base = p & ~OFFSET_BITS;
        bytes32 w = window(code, o);
        uint8 tag = u8At(w, 0);
        n.p = p;
        n.tag = tag;
        if (inSet(tag, SET_INDEX)) {
            n.n = u32At(w, 1);
        } else if (tag == REF_KEY) {
            // Unchecked here and below for `o + 1` and `o + 9`: `o` is a
            // `u32` (`offsetOf` keeps 32 bits), so neither sum can wrap.
            uint256 at;
            unchecked {
                at = o + 1;
            }
            n.key = window(code, at);
        } else if (inSet(tag, SET_Q_TWO)) {
            n.q = u8At(w, 1);
            n.c0 = base | _child(o, w, 2);
            n.c1 = base | _child(o, w, 6);
        } else if (tag == LAM) {
            n.q = u8At(w, 1);
            n.c0 = base | _child(o, w, 2);
        } else if (inSet(tag, SET_ONE)) {
            n.c0 = base | _child(o, w, 1);
        } else if (inSet(tag, SET_TWO)) {
            n.c0 = base | _child(o, w, 1);
            n.c1 = base | _child(o, w, 5);
        } else if (inSet(tag, SET_THREE)) {
            n.c0 = base | _child(o, w, 1);
            n.c1 = base | _child(o, w, 5);
            n.c2 = base | _child(o, w, 9);
        } else if (tag == LAB) {
            n.n = u32At(w, 1);
            unchecked {
                n.lab = o + 1; // `o` is a `u32`, as above
            }
        } else if (tag == MAT) {
            n.c0 = base | _child(o, w, 1);
            n.c1 = base | _child(o, w, 5);
            n.n = u32At(w, 9);
            unchecked {
                n.lab = o + 9; // `o` is a `u32`, as above
            }
        }
        // EFQ and RFL have no fields.
    }

    /// The label hash of the label of a `Lab` or `Mat` node: keccak256 of
    /// its bytes, without the length (`FORMAT.md` section 3).
    function labelHash(Node memory n) internal view returns (bytes32 h) {
        address code = codeAt(n.p);
        // Unchecked: `n.lab` is `o + 1` or `o + 9` for a `u32` offset `o`
        // (`read`), so the sum is below 2^33 and cannot wrap.
        uint256 from;
        unchecked {
            from = n.lab + 4 + START;
        }
        uint256 size = n.n;
        assembly ("memory-safe") {
            let m := mload(0x40)
            extcodecopy(code, m, from, size)
            h := keccak256(m, size)
        }
    }

    /// The pointer of the root of the body of member `position` of the group
    /// whose code is at `code`.
    ///
    /// Unchecked: `position` is `uint32`, so `10 + 9 * uint256(position)` is
    /// below 2^36 and cannot wrap.
    function bodyRoot(address code, uint32 position) internal view returns (uint256) {
        uint256 at;
        unchecked {
            at = 10 + 9 * uint256(position);
        }
        return ptr(code, u32At(window(code, at), 0));
    }

    /// The head of the node at `p` (`MACHINE.md` section 1): `p` itself if it
    /// is not an `App` node, else the head of its child `f`. An explicit
    /// loop over the `f` children.
    function head(uint256 p) internal view returns (uint256 h, uint8 tag) {
        address code = codeAt(p);
        uint256 base = p & ~OFFSET_BITS;
        uint256 o = offsetOf(p);
        while (true) {
            bytes32 w = window(code, o);
            tag = u8At(w, 0);
            if (tag != APP) return (base | o, tag);
            // The child `f` of an `App` node; `_child` gives why `o - d` is
            // not below zero.
            o = _child(o, w, 2);
        }
    }

    /// Whether a tag is that of a case tree node: `Lam`, `Prj`, `Mat` or
    /// `Efq` (`Term.takes`).
    function isCaseTree(uint8 tag) internal pure returns (bool) {
        return inSet(tag, SET_CASE_TREE);
    }

    /// Whether `n` is a match node (`MACHINE.md` section 1): an `App` node
    /// whose child `x` is a `Var` node and whose child `f` has a case tree
    /// node as its head.
    function isMatchNode(Node memory n) internal view returns (bool) {
        if (n.tag != APP || tagAt(n.c1) != VAR) return false;
        (, uint8 t) = head(n.c0);
        return isCaseTree(t);
    }

    /// Where the store keeps the member of `key`: the address of its group's
    /// code and its position. `code` is 0 when the store does not hold the
    /// key.
    function find(IFormStore store, bytes32 key) internal view returns (address code, uint32 position) {
        (code, position) = store.codeOf(key);
    }

    /// The offset of a child of the node at offset `o`, whose first 32 bytes
    /// are `w` and whose child distance is the `u32` at byte `i` of `w`:
    /// `o - d` (`FORMAT.md` section 4.2).
    ///
    /// Unchecked: `d` is at most `o`. `o` is the offset of a node of a group
    /// that the store kept: every node pointer that a run holds is a body
    /// root (`bodyRoot`), a child found here, or a copy of one of these in
    /// the run's state, its frames or its nodes, which only this contract
    /// writes. The store keeps a group only after decoding it
    /// (`FormStore._check`, check 1), and decoding refuses a node unless each
    /// child distance equals `o - r` for the offset `r` of an earlier node,
    /// so `r < o` (`FORMAT.md` section 6, step 5.5; `FormCodec._popChildren`,
    /// the test `o - s.items[base + j] != u32At(g, d + 4 * j)`, with the
    /// distances at the bytes that `read` and `head` read them from: byte 2
    /// on for a node with a quantity byte, byte 1 on otherwise,
    /// `FormCodec._distanceAt`). Decoding
    /// step 6 checks that each body field is a root of the list `S`, so a
    /// node's offset (`FormCodec.decode`, the test of `entry + 5`). So
    /// `o - d = r`, the offset of the child's root, which is below `o`.
    function _child(uint256 o, bytes32 w, uint256 i) private pure returns (uint256 r) {
        unchecked {
            r = o - u32At(w, i);
        }
    }

    /// The byte at index `i` (0 is the first byte) of a word.
    ///
    /// Unchecked: every call gives a constant `i`, 0 or 1, so `8 * i` is at
    /// most 248.
    function u8At(bytes32 w, uint256 i) private pure returns (uint8) {
        unchecked {
            return uint8(uint256(w) >> (248 - 8 * i));
        }
    }

    /// The `u32` (big-endian) at bytes `i` to `i + 3` of a word, `i` at most 28.
    ///
    /// Unchecked: every call gives a constant `i` from 0 to 9 (directly, or
    /// through `_child`, whose calls give 1, 2, 5, 6 or 9), so `8 * i` is at
    /// most 224.
    function u32At(bytes32 w, uint256 i) private pure returns (uint256) {
        unchecked {
            return (uint256(w) >> (224 - 8 * i)) & OFFSET_BITS;
        }
    }
}
