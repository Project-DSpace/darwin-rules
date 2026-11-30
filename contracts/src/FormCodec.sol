// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.38;

/// @title Decoding and checks of a group, as `FORMAT.md` defines them
/// @notice Every function reads a group from memory and gives the same answer
/// as the matching section of `FORMAT.md`:
///
/// - `decode`: section 6, with the refusal position of each step;
/// - `groupHash`, `keyOf` and `keysOf`: section 9;
/// - `firstOpenMember`: check 4 of section 12.1 (a body with a free variable);
/// - `firstOutsideComponent`: check 5 of section 12.1 (one strongly connected
///   component of the reference graph, sections 7.3 and 8.1);
/// - `checkOrder`: check 6 of section 12.1, the order check of section 8.4,
///   with the callees of section 7.2 and the placeholder encodings of
///   section 8.2.
///
/// The functions other than `decode` require a group that `decode` accepted,
/// with the `Layout` that `decode` returned.
///
/// No function calls itself. Each walk over the nodes is a loop, with a
/// stack in memory where the walk needs one (`Stack`).
library FormCodec {
    // ---------------------------------------------------------------------
    // Tags of the nodes (`FORMAT.md` section 4.1)
    // ---------------------------------------------------------------------

    uint8 internal constant TAG_VAR = 0x00;
    uint8 internal constant TAG_REF_KEY = 0x01;
    uint8 internal constant TAG_ANN = 0x02;
    uint8 internal constant TAG_LET = 0x03;
    uint8 internal constant TAG_TYP = 0x04;
    uint8 internal constant TAG_MIN = 0x05;
    uint8 internal constant TAG_ALL = 0x06;
    uint8 internal constant TAG_LAM = 0x07;
    uint8 internal constant TAG_APP = 0x08;
    uint8 internal constant TAG_SIG = 0x09;
    uint8 internal constant TAG_TUP = 0x0A;
    uint8 internal constant TAG_PRJ = 0x0B;
    uint8 internal constant TAG_ENU = 0x0C;
    uint8 internal constant TAG_LAB = 0x0D;
    uint8 internal constant TAG_MAT = 0x0E;
    uint8 internal constant TAG_EFQ = 0x0F;
    uint8 internal constant TAG_EQL = 0x10;
    uint8 internal constant TAG_RFL = 0x11;
    uint8 internal constant TAG_RWT = 0x12;
    uint8 internal constant TAG_REF_MEMBER = 0x13;

    /// The version byte of a group (`FORMAT.md` section 5).
    uint8 internal constant VERSION = 0x01;

    // ---------------------------------------------------------------------
    // Refusal codes (`FORMAT.md` section 12.1, the table of codes)
    // ---------------------------------------------------------------------

    uint8 internal constant DECODE = 1;
    uint8 internal constant UNKNOWN_KEY = 2;
    uint8 internal constant NOT_CLOSED = 3;
    uint8 internal constant NOT_LIVE = 4;
    uint8 internal constant OPAQUE = 5;
    uint8 internal constant NOT_CANONICAL = 6;
    uint8 internal constant TIED = 7;

    // ---------------------------------------------------------------------
    // Tables indexed by tag, 0x00 to 0x13 (`FORMAT.md` section 4.1)
    // ---------------------------------------------------------------------

    /// The byte size of each node kind. For `Enu` (5), `Lab` (5) and `Mat`
    /// (13), the size without the bytes of the labels and their lengths:
    /// `Enu` is tag and count; `Lab` is tag and the length of its label; `Mat`
    /// is tag, two child distances and the length of its label.
    bytes32 private constant SIZES = 0x0521090a05090a060a0a0a0505050d010d010d05000000000000000000000000;

    /// The number of children of each node kind.
    bytes32 private constant CHILDREN = 0x0000020201020201020202010000020003000300000000000000000000000000;

    // ---------------------------------------------------------------------
    // The layout of a decoded group
    // ---------------------------------------------------------------------

    /// The offsets that `decode` finds in a group it accepts. Every array has
    /// one entry for each member, in position order.
    struct Layout {
        /// The number of members.
        uint256 k;
        /// The offset of the node area, `5 + 9k`.
        uint256 n0;
        /// The flags byte of each member: 0, or 1 for an opaque definition.
        uint256[] flags;
        /// The offset of the root node of each member's type.
        uint256[] typeRoot;
        /// The offset of the root node of each member's body.
        uint256[] bodyRoot;
        /// The offset of the first byte of each member's range (section 5):
        /// the first node of its type.
        uint256[] start;
        /// The offset of the first node of each member's body: the first
        /// byte after its type root node.
        uint256[] bodyStart;
        /// The offset of the first byte after each member's range: the first
        /// byte after its body root node.
        uint256[] end;
    }

    // ---------------------------------------------------------------------
    // A stack of words in memory
    // ---------------------------------------------------------------------

    /// A stack of words. `items` grows to twice its length (to 16 entries
    /// from none) when it is full; `size` is the number of entries in use.
    /// The entries of `items` from `size` on are not read: they can hold
    /// any value.
    struct Stack {
        uint256[] items;
        uint256 size;
    }

    /// A new, empty stack.
    function newStack() internal pure returns (Stack memory s) {
        s.items = new uint256[](16);
    }

    /// Adds `v` on top of `s`.
    function push(Stack memory s, uint256 v) internal pure {
        uint256 n = s.size;
        if (n == s.items.length) _grow(s, n);
        s.items[n] = v;
        s.size = n + 1;
    }

    /// Gives the full array `s.items`, of `n` entries, room for twice as
    /// many (for 16 when it has none). When the array is the last block of
    /// memory allocated, it is made longer where it is, and no copy is left
    /// behind. Otherwise its entries move to a new array.
    ///
    /// The cost of memory grows with the square of its size, so a copy left
    /// behind at each growth makes the memory of a large walk cost up to
    /// four times more.
    function _grow(Stack memory s, uint256 n) private pure {
        uint256[] memory old = s.items;
        bool extended = false;
        // An array of no entries can be the zero slot of Solidity, which
        // must not be written: it always moves.
        if (n != 0) {
            assembly ("memory-safe") {
                let end := add(add(old, 0x20), shl(5, n))
                if eq(mload(0x40), end) {
                    mstore(0x40, add(end, shl(5, n)))
                    mstore(old, shl(1, n))
                    extended := 1
                }
            }
        }
        if (extended) return;
        uint256[] memory bigger = new uint256[](n == 0 ? 16 : n * 2);
        assembly ("memory-safe") {
            mcopy(add(bigger, 0x20), add(old, 0x20), shl(5, n))
        }
        s.items = bigger;
    }

    /// Removes the top entry of `s` and returns it. Reverts when `s` is
    /// empty.
    function pop(Stack memory s) internal pure returns (uint256 v) {
        uint256 n = s.size - 1;
        v = s.items[n];
        s.size = n;
    }

    // ---------------------------------------------------------------------
    // Reading bytes
    // ---------------------------------------------------------------------

    /// The `u32` at offset `at` of `g`, big-endian. The caller makes sure
    /// that bytes `at` to `at + 3` are in `g`. Reads `[g + 4 + at, g + 36 + at)`
    /// and masks the low four bytes (`g[at .. at + 3]`), staying within `g`'s
    /// memory `[g, g + 32 + g.length)` for every valid `at`.
    function u32At(bytes memory g, uint256 at) internal pure returns (uint256 v) {
        assembly ("memory-safe") {
            v := and(mload(add(add(g, 4), at)), 0xffffffff)
        }
    }

    /// The tag of the node at offset `o`.
    function tagAt(bytes memory g, uint256 o) internal pure returns (uint8) {
        return uint8(g[o]);
    }

    /// The key of the tag 0x01 node at offset `o`.
    function keyAt(bytes memory g, uint256 o) internal pure returns (bytes32 key) {
        assembly ("memory-safe") {
            key := mload(add(add(g, 0x21), o))
        }
    }

    /// The label hash (`FORMAT.md` section 3) of the `Lab` or `Mat` node at
    /// offset `o`, in a decoded group: keccak256 of the label's bytes.
    function labelHashAt(bytes memory g, uint256 o) internal pure returns (bytes32 h) {
        uint256 at = tagAt(g, o) == TAG_MAT ? o + 9 : o + 1;
        uint256 n = u32At(g, at);
        assembly ("memory-safe") {
            h := keccak256(add(add(g, 0x24), at), n)
        }
    }

    /// Whether a node kind has a quantity byte, at offset 1 of the node:
    /// `Let`, `All`, `Lam`, `App`, `Sig` and `Tup`.
    function hasQuantity(uint8 tag) internal pure returns (bool) {
        return tag == TAG_LET || (tag >= TAG_ALL && tag <= TAG_TUP);
    }

    /// The number of children of a node kind (0 to 3).
    function childCount(uint8 tag) internal pure returns (uint256) {
        return uint8(CHILDREN[tag]);
    }

    /// The offset of child `j` (from 0, in the order of `FORMAT.md` section
    /// 4.1) of the node at offset `o`, in a decoded group.
    function child(bytes memory g, uint256 o, uint256 j) internal pure returns (uint256) {
        return o - u32At(g, _distanceAt(tagAt(g, o), o) + 4 * j);
    }

    /// The byte size of the node at offset `o`, in a decoded group.
    function nodeSize(bytes memory g, uint256 o) internal pure returns (uint256) {
        return _sizeWithin(g, o, g.length);
    }

    /// The offset of the first child distance of a node: after the tag, and
    /// after the quantity byte when the node has one.
    function _distanceAt(uint8 tag, uint256 o) private pure returns (uint256) {
        return hasQuantity(tag) ? o + 2 : o + 1;
    }

    /// The byte size of the node at offset `o`, whose tag is 0x00 to 0x13,
    /// or 0 when a byte of the node would be at offset `len` or later
    /// (`FORMAT.md` section 6, step 5.2). Every node has at least 1 byte, so
    /// 0 is never a size.
    function _sizeWithin(bytes memory g, uint256 o, uint256 len) private pure returns (uint256) {
        uint8 tag = uint8(g[o]);
        uint256 base = uint8(SIZES[tag]);
        if (o + base > len) return 0;
        if (tag == TAG_LAB) return _labelEnd(g, o + 1, len, o);
        if (tag == TAG_MAT) return _labelEnd(g, o + 9, len, o);
        if (tag == TAG_ENU) {
            uint256 count = u32At(g, o + 1);
            uint256 at = o + 5;
            for (uint256 i = 0; i < count; ++i) {
                if (at + 4 > len) return 0;
                at = at + 4 + u32At(g, at);
                if (at > len) return 0;
            }
            return at - o;
        }
        return base;
    }

    /// For a label whose length field is at offset `at` and is in the group:
    /// the size of the node that starts at `o` and ends with this label, or
    /// 0 when the label's bytes go to offset `len` or later.
    function _labelEnd(bytes memory g, uint256 at, uint256 len, uint256 o) private pure returns (uint256) {
        uint256 e = at + 4 + u32At(g, at);
        return e > len ? 0 : e - o;
    }

    // ---------------------------------------------------------------------
    // Decoding (`FORMAT.md` section 6)
    // ---------------------------------------------------------------------

    /// Decodes a group. Returns `ok` true and the group's layout when the
    /// group decodes; otherwise `ok` false and `at`, the position of the
    /// refusal "decode" as section 6 gives it.
    function decode(bytes memory g) internal pure returns (bool ok, uint256 at, Layout memory lay) {
        uint256 len = g.length;
        // Step 1.
        if (len == 0 || uint8(g[0]) != VERSION) return (false, 0, lay);
        // Step 2.
        if (len < 5) return (false, 1, lay);
        uint256 k = u32At(g, 1);
        if (k == 0) return (false, 1, lay);
        // Step 3.
        uint256 n0 = 5 + 9 * k;
        if (len < n0) return (false, 5, lay);
        // Step 4.
        for (uint256 p = 0; p < k; ++p) {
            if (uint8(g[5 + 9 * p]) > 1) return (false, 5 + 9 * p, lay);
        }
        // Step 5.
        Stack memory s;
        (ok, at, s) = _decodeNodes(g, k, n0);
        if (!ok) return (false, at, lay);
        // Step 6.
        if (s.size != 2 * k) return (false, len, lay);
        for (uint256 p = 0; p < k; ++p) {
            uint256 entry = 5 + 9 * p;
            if (s.items[2 * p] != u32At(g, entry + 1)) return (false, entry + 1, lay);
            if (s.items[2 * p + 1] != u32At(g, entry + 5)) return (false, entry + 5, lay);
        }
        return (true, 0, _layout(g, k, n0, s));
    }

    /// Step 5 of section 6: reads every node from `n0` to the end. Returns
    /// the list `S` of section 6 when every node is accepted, otherwise the
    /// offset of the first node refused.
    function _decodeNodes(bytes memory g, uint256 k, uint256 n0)
        private
        pure
        returns (bool ok, uint256 at, Stack memory s)
    {
        s = newStack();
        uint256 len = g.length;
        uint256 o = n0;
        while (o < len) {
            // Steps 5.1 to 5.4.
            uint256 size = _nodeFits(g, o, len, k);
            if (size == 0) return (false, o, s);
            // Step 5.5.
            if (!_popChildren(g, o, s)) return (false, o, s);
            // Step 5.6.
            push(s, o);
            o += size;
        }
        return (true, 0, s);
    }

    /// Steps 5.1 to 5.4 of section 6 for the node at offset `o`: its size,
    /// or 0 when the node is refused.
    function _nodeFits(bytes memory g, uint256 o, uint256 len, uint256 k) private pure returns (uint256 size) {
        uint8 tag = uint8(g[o]);
        // Step 5.1. Tags 0x14 and 0x15 (the nodes that are never stored) and
        // every larger tag are refused.
        if (tag > TAG_REF_MEMBER) return 0;
        // Step 5.2.
        size = _sizeWithin(g, o, len);
        if (size == 0) return 0;
        // Step 5.3.
        if (hasQuantity(tag) && uint8(g[o + 1]) > 2) return 0;
        // Step 5.4.
        if (tag == TAG_REF_MEMBER && u32At(g, o + 1) >= k) return 0;
    }

    /// Step 5.5 of section 6 for the node at offset `o`: removes its
    /// children from `s` when they are the last entries of `s` at the
    /// node's child distances. Returns false when the node is refused.
    function _popChildren(bytes memory g, uint256 o, Stack memory s) private pure returns (bool) {
        uint8 tag = uint8(g[o]);
        uint256 c = childCount(tag);
        if (s.size < c) return false;
        uint256 base = s.size - c;
        uint256 d = _distanceAt(tag, o);
        for (uint256 j = 0; j < c; ++j) {
            // Every entry of `s` is an offset before `o`.
            if (o - s.items[base + j] != u32At(g, d + 4 * j)) return false;
        }
        s.size = base;
        return true;
    }

    /// The layout of a group that decodes, from the list `S` of section 6.
    function _layout(bytes memory g, uint256 k, uint256 n0, Stack memory s) private pure returns (Layout memory lay) {
        lay.k = k;
        lay.n0 = n0;
        lay.flags = new uint256[](k);
        lay.typeRoot = new uint256[](k);
        lay.bodyRoot = new uint256[](k);
        lay.start = new uint256[](k);
        lay.bodyStart = new uint256[](k);
        lay.end = new uint256[](k);
        uint256 cursor = n0;
        for (uint256 p = 0; p < k; ++p) {
            uint256 typeRoot = s.items[2 * p];
            uint256 bodyRoot = s.items[2 * p + 1];
            lay.flags[p] = uint8(g[5 + 9 * p]);
            lay.typeRoot[p] = typeRoot;
            lay.bodyRoot[p] = bodyRoot;
            lay.start[p] = cursor;
            lay.bodyStart[p] = typeRoot + nodeSize(g, typeRoot);
            cursor = bodyRoot + nodeSize(g, bodyRoot);
            lay.end[p] = cursor;
        }
    }

    // ---------------------------------------------------------------------
    // Keys (`FORMAT.md` section 9)
    // ---------------------------------------------------------------------

    /// The group hash: keccak256 of all the bytes of the group.
    function groupHash(bytes memory g) internal pure returns (bytes32) {
        return keccak256(g);
    }

    /// The key of member `p`: keccak256 of the group hash followed by `p` as
    /// a `u32`. `p` is a member position, so it is less than 2^32.
    function keyOf(bytes32 hash, uint256 p) internal pure returns (bytes32 key) {
        assembly ("memory-safe") {
            mstore(0x00, hash)
            mstore(0x20, shl(224, p))
            key := keccak256(0x00, 0x24)
        }
    }

    /// The keys of members 0 to `k - 1`.
    function keysOf(bytes32 hash, uint256 k) internal pure returns (bytes32[] memory keys) {
        keys = new bytes32[](k);
        for (uint256 p = 0; p < k; ++p) {
            keys[p] = keyOf(hash, p);
        }
    }

    // ---------------------------------------------------------------------
    // Check 4: not closed (`FORMAT.md` section 12.1)
    // ---------------------------------------------------------------------

    /// The first member, in position order, whose body has a free variable.
    /// Returns `found` false when every body is closed.
    function firstOpenMember(bytes memory g, Layout memory lay) internal pure returns (bool found, uint256 p) {
        Stack memory s = newStack();
        for (p = 0; p < lay.k; ++p) {
            if (_freeDepth(g, lay.bodyStart[p], lay.end[p], s) != 0) return (true, p);
        }
        return (false, 0);
    }

    /// For the one term whose nodes fill offsets `from` to `to` (exclusive),
    /// the number of binders that its free variables require above it: 0 when
    /// the term is closed. A `Var` with index `i` requires `i + 1`. A child
    /// that is under `b` binders of its parent requires `b` fewer, and never
    /// fewer than 0. The binders are as check 4 counts them: one for f of
    /// `Let`, B of `All`, f of `Lam` and B of `Sig`, and two for P of `Rwt`.
    ///
    /// The nodes are in post-order, so one pass from `from` to `to` sees each
    /// child before its parent. `s` holds the values of the subterms whose
    /// parent is not read yet.
    function _freeDepth(bytes memory g, uint256 from, uint256 to, Stack memory s) private pure returns (uint256) {
        s.size = 0;
        for (uint256 o = from; o < to; o += nodeSize(g, o)) {
            uint8 tag = uint8(g[o]);
            if (tag == TAG_VAR) {
                push(s, u32At(g, o + 1) + 1);
                continue;
            }
            uint256 c = childCount(tag);
            uint256 n2 = c > 2 ? pop(s) : 0;
            uint256 n1 = c > 1 ? pop(s) : 0;
            uint256 n0 = c > 0 ? pop(s) : 0;
            if (tag == TAG_LET || tag == TAG_ALL || tag == TAG_SIG) n1 = _less(n1, 1);
            else if (tag == TAG_LAM) n0 = _less(n0, 1);
            else if (tag == TAG_RWT) n1 = _less(n1, 2);
            push(s, _max(n0, _max(n1, n2)));
        }
        return pop(s);
    }

    function _less(uint256 a, uint256 b) private pure returns (uint256) {
        return a > b ? a - b : 0;
    }

    function _max(uint256 a, uint256 b) private pure returns (uint256) {
        return a > b ? a : b;
    }

    // ---------------------------------------------------------------------
    // Check 5: one component (`FORMAT.md` sections 7.3, 8.1 and 12.1)
    // ---------------------------------------------------------------------

    /// The smallest position `p` such that member `p` is not reachable from
    /// member 0, or member 0 is not reachable from member `p`, in the
    /// reference graph. Returns `found` false when the group is one
    /// component.
    function firstOutsideComponent(bytes memory g, Layout memory lay) internal pure returns (bool found, uint256 p) {
        uint256 k = lay.k;
        if (k == 1) return (false, 0);
        // The edges, grouped by their source: the targets of member p's edges
        // are entries `outStart[p]` to `outStart[p + 1] - 1` of `targets`.
        (uint256[] memory outStart, uint256[] memory targets) = _edges(g, lay);
        // The same edges, grouped by their target.
        (uint256[] memory inStart, uint256[] memory sources) = _reverse(outStart, targets, k);
        bool[] memory fromZero = _reach(outStart, targets, k);
        bool[] memory toZero = _reach(inStart, sources, k);
        for (p = 0; p < k; ++p) {
            if (!fromZero[p] || !toZero[p]) return (true, p);
        }
        return (false, 0);
    }

    /// Every edge of the reference graph: one for each tag 0x13 node in the
    /// range of a member, with that member as its source.
    function _edges(bytes memory g, Layout memory lay)
        private
        pure
        returns (uint256[] memory outStart, uint256[] memory targets)
    {
        uint256 k = lay.k;
        outStart = new uint256[](k + 1);
        Stack memory s = newStack();
        for (uint256 p = 0; p < k; ++p) {
            outStart[p] = s.size;
            uint256 to = lay.end[p];
            for (uint256 o = lay.start[p]; o < to; o += nodeSize(g, o)) {
                if (uint8(g[o]) == TAG_REF_MEMBER) push(s, u32At(g, o + 1));
            }
        }
        outStart[k] = s.size;
        targets = s.items;
    }

    /// The edges of `outStart` and `targets`, grouped by their target: the
    /// sources of the edges into member q are entries `inStart[q]` to
    /// `inStart[q + 1] - 1` of `sources`.
    function _reverse(uint256[] memory outStart, uint256[] memory targets, uint256 k)
        private
        pure
        returns (uint256[] memory inStart, uint256[] memory sources)
    {
        uint256 m = outStart[k];
        inStart = new uint256[](k + 1);
        for (uint256 e = 0; e < m; ++e) {
            inStart[targets[e] + 1] += 1;
        }
        for (uint256 q = 0; q < k; ++q) {
            inStart[q + 1] += inStart[q];
        }
        uint256[] memory next = new uint256[](k);
        for (uint256 q = 0; q < k; ++q) {
            next[q] = inStart[q];
        }
        sources = new uint256[](m);
        for (uint256 p = 0; p < k; ++p) {
            for (uint256 e = outStart[p]; e < outStart[p + 1]; ++e) {
                uint256 q = targets[e];
                sources[next[q]] = p;
                next[q] += 1;
            }
        }
    }

    /// The members reachable from member 0 along the edges given by `start`
    /// and `adjacent`, member 0 included. A walk in breadth-first order, with
    /// a queue of at most `k` entries.
    function _reach(uint256[] memory start, uint256[] memory adjacent, uint256 k)
        private
        pure
        returns (bool[] memory seen)
    {
        seen = new bool[](k);
        uint256[] memory queue = new uint256[](k);
        seen[0] = true;
        uint256 head = 0;
        uint256 tail = 1;
        while (head < tail) {
            uint256 v = queue[head];
            head += 1;
            for (uint256 e = start[v]; e < start[v + 1]; ++e) {
                uint256 w = adjacent[e];
                if (!seen[w]) {
                    seen[w] = true;
                    queue[tail] = w;
                    tail += 1;
                }
            }
        }
    }

    // ---------------------------------------------------------------------
    // Callees (`FORMAT.md` sections 7.1 and 7.2)
    // ---------------------------------------------------------------------

    /// The live children of the node at offset `o`, at a live position, as
    /// section 7.1 gives them: `n` (0, 1 or 2) and their offsets `a` and `b`.
    function liveChildren(bytes memory g, uint256 o) internal pure returns (uint256 n, uint256 a, uint256 b) {
        uint8 tag = uint8(g[o]);
        if (tag == TAG_ANN || tag == TAG_LAM || tag == TAG_PRJ) {
            // Ann: x; Lam: f; Prj: h.
            return (1, child(g, o, 0), 0);
        }
        if (tag == TAG_LET || tag == TAG_APP || tag == TAG_TUP) {
            // Let: v if q is not Q0, and f. App: f, and x if q is not Q0.
            // Tup: a if q is not Q0, and b.
            uint256 always = tag == TAG_APP ? child(g, o, 0) : child(g, o, 1);
            if (uint8(g[o + 1]) == 0) return (1, always, 0);
            uint256 other = tag == TAG_APP ? child(g, o, 1) : child(g, o, 0);
            return (2, always, other);
        }
        if (tag == TAG_MAT || tag == TAG_MIN) {
            // Mat: h and m. Min: a and b.
            return (2, child(g, o, 0), child(g, o, 1));
        }
        if (tag == TAG_RWT) {
            // Rwt: e and f; P is dead.
            return (2, child(g, o, 0), child(g, o, 2));
        }
        // Typ, All, Sig and Eql: every child is dead. The other kinds have
        // no children.
        return (0, 0, 0);
    }

    /// For each member `p`, one more than the largest callee of `p`, or 0
    /// when `p` has no callee. So every callee of `p` is less than
    /// `bound[p]`, and `p` has a callee at a position `i` or more exactly
    /// when `bound[p] > i`.
    function calleeBounds(bytes memory g, Layout memory lay) internal pure returns (uint256[] memory bound) {
        bound = new uint256[](lay.k);
        Stack memory s = newStack();
        for (uint256 p = 0; p < lay.k; ++p) {
            bound[p] = _calleeBound(g, lay.bodyRoot[p], p, s);
        }
    }

    /// One more than the largest position `q`, other than `self`, of a tag
    /// 0x13 node at a live position of the term whose root is at `root`; 0
    /// when there is none. `s` holds the live nodes not read yet.
    function _calleeBound(bytes memory g, uint256 root, uint256 self, Stack memory s)
        private
        pure
        returns (uint256 bound)
    {
        s.size = 0;
        push(s, root);
        while (s.size > 0) {
            uint256 o = pop(s);
            if (uint8(g[o]) == TAG_REF_MEMBER) {
                uint256 q = u32At(g, o + 1);
                if (q != self && q + 1 > bound) bound = q + 1;
                continue;
            }
            (uint256 n, uint256 a, uint256 b) = liveChildren(g, o);
            if (n > 0) push(s, a);
            if (n > 1) push(s, b);
        }
    }

    // ---------------------------------------------------------------------
    // Check 6: the order (`FORMAT.md` sections 8.2 and 8.4)
    // ---------------------------------------------------------------------

    /// The placeholder encoding of member `p`: its flags byte, then the bytes
    /// of its range with the 4 position bytes of each tag 0x13 node written
    /// as zeros.
    function placeholder(bytes memory g, Layout memory lay, uint256 p) internal pure returns (bytes memory ph) {
        uint256 from = lay.start[p];
        uint256 to = lay.end[p];
        uint256 n = to - from;
        ph = new bytes(n + 1);
        ph[0] = bytes1(uint8(lay.flags[p]));
        assembly ("memory-safe") {
            mcopy(add(ph, 0x21), add(add(g, 0x20), from), n)
        }
        for (uint256 o = from; o < to; o += nodeSize(g, o)) {
            if (uint8(g[o]) == TAG_REF_MEMBER) {
                // The position bytes follow the tag; byte 0 of `ph` is the
                // flags byte.
                uint256 at = o - from + 2;
                ph[at] = 0;
                ph[at + 1] = 0;
                ph[at + 2] = 0;
                ph[at + 3] = 0;
            }
        }
    }

    /// Compares two placeholder encodings as section 8.2 does: -1 when `a` is
    /// smaller, 0 when they are equal, 1 when `a` is larger.
    function comparePlaceholders(bytes memory a, bytes memory b) internal pure returns (int256) {
        uint256 la = a.length;
        uint256 lb = b.length;
        uint256 n = la < lb ? la : lb;
        for (uint256 i = 0; i < n; i += 32) {
            uint256 wa;
            uint256 wb;
            assembly ("memory-safe") {
                wa := mload(add(add(a, 0x20), i))
                wb := mload(add(add(b, 0x20), i))
            }
            if (n - i < 32) {
                // Keep only the bytes before `n`.
                uint256 shift = (32 - (n - i)) * 8;
                wa >>= shift;
                wb >>= shift;
            }
            if (wa != wb) return wa < wb ? int256(-1) : int256(1);
        }
        if (la == lb) return 0;
        return la < lb ? int256(-1) : int256(1);
    }

    /// The order check of section 8.4. Returns code 0 when the order is the
    /// canonical order; otherwise `NOT_CANONICAL` or `TIED`, with the
    /// position `i` at which the check refuses.
    function checkOrder(bytes memory g, Layout memory lay) internal pure returns (uint8 code, uint256 at) {
        uint256 k = lay.k;
        uint256[] memory bound = calleeBounds(g, lay);
        bytes[] memory ph = new bytes[](k);
        for (uint256 p = 0; p < k; ++p) {
            ph[p] = placeholder(g, lay, p);
        }
        for (uint256 i = 0; i < k; ++i) {
            // Step 1: member i must be ready.
            if (bound[i] > i) return (NOT_CANONICAL, i);
            // Step 2: no ready member after i has a smaller placeholder
            // encoding, and none has an equal one.
            bool tied = false;
            for (uint256 j = i + 1; j < k; ++j) {
                if (bound[j] > i) continue;
                int256 c = comparePlaceholders(ph[j], ph[i]);
                if (c < 0) return (NOT_CANONICAL, i);
                if (c == 0) tied = true;
            }
            if (tied) return (TIED, i);
        }
        return (0, 0);
    }
}
