// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.38;

/// Builds the bytes of terms and groups as `FORMAT.md` sections 4 and 5
/// give them, for tests. A term is its nodes in post-order; `root` is the
/// byte size of its last node, the root, so that a parent can compute its
/// child distances.
library FormBuilder {
    struct Term {
        bytes b;
        uint256 root;
    }

    // Leaves.

    function leaf(bytes memory node) internal pure returns (Term memory) {
        return Term(node, node.length);
    }

    function var_(uint256 index) internal pure returns (Term memory) {
        return leaf(abi.encodePacked(hex"00", uint32(index)));
    }

    function key(bytes32 k) internal pure returns (Term memory) {
        return leaf(abi.encodePacked(hex"01", k));
    }

    function ref(uint256 position) internal pure returns (Term memory) {
        return leaf(abi.encodePacked(hex"13", uint32(position)));
    }

    function lab(bytes memory label) internal pure returns (Term memory) {
        return leaf(abi.encodePacked(hex"0d", uint32(label.length), label));
    }

    /// An `Enu` of one label.
    function enu(bytes memory label) internal pure returns (Term memory) {
        return leaf(abi.encodePacked(hex"0c", uint32(1), uint32(label.length), label));
    }

    /// An `Enu` of two labels.
    function enu2(bytes memory a, bytes memory b) internal pure returns (Term memory) {
        return leaf(abi.encodePacked(hex"0c", uint32(2), uint32(a.length), a, uint32(b.length), b));
    }

    function efq() internal pure returns (Term memory) {
        return leaf(hex"0f");
    }

    function rfl() internal pure returns (Term memory) {
        return leaf(hex"11");
    }

    // Nodes with children.

    /// A node whose fields are `pre` and then one child distance.
    function one(bytes1 tag, bytes memory pre, Term memory a) internal pure returns (Term memory) {
        bytes memory node = abi.encodePacked(tag, pre, uint32(a.root));
        return Term(bytes.concat(a.b, node), node.length);
    }

    /// A node whose fields are `pre` and then two child distances.
    function two(bytes1 tag, bytes memory pre, Term memory a, Term memory b) internal pure returns (Term memory) {
        bytes memory node = abi.encodePacked(tag, pre, uint32(b.b.length + a.root), uint32(b.root));
        return Term(bytes.concat(a.b, b.b, node), node.length);
    }

    /// A node with three child distances and no other field.
    function three(bytes1 tag, Term memory a, Term memory b, Term memory c) internal pure returns (Term memory) {
        bytes memory node = abi.encodePacked(
            tag, uint32(b.b.length + c.b.length + a.root), uint32(c.b.length + b.root), uint32(c.root)
        );
        return Term(bytes.concat(a.b, b.b, c.b, node), node.length);
    }

    function ann(Term memory x, Term memory t) internal pure returns (Term memory) {
        return two(0x02, "", x, t);
    }

    function let_(uint8 q, Term memory v, Term memory f) internal pure returns (Term memory) {
        return two(0x03, abi.encodePacked(q), v, f);
    }

    function typ(Term memory q) internal pure returns (Term memory) {
        return one(0x04, "", q);
    }

    /// `*2`: `Typ` of the label `Q2`.
    function typ2() internal pure returns (Term memory) {
        return typ(lab("Q2"));
    }

    function min(Term memory a, Term memory b) internal pure returns (Term memory) {
        return two(0x05, "", a, b);
    }

    function all(uint8 q, Term memory a, Term memory b) internal pure returns (Term memory) {
        return two(0x06, abi.encodePacked(q), a, b);
    }

    function lam(uint8 q, Term memory f) internal pure returns (Term memory) {
        return one(0x07, abi.encodePacked(q), f);
    }

    function app(uint8 q, Term memory f, Term memory x) internal pure returns (Term memory) {
        return two(0x08, abi.encodePacked(q), f, x);
    }

    function sig(uint8 q, Term memory a, Term memory b) internal pure returns (Term memory) {
        return two(0x09, abi.encodePacked(q), a, b);
    }

    function tup(uint8 q, Term memory a, Term memory b) internal pure returns (Term memory) {
        return two(0x0a, abi.encodePacked(q), a, b);
    }

    function prj(Term memory h) internal pure returns (Term memory) {
        return one(0x0b, "", h);
    }

    function mat(bytes memory label, Term memory h, Term memory m) internal pure returns (Term memory) {
        bytes memory node =
            abi.encodePacked(hex"0e", uint32(m.b.length + h.root), uint32(m.root), uint32(label.length), label);
        return Term(bytes.concat(h.b, m.b, node), node.length);
    }

    function eql(Term memory a, Term memory b, Term memory t) internal pure returns (Term memory) {
        return three(0x10, a, b, t);
    }

    function rwt(Term memory e, Term memory p, Term memory f) internal pure returns (Term memory) {
        return three(0x12, e, p, f);
    }

    // Groups.

    /// A group of the members with these flags, types and bodies, in this
    /// order.
    function group(uint8[] memory flags, Term[] memory types, Term[] memory bodies)
        internal
        pure
        returns (bytes memory g)
    {
        uint256 k = types.length;
        uint256 cursor = 5 + 9 * k;
        bytes memory header = abi.encodePacked(hex"01", uint32(k));
        bytes memory nodes = "";
        for (uint256 p = 0; p < k; ++p) {
            uint256 typeRoot = cursor + types[p].b.length - types[p].root;
            cursor += types[p].b.length;
            uint256 bodyRoot = cursor + bodies[p].b.length - bodies[p].root;
            cursor += bodies[p].b.length;
            header = abi.encodePacked(header, flags[p], uint32(typeRoot), uint32(bodyRoot));
            nodes = bytes.concat(nodes, types[p].b, bodies[p].b);
        }
        g = bytes.concat(header, nodes);
    }

    /// A group of one member that is not opaque.
    function group1(Term memory t, Term memory body) internal pure returns (bytes memory) {
        uint8[] memory flags = new uint8[](1);
        Term[] memory types = new Term[](1);
        Term[] memory bodies = new Term[](1);
        types[0] = t;
        bodies[0] = body;
        return group(flags, types, bodies);
    }

    /// A group of two members that are not opaque.
    function group2(Term memory t0, Term memory b0, Term memory t1, Term memory b1)
        internal
        pure
        returns (bytes memory)
    {
        uint8[] memory flags = new uint8[](2);
        Term[] memory types = new Term[](2);
        Term[] memory bodies = new Term[](2);
        types[0] = t0;
        bodies[0] = b0;
        types[1] = t1;
        bodies[1] = b1;
        return group(flags, types, bodies);
    }

    /// A group of three members that are not opaque, all of type `*2`.
    function group3(Term memory b0, Term memory b1, Term memory b2) internal pure returns (bytes memory) {
        uint8[] memory flags = new uint8[](3);
        Term[] memory types = new Term[](3);
        Term[] memory bodies = new Term[](3);
        types[0] = typ2();
        types[1] = typ2();
        types[2] = typ2();
        bodies[0] = b0;
        bodies[1] = b1;
        bodies[2] = b2;
        return group(flags, types, bodies);
    }
}
