// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.38;

/// Builds groups of one member for tests, node by node, in post-order.
/// Each function adds one node after the nodes added before it and returns
/// its offset in the node area; a child must be added before its parent.
/// The member's type is one `Rfl` node at offset 0 of the node area, and the
/// body is the last node added.
library Build {
    struct G {
        bytes nodes;
    }

    /// The offset of the node area of a group of one member: `5 + 9`.
    uint256 internal constant N0 = 14;

    function start() internal pure returns (G memory g) {
        g.nodes = hex"11";
    }

    /// The group, with `body` (an offset that a function of this library
    /// returned) as the root of the body.
    function group(G memory g, uint256 body) internal pure returns (bytes memory) {
        return bytes.concat(hex"0100000001", hex"00", bytes4(uint32(N0)), bytes4(uint32(N0 + body)), g.nodes);
    }

    function _add(G memory g, bytes memory node) private pure returns (uint256 o) {
        o = g.nodes.length;
        g.nodes = bytes.concat(g.nodes, node);
    }

    /// The child distance from the next node to the node at `child`.
    function _d(G memory g, uint256 child) private pure returns (uint32) {
        return uint32(g.nodes.length - child);
    }

    function var_(G memory g, uint256 i) internal pure returns (uint256) {
        return _add(g, abi.encodePacked(uint8(0x00), uint32(i)));
    }

    function refKey(G memory g, bytes32 key) internal pure returns (uint256) {
        return _add(g, abi.encodePacked(uint8(0x01), key));
    }

    function ann(G memory g, uint256 x, uint256 t) internal pure returns (uint256) {
        return _add(g, abi.encodePacked(uint8(0x02), _d(g, x), _d(g, t)));
    }

    function let_(G memory g, uint8 q, uint256 v, uint256 f) internal pure returns (uint256) {
        return _add(g, abi.encodePacked(uint8(0x03), q, _d(g, v), _d(g, f)));
    }

    function min(G memory g, uint256 a, uint256 b) internal pure returns (uint256) {
        return _add(g, abi.encodePacked(uint8(0x05), _d(g, a), _d(g, b)));
    }

    function lam(G memory g, uint8 q, uint256 f) internal pure returns (uint256) {
        return _add(g, abi.encodePacked(uint8(0x07), q, _d(g, f)));
    }

    function app(G memory g, uint8 q, uint256 f, uint256 x) internal pure returns (uint256) {
        return _add(g, abi.encodePacked(uint8(0x08), q, _d(g, f), _d(g, x)));
    }

    function tup(G memory g, uint8 q, uint256 a, uint256 b) internal pure returns (uint256) {
        return _add(g, abi.encodePacked(uint8(0x0A), q, _d(g, a), _d(g, b)));
    }

    function prj(G memory g, uint256 h) internal pure returns (uint256) {
        return _add(g, abi.encodePacked(uint8(0x0B), _d(g, h)));
    }

    function lab(G memory g, string memory k) internal pure returns (uint256) {
        return _add(g, abi.encodePacked(uint8(0x0D), uint32(bytes(k).length), k));
    }

    function mat(G memory g, string memory k, uint256 h, uint256 m) internal pure returns (uint256) {
        return _add(g, abi.encodePacked(uint8(0x0E), _d(g, h), _d(g, m), uint32(bytes(k).length), k));
    }

    function efq(G memory g) internal pure returns (uint256) {
        return _add(g, hex"0f");
    }

    function rfl(G memory g) internal pure returns (uint256) {
        return _add(g, hex"11");
    }

    function rwt(G memory g, uint256 e, uint256 p, uint256 f) internal pure returns (uint256) {
        return _add(g, abi.encodePacked(uint8(0x12), _d(g, e), _d(g, p), _d(g, f)));
    }

    function refPos(G memory g, uint256 position) internal pure returns (uint256) {
        return _add(g, abi.encodePacked(uint8(0x13), uint32(position)));
    }

    // ---- shapes that many tests use ----

    /// `(.k, ())`: `Tup Q1 (Lab k) (Lab "()")`.
    function result(G memory g, string memory k) internal pure returns (uint256) {
        uint256 a = lab(g, k);
        uint256 b = lab(g, "()");
        return tup(g, 1, a, b);
    }

    /// `Tup Q1 (Var i) (Lab "()")`.
    function resultOf(G memory g, uint256 i) internal pure returns (uint256) {
        uint256 a = var_(g, i);
        uint256 b = lab(g, "()");
        return tup(g, 1, a, b);
    }

    /// `λx0 => λx1 => leaf`, both lambdas at Q1.
    function two(G memory g, uint256 leaf) internal pure returns (uint256) {
        return lam(g, 1, lam(g, 1, leaf));
    }
}
