// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.38;

import {FormCodec} from "../src/FormCodec.sol";
import {LiveCheck} from "../src/LiveCheck.sol";
import {TestBase} from "./utils/TestBase.sol";
import {FormBuilder as B} from "./utils/FormBuilder.sol";
import {Vectors as V} from "./Vectors.sol";

/// Tests of the decoding and the checks of `FORMAT.md`, on the worked
/// examples and refusals of sections 13 to 15 and on groups built for each
/// rule.
contract FormCodecTest is TestBase {
    // ---------------------------------------------------------------------
    // Helpers
    // ---------------------------------------------------------------------

    function _decoded(bytes memory g) internal pure returns (FormCodec.Layout memory lay) {
        bool ok;
        uint256 at;
        (ok, at, lay) = FormCodec.decode(g);
        if (!ok) revert(string.concat("decode refused the group at ", _dec(at)));
    }

    function _decodeRefused(bytes memory g, uint256 at) internal pure {
        (bool ok, uint256 got,) = FormCodec.decode(g);
        assertTrue(!ok, "decode accepted the group; a refusal was expected");
        assertEq(got, at, "decode refusal position");
    }

    function _withByte(bytes memory src, uint256 i, uint8 v) internal pure returns (bytes memory g) {
        g = bytes.concat(src);
        g[i] = bytes1(v);
    }

    function _withU32(bytes memory src, uint256 at, uint32 v) internal pure returns (bytes memory g) {
        g = bytes.concat(src);
        bytes4 b = bytes4(v);
        for (uint256 i = 0; i < 4; ++i) {
            g[at + i] = b[i];
        }
    }

    function _withoutLast(bytes memory src, uint256 n) internal pure returns (bytes memory g) {
        g = bytes.concat(src);
        assembly ("memory-safe") {
            mstore(g, sub(mload(g), n))
        }
    }

    function _order(bytes memory g) internal pure returns (uint8 code, uint256 at) {
        return FormCodec.checkOrder(g, _decoded(g));
    }

    function _assertOrder(bytes memory g, uint8 code, uint256 at, string memory what) internal pure {
        (uint8 c, uint256 a) = _order(g);
        assertEq(c, code, string.concat(what, ": code"));
        assertEq(a, at, string.concat(what, ": position"));
    }

    // ---------------------------------------------------------------------
    // The shared vectors of vectors/checks.json
    // ---------------------------------------------------------------------

    /// The checks of `FORMAT.md` section 12.1 in their order, with the
    /// functions of this library and of `LiveCheck`, and with `held` as the
    /// stored keys. Returns the refusal code and position, or 0 and 0.
    function _checks(bytes memory g, bytes32[] memory held) internal pure returns (uint256, uint256) {
        (bool ok, uint256 at, FormCodec.Layout memory lay) = FormCodec.decode(g);
        if (!ok) return (FormCodec.DECODE, at);
        for (uint256 p = 0; p < lay.k; ++p) {
            if (lay.flags[p] != 0) return (FormCodec.OPAQUE, p);
        }
        for (uint256 o = lay.n0; o < g.length; o += FormCodec.nodeSize(g, o)) {
            if (FormCodec.tagAt(g, o) == FormCodec.TAG_REF_KEY && !_holds(held, FormCodec.keyAt(g, o))) {
                return (FormCodec.UNKNOWN_KEY, o);
            }
        }
        bool found;
        (found, at) = FormCodec.firstOpenMember(g, lay);
        if (found) return (FormCodec.NOT_CLOSED, at);
        (found, at) = FormCodec.firstOutsideComponent(g, lay);
        if (found) return (FormCodec.NOT_CANONICAL, at);
        uint8 code;
        (code, at) = FormCodec.checkOrder(g, lay);
        if (code != 0) return (code, at);
        (found, at) = LiveCheck.firstNotLive(g, lay);
        if (found) return (FormCodec.NOT_LIVE, at);
        return (0, 0);
    }

    function _holds(bytes32[] memory held, bytes32 key) internal pure returns (bool) {
        for (uint256 i = 0; i < held.length; ++i) {
            if (held[i] == key) return true;
        }
        return false;
    }

    /// Each vector of `CHECKS`, which the Rust tests also read: the checks
    /// give the vector's code and position.
    function test_shared_vectors() public view {
        string memory json = vm.readFile(CHECKS);
        uint256 n = 0;
        while (vm.keyExistsJson(json, vectorAt(n, ""))) {
            string memory name = vm.parseJsonString(json, vectorAt(n, ".name"));
            bytes memory g = vm.parseJsonBytes(json, vectorAt(n, ".group"));
            bytes32[] memory held = vm.parseJsonBytes32Array(json, vectorAt(n, ".stored"));
            (uint256 code, uint256 at) = _checks(g, held);
            assertEq(code, vm.parseJsonUint(json, vectorAt(n, ".code")), string.concat(name, ": code"));
            assertEq(at, vm.parseJsonUint(json, vectorAt(n, ".at")), string.concat(name, ": position"));
            n += 1;
        }
        assertTrue(n > 0, "the file has vectors");
    }

    // ---------------------------------------------------------------------
    // Worked example 1 (section 13)
    // ---------------------------------------------------------------------

    function test_example1_layout() public pure {
        bytes memory g = V.EXAMPLE1;
        assertEq(g.length, 201, "length");
        FormCodec.Layout memory lay = _decoded(g);
        assertEq(lay.k, 2, "k");
        assertEq(lay.n0, 23, "n0");
        assertEq(lay.flags[0], 0, "flags 0");
        assertEq(lay.flags[1], 0, "flags 1");
        assertEq(lay.typeRoot[0], 56, "type root 0");
        assertEq(lay.bodyRoot[0], 121, "body root 0");
        assertEq(lay.typeRoot[1], 145, "type root 1");
        assertEq(lay.bodyRoot[1], 191, "body root 1");
        assertEq(lay.start[0], 23, "start 0");
        assertEq(lay.bodyStart[0], 66, "body start 0");
        assertEq(lay.end[0], 138, "end 0");
        assertEq(lay.start[1], 138, "start 1");
        assertEq(lay.bodyStart[1], 150, "body start 1");
        assertEq(lay.end[1], 201, "end 1");
    }

    function test_layout_has_one_entry_for_each_member() public pure {
        FormCodec.Layout memory lay = _decoded(V.EXAMPLE1);
        assertEq(lay.flags.length, 2, "flags");
        assertEq(lay.typeRoot.length, 2, "type roots");
        assertEq(lay.bodyRoot.length, 2, "body roots");
        assertEq(lay.start.length, 2, "starts");
        assertEq(lay.bodyStart.length, 2, "body starts");
        assertEq(lay.end.length, 2, "ends");
    }

    function test_example1_keys() public pure {
        bytes32 h = FormCodec.groupHash(V.EXAMPLE1);
        assertEq(h, V.EXAMPLE1_HASH, "group hash");
        assertEq(FormCodec.keyOf(h, 0), V.EXAMPLE1_KEY0, "key 0");
        assertEq(FormCodec.keyOf(h, 1), V.EXAMPLE1_KEY1, "key 1");
        bytes32[] memory keys = FormCodec.keysOf(h, 2);
        assertEq(keys.length, 2, "number of keys");
        assertEq(keys[0], V.EXAMPLE1_KEY0, "keys 0");
        assertEq(keys[1], V.EXAMPLE1_KEY1, "keys 1");
    }

    function test_key_is_keccak_of_hash_and_u32() public pure {
        bytes32 h = keccak256("any group");
        for (uint256 p = 0; p < 300; p += 37) {
            assertEq(FormCodec.keyOf(h, p), keccak256(abi.encodePacked(h, uint32(p))), "key formula");
        }
        uint256 last = type(uint32).max;
        assertEq(FormCodec.keyOf(h, last), keccak256(abi.encodePacked(h, uint32(last))), "key of the last u32");
    }

    function test_example1_placeholders() public pure {
        bytes memory g = V.EXAMPLE1;
        FormCodec.Layout memory lay = _decoded(g);
        assertEq(FormCodec.placeholder(g, lay, 0), V.PLACEHOLDER_NAT_ARMS, "placeholder of Nat.arms");
        assertEq(FormCodec.placeholder(g, lay, 1), V.PLACEHOLDER_NAT, "placeholder of Nat");
        assertTrue(FormCodec.comparePlaceholders(V.PLACEHOLDER_NAT_ARMS, V.PLACEHOLDER_NAT) < 0, "Nat.arms is smaller");
    }

    function test_example1_passes_checks_4_to_6() public pure {
        bytes memory g = V.EXAMPLE1;
        FormCodec.Layout memory lay = _decoded(g);
        (bool found,) = FormCodec.firstOpenMember(g, lay);
        assertTrue(!found, "closed");
        (found,) = FormCodec.firstOutsideComponent(g, lay);
        assertTrue(!found, "one component");
        uint256[] memory bound = FormCodec.calleeBounds(g, lay);
        assertEq(bound[0], 0, "Nat.arms has no callee");
        assertEq(bound[1], 0, "Nat has no callee");
        _assertOrder(g, 0, 0, "canonical");
    }

    function test_example1_other_order_not_canonical() public pure {
        bytes memory g = V.EXAMPLE1_OTHER_ORDER;
        assertEq(g.length, 201, "length");
        bytes memory e = V.EXAMPLE1;
        FormCodec.Layout memory lay = _decoded(g);
        (bool found,) = FormCodec.firstOpenMember(g, lay);
        assertTrue(!found, "closed");
        (found,) = FormCodec.firstOutsideComponent(g, lay);
        assertTrue(!found, "one component");
        // The placeholder encodings do not depend on the position.
        FormCodec.Layout memory layE = _decoded(e);
        assertEq(FormCodec.placeholder(g, lay, 0), FormCodec.placeholder(e, layE, 1), "placeholder of Nat");
        assertEq(FormCodec.placeholder(g, lay, 1), FormCodec.placeholder(e, layE, 0), "placeholder of Nat.arms");
        _assertOrder(g, FormCodec.NOT_CANONICAL, 0, "other order");
    }

    function test_label_hashes() public pure {
        // The table of section 3.
        bytes32 unit = 0x861731d50c3880a2ca1994d5ec287b94b2f4bd832a67d3e41c08177bdd5674fe;
        bytes32 zero = 0x3983b4460d01879651d35150379070ca757b73fbb4d27d8b95411fbe423d6c71;
        bytes32 succ = 0xe72ba0b6e99c265e3bd152b67d9228743addf7b083f0bc95a51269b8cc0b3b4c;
        bytes memory g = V.EXAMPLE1;
        assertEq(FormCodec.labelHashAt(g, 121), zero, "Mat Zero at 121");
        assertEq(FormCodec.labelHashAt(g, 104), succ, "Mat Succ at 104");
        assertEq(FormCodec.labelHashAt(g, 44), keccak256("Q2"), "Lab Q2 at 44");
        assertEq(FormCodec.labelHashAt(V.EXAMPLE2, 99), unit, "Lab () at 99");
        assertEq(FormCodec.labelHashAt(V.EXAMPLE2, 90), zero, "Lab Zero at 90");
        assertEq(keccak256(""), 0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470, "no bytes");
    }

    function test_builder_writes_example1() public pure {
        // Nat.arms : ∀x0 : <Zero, Succ> -> *(.Q2) =
        //   λ{.Zero: <()>; λ{.Succ: Σx0 : Nat -> <()>; λ{}}}
        B.Term memory armsType = B.all(1, B.enu2("Zero", "Succ"), B.typ2());
        B.Term memory armsBody = B.mat("Zero", B.enu("()"), B.mat("Succ", B.sig(1, B.ref(1), B.enu("()")), B.efq()));
        // Nat : *(.Q2) = Σx0 : <Zero, Succ> -> (Nat.arms x0)
        B.Term memory natBody = B.sig(1, B.enu2("Zero", "Succ"), B.app(1, B.ref(0), B.var_(0)));
        assertEq(B.group2(armsType, armsBody, B.typ2(), natBody), V.EXAMPLE1, "example 1 bytes");
    }

    // ---------------------------------------------------------------------
    // Worked example 2 (section 14)
    // ---------------------------------------------------------------------

    function test_example2() public pure {
        bytes memory g = V.EXAMPLE2;
        assertEq(g.length, 291, "length");
        FormCodec.Layout memory lay = _decoded(g);
        assertEq(lay.k, 1, "k");
        assertEq(lay.typeRoot[0], 80, "type root");
        assertEq(lay.bodyRoot[0], 286, "body root");
        assertEq(FormCodec.tagAt(g, 14), FormCodec.TAG_REF_KEY, "tag at 14");
        assertEq(FormCodec.keyAt(g, 14), V.EXAMPLE1_KEY1, "key at 14");
        assertEq(FormCodec.keyAt(g, 47), V.EXAMPLE1_KEY1, "key at 47");
        bytes32 h = FormCodec.groupHash(g);
        assertEq(h, V.EXAMPLE2_HASH, "group hash");
        assertEq(FormCodec.keyOf(h, 0), V.EXAMPLE2_KEY0, "key 0");
        (bool found,) = FormCodec.firstOpenMember(g, lay);
        assertTrue(!found, "closed");
        (found,) = FormCodec.firstOutsideComponent(g, lay);
        assertTrue(!found, "one component");
        // The call to itself is live, but a member is never its own callee.
        assertEq(FormCodec.calleeBounds(g, lay)[0], 0, "no callee");
        _assertOrder(g, 0, 0, "canonical");
    }

    // ---------------------------------------------------------------------
    // Decoding (section 6)
    // ---------------------------------------------------------------------

    function test_decode_section15_refusals() public pure {
        _decodeRefused(_withByte(V.EXAMPLE1, 0, 0x02), 0);
        _decodeRefused(_withoutLast(V.EXAMPLE1, 1), 191);
    }

    function test_decode_step1_to_step4() public pure {
        _decodeRefused("", 0);
        _decodeRefused(hex"00", 0);
        _decodeRefused(hex"01", 1);
        _decodeRefused(hex"01000000", 1);
        // Fewer than 5 bytes: refused at 1, whatever bytes 1 to 3 hold.
        _decodeRefused(hex"01000001", 1);
        _decodeRefused(hex"01ffffff", 1);
        _decodeRefused(hex"0100000000", 1);
        _decodeRefused(hex"0100000001", 5);
        _decodeRefused(hex"0100000001000000000e0000", 5);
        // k = 2^32 - 1: the member table does not fit.
        _decodeRefused(hex"01ffffffff00", 5);
        _decodeRefused(_withByte(V.EXAMPLE1, 5, 0x02), 5);
        _decodeRefused(_withByte(V.EXAMPLE1, 14, 0xff), 14);
        // Step 4 runs before the nodes are read.
        _decodeRefused(_withByte(_withByte(V.EXAMPLE1, 14, 0x02), 23, 0x14), 14);
    }

    function test_decode_step5_tags() public pure {
        _decodeRefused(_withByte(V.EXAMPLE1, 23, 0x14), 23);
        _decodeRefused(_withByte(V.EXAMPLE1, 23, 0x15), 23);
        _decodeRefused(_withByte(V.EXAMPLE1, 23, 0xff), 23);
        _decodeRefused(_withByte(V.EXAMPLE1, 103, 0x16), 103);
    }

    function test_decode_step5_bounds() public pure {
        // The label length of the `Lab` at 44 goes past the end.
        _decodeRefused(_withU32(V.EXAMPLE1, 45, 0xffffffff), 44);
        // The `Enu` at 23 says 3 labels; the third length field reads the
        // bytes of the node at 44, which go past the end.
        _decodeRefused(_withU32(V.EXAMPLE1, 24, 3), 23);
        // The `Enu` at 23 says 2^32 - 1 labels.
        _decodeRefused(_withU32(V.EXAMPLE1, 24, 0xffffffff), 23);
        // The label of the `Mat` at 121 (the last node of member 0) is
        // longer than the rest of the group.
        _decodeRefused(_withU32(V.EXAMPLE1, 130, 0x01000000), 121);
        // Cut inside the fields of a fixed-size node: the `App` at 181 and
        // the `Var` at 176.
        _decodeRefused(_withoutLast(V.EXAMPLE1, 11), 181);
        _decodeRefused(_withoutLast(V.EXAMPLE1, 21), 176);
        // Cut after the `App` at 181: every node fits, but S has 5 entries
        // (step 6), so the refusal is at the end, 191.
        _decodeRefused(_withoutLast(V.EXAMPLE1, 10), 191);
    }

    function test_decode_step5_quantity_position_distance() public pure {
        // Quantity byte of the `All` at 56.
        _decodeRefused(_withByte(V.EXAMPLE1, 57, 0x03), 56);
        assertTrue(_decodes(_withByte(V.EXAMPLE1, 57, 0x02)), "quantity 2 decodes");
        assertTrue(_decodes(_withByte(V.EXAMPLE1, 57, 0x00)), "quantity 0 decodes");
        // Position of the tag 0x13 node at 77 is k.
        _decodeRefused(_withU32(V.EXAMPLE1, 78, 2), 77);
        // Child distance of the `Typ` at 51 is 6, not 7.
        _decodeRefused(_withU32(V.EXAMPLE1, 52, 6), 51);
        // Second child distance of the `All` at 56 is 4, not 5.
        _decodeRefused(_withU32(V.EXAMPLE1, 62, 4), 56);
        // A `Typ` as the first node: no child in S.
        _decodeRefused(hex"0100000001000000000e0000000f0400000001", 14);
    }

    function test_decode_step6() public pure {
        // One more tree at the end: S has 5 entries.
        _decodeRefused(bytes.concat(V.EXAMPLE1, hex"0f"), 202);
        // Type field of member 1 is 146.
        _decodeRefused(_withU32(V.EXAMPLE1, 15, 146), 15);
        // Body field of member 0 is 122.
        _decodeRefused(_withU32(V.EXAMPLE1, 10, 122), 10);
        // Both: member 0 is checked first.
        _decodeRefused(_withU32(_withU32(V.EXAMPLE1, 15, 146), 10, 122), 10);
        // No nodes.
        _decodeRefused(hex"0100000001000000000e0000000f", 14);
    }

    function test_decode_smallest_group() public pure {
        // One member, type `λ{}` at 14, body `λ{}` at 15.
        bytes memory g = hex"0100000001000000000e0000000f0f0f";
        FormCodec.Layout memory lay = _decoded(g);
        assertEq(lay.typeRoot[0], 14, "type root");
        assertEq(lay.bodyRoot[0], 15, "body root");
        assertEq(lay.end[0], 16, "end");
        _assertOrder(g, 0, 0, "canonical");
    }

    function test_decode_accepts_any_label_bytes() public pure {
        // An empty label, and bytes that are not UTF-8.
        assertTrue(_decodes(B.group1(B.efq(), B.lab(""))), "empty label");
        assertTrue(_decodes(B.group1(B.efq(), B.lab(hex"ff00fe"))), "other bytes");
        assertTrue(_decodes(B.group1(B.efq(), B.leaf(hex"0c00000000"))), "Enu of no labels");
    }

    function _decodes(bytes memory g) internal pure returns (bool ok) {
        (ok,,) = FormCodec.decode(g);
    }

    // ---------------------------------------------------------------------
    // Check 4: not closed
    // ---------------------------------------------------------------------

    function _open(B.Term memory body) internal pure returns (bool found) {
        bytes memory g = B.group1(B.efq(), body);
        (found,) = FormCodec.firstOpenMember(g, _decoded(g));
    }

    function test_closed_section15() public pure {
        bytes memory g = V.OPEN_BODY;
        assertEq(g.length, 31, "length");
        (bool found, uint256 p) = FormCodec.firstOpenMember(g, _decoded(g));
        assertTrue(found, "open");
        assertEq(p, 0, "position");
    }

    function test_closed_binders() public pure {
        assertTrue(_open(B.var_(0)), "Var 0 alone");
        assertTrue(!_open(B.lam(1, B.var_(0))), "Lam binds one");
        assertTrue(_open(B.lam(1, B.var_(1))), "Lam binds only one");
        assertTrue(!_open(B.lam(1, B.lam(0, B.var_(1)))), "two Lams");
        assertTrue(_open(B.lam(1, B.lam(0, B.var_(2)))), "two Lams, index 2");
        assertTrue(_open(B.lam(1, B.var_(type(uint32).max))), "largest index");
        assertTrue(!_open(B.let_(1, B.efq(), B.var_(0))), "Let binds in f");
        assertTrue(_open(B.let_(1, B.var_(0), B.efq())), "Let does not bind in v");
        assertTrue(!_open(B.all(1, B.efq(), B.var_(0))), "All binds in B");
        assertTrue(_open(B.all(1, B.var_(0), B.efq())), "All does not bind in A");
        assertTrue(!_open(B.sig(1, B.efq(), B.var_(0))), "Sig binds in B");
        assertTrue(_open(B.sig(1, B.var_(0), B.efq())), "Sig does not bind in A");
        assertTrue(!_open(B.rwt(B.efq(), B.var_(1), B.efq())), "Rwt binds two in P");
        assertTrue(_open(B.rwt(B.efq(), B.var_(2), B.efq())), "Rwt binds only two in P");
        assertTrue(_open(B.rwt(B.var_(0), B.efq(), B.efq())), "Rwt does not bind in e");
        assertTrue(_open(B.rwt(B.efq(), B.efq(), B.var_(0))), "Rwt does not bind in f");
        assertTrue(_open(B.ann(B.efq(), B.var_(0))), "the type of an Ann in a body is checked");
        assertTrue(_open(B.mat("x", B.var_(0), B.efq())), "Mat binds nothing");
        assertTrue(_open(B.prj(B.var_(0))), "Prj binds nothing");
        assertTrue(_open(B.typ(B.var_(0))), "Typ binds nothing");
        assertTrue(_open(B.eql(B.efq(), B.efq(), B.var_(0))), "Eql binds nothing");
        assertTrue(!_open(B.lam(1, B.app(1, B.var_(0), B.lam(2, B.var_(1))))), "nested");
        assertTrue(_open(B.lam(1, B.app(1, B.lam(2, B.var_(0)), B.var_(1)))), "the second child of App");
    }

    function test_closed_type_not_checked() public pure {
        bytes memory g = B.group1(B.var_(0), B.efq());
        (bool found,) = FormCodec.firstOpenMember(g, _decoded(g));
        assertTrue(!found, "a free variable in the type is not refused");
    }

    function test_closed_first_open_member() public pure {
        bytes memory g = B.group2(B.typ2(), B.efq(), B.typ2(), B.lam(1, B.var_(1)));
        (bool found, uint256 p) = FormCodec.firstOpenMember(g, _decoded(g));
        assertTrue(found, "open");
        assertEq(p, 1, "position");
        g = B.group2(B.typ2(), B.var_(3), B.typ2(), B.var_(0));
        (found, p) = FormCodec.firstOpenMember(g, _decoded(g));
        assertEq(p, 0, "the first in position order");
    }

    // ---------------------------------------------------------------------
    // Check 5: one component
    // ---------------------------------------------------------------------

    function _outside(bytes memory g) internal pure returns (bool found, uint256 p) {
        return FormCodec.firstOutsideComponent(g, _decoded(g));
    }

    function test_component_section15() public pure {
        bytes memory g = V.TWO_COMPONENTS;
        assertEq(g.length, 113, "length");
        (bool found, uint256 p) = _outside(g);
        assertTrue(found, "two components");
        assertEq(p, 1, "position");
    }

    function test_component_one_member() public pure {
        (bool found,) = _outside(hex"0100000001000000000e0000000f0f0f");
        assertTrue(!found, "a group of one member");
    }

    function test_component_cases() public pure {
        B.Term memory e = B.enu("()");
        // 0 -> 1 -> 2, and nothing back to 0: member 1 cannot reach 0.
        (bool found, uint256 p) = _outside(B.group3(B.sig(1, B.ref(1), e), B.sig(1, B.ref(2), e), e));
        assertTrue(found, "a path with no way back");
        assertEq(p, 1, "position, path");
        // 0 -> 1 -> 2 -> 0.
        (found,) = _outside(B.group3(B.sig(1, B.ref(1), e), B.sig(1, B.ref(2), e), B.sig(1, B.ref(0), e)));
        assertTrue(!found, "a cycle of three");
        // 0 <-> 1, and 0 -> 2: member 2 cannot reach 0.
        (found, p) =
            _outside(B.group3(B.sig(1, B.ref(1), B.sig(1, B.ref(2), e)), B.sig(1, B.ref(0), e), B.sig(1, B.ref(2), e)));
        assertTrue(found, "member 2 cannot reach 0");
        assertEq(p, 2, "position, no way back from 2");
        // 0 <-> 1, and 2 -> 0: member 2 is not reachable from 0.
        (found, p) = _outside(B.group3(B.sig(1, B.ref(1), e), B.sig(1, B.ref(0), e), B.sig(1, B.ref(0), e)));
        assertTrue(found, "member 2 is not reachable");
        assertEq(p, 2, "position, not reachable");
        // References in types count, live or dead: 0 names 1 in its type.
        (found,) = _outside(B.group2(B.sig(1, B.ref(1), B.typ2()), e, B.typ2(), B.app(1, B.ref(0), e)));
        assertTrue(!found, "a reference in a type is an edge");
    }

    // ---------------------------------------------------------------------
    // Callees (sections 7.1 and 7.2)
    // ---------------------------------------------------------------------

    /// The callee bound of member 0, in a group whose member 1 is `<a>`.
    function _bound(B.Term memory body) internal pure returns (uint256) {
        bytes memory g = B.group2(B.typ2(), body, B.typ2(), B.enu("a"));
        return FormCodec.calleeBounds(g, _decoded(g))[0];
    }

    function test_callees_live_positions() public pure {
        assertEq(_bound(B.ref(1)), 2, "the body root");
        assertEq(_bound(B.ref(0)), 0, "a reference to itself");
        assertEq(_bound(B.app(0, B.lab("x"), B.ref(1))), 0, "App Q0: x is dead");
        assertEq(_bound(B.app(1, B.lab("x"), B.ref(1))), 2, "App Q1: x is live");
        assertEq(_bound(B.app(2, B.lab("x"), B.ref(1))), 2, "App Q2: x is live");
        assertEq(_bound(B.app(0, B.ref(1), B.lab("x"))), 2, "App: f is live");
        assertEq(_bound(B.ann(B.ref(1), B.lab("x"))), 2, "Ann: x is live");
        assertEq(_bound(B.ann(B.lab("x"), B.ref(1))), 0, "Ann: T is dead");
        assertEq(_bound(B.let_(0, B.ref(1), B.lab("x"))), 0, "Let Q0: v is dead");
        assertEq(_bound(B.let_(1, B.ref(1), B.lab("x"))), 2, "Let Q1: v is live");
        assertEq(_bound(B.let_(0, B.lab("x"), B.ref(1))), 2, "Let: f is live");
        assertEq(_bound(B.tup(0, B.ref(1), B.lab("x"))), 0, "Tup Q0: a is dead");
        assertEq(_bound(B.tup(2, B.ref(1), B.lab("x"))), 2, "Tup Q2: a is live");
        assertEq(_bound(B.tup(0, B.lab("x"), B.ref(1))), 2, "Tup: b is live");
        assertEq(_bound(B.lam(0, B.ref(1))), 2, "Lam: f is live");
        assertEq(_bound(B.prj(B.ref(1))), 2, "Prj: h is live");
        assertEq(_bound(B.mat("x", B.ref(1), B.efq())), 2, "Mat: h is live");
        assertEq(_bound(B.mat("x", B.efq(), B.ref(1))), 2, "Mat: m is live");
        assertEq(_bound(B.min(B.lab("x"), B.ref(1))), 2, "Min: b is live");
        assertEq(_bound(B.min(B.ref(1), B.lab("x"))), 2, "Min: a is live");
        assertEq(_bound(B.rwt(B.ref(1), B.lab("x"), B.lab("x"))), 2, "Rwt: e is live");
        assertEq(_bound(B.rwt(B.lab("x"), B.ref(1), B.lab("x"))), 0, "Rwt: P is dead");
        assertEq(_bound(B.rwt(B.lab("x"), B.lab("x"), B.ref(1))), 2, "Rwt: f is live");
        assertEq(_bound(B.typ(B.ref(1))), 0, "Typ: dead");
        assertEq(_bound(B.all(1, B.ref(1), B.lab("x"))), 0, "All: dead");
        assertEq(_bound(B.sig(1, B.lab("x"), B.ref(1))), 0, "Sig: dead");
        assertEq(_bound(B.eql(B.ref(1), B.lab("x"), B.lab("x"))), 0, "Eql: dead");
        assertEq(_bound(B.sig(1, B.app(1, B.ref(1), B.efq()), B.efq())), 0, "a live form under a dead node");
        assertEq(_bound(B.lam(1, B.app(0, B.var_(0), B.lam(1, B.ref(1))))), 0, "under the x of App Q0");
        assertEq(_bound(B.app(1, B.ref(0), B.ref(1))), 2, "itself and member 1");
    }

    function test_callees_largest() public pure {
        bytes memory g = B.group3(B.app(1, B.ref(2), B.ref(1)), B.enu("a"), B.enu("b"));
        uint256[] memory bound = FormCodec.calleeBounds(g, _decoded(g));
        assertEq(bound[0], 3, "largest callee is 2");
        assertEq(bound[1], 0, "no callee");
        assertEq(bound[2], 0, "no callee");
    }

    // ---------------------------------------------------------------------
    // Check 6: the order (sections 8.2 and 8.4)
    // ---------------------------------------------------------------------

    function test_order_section15() public pure {
        assertEq(V.LATE_CALLEE.length, 95, "length, late callee");
        assertEq(V.TIED_PAIR.length, 99, "length, tied pair");
        _assertOrder(V.LATE_CALLEE, FormCodec.NOT_CANONICAL, 0, "late callee");
        _assertOrder(V.TIED_PAIR, FormCodec.TIED, 0, "tied pair");
    }

    /// The example at the end of section 8.4: three members with no callees,
    /// placeholder encodings A < B, each naming the next in a cycle.
    function _three(bytes memory l0, bytes memory l1, bytes memory l2) internal pure returns (bytes memory) {
        return B.group3(B.sig(1, B.ref(1), B.enu(l0)), B.sig(1, B.ref(2), B.enu(l1)), B.sig(1, B.ref(0), B.enu(l2)));
    }

    function test_order_section8_example() public pure {
        _assertOrder(_three("a", "b", "b"), FormCodec.TIED, 1, "[A, B, B]");
        _assertOrder(_three("b", "a", "b"), FormCodec.NOT_CANONICAL, 0, "[B, A, B]");
        _assertOrder(_three("b", "b", "a"), FormCodec.NOT_CANONICAL, 0, "[B, B, A]");
        _assertOrder(_three("a", "b", "c"), 0, 0, "[A, B, C]");
        _assertOrder(_three("a", "c", "b"), FormCodec.NOT_CANONICAL, 1, "[A, C, B]");
    }

    function test_order_callee_first() public pure {
        // Member A makes a live call to member B; B names A only in its
        // type. B has the larger placeholder encoding, but A is not ready
        // until B is placed.
        // [B, A]: B = <x> of type Σ A -> <()>; A = (B .a) of type *2.
        B.Term memory typeOfB = B.sig(1, B.ref(1), B.enu("()"));
        B.Term memory bodyOfA = B.app(1, B.ref(0), B.lab("a"));
        _assertOrder(B.group2(typeOfB, B.enu("z"), B.typ2(), bodyOfA), 0, 0, "[B, A]");
        // [A, B]: A calls a member after it.
        typeOfB = B.sig(1, B.ref(0), B.enu("()"));
        bodyOfA = B.app(1, B.ref(1), B.lab("a"));
        _assertOrder(B.group2(B.typ2(), bodyOfA, typeOfB, B.enu("z")), FormCodec.NOT_CANONICAL, 0, "[A, B]");
    }

    function test_order_opaque_flag_is_compared() public pure {
        // Two members equal but for the flags byte: the one with flags 0 is
        // smaller, so it comes first, and they are not tied.
        uint8[] memory flags = new uint8[](2);
        B.Term[] memory types = new B.Term[](2);
        B.Term[] memory bodies = new B.Term[](2);
        types[0] = B.typ2();
        types[1] = B.typ2();
        bodies[0] = B.sig(1, B.ref(1), B.enu("()"));
        bodies[1] = B.sig(1, B.ref(0), B.enu("()"));
        flags[1] = 1;
        _assertOrder(B.group(flags, types, bodies), 0, 0, "flags 0 first");
        flags[0] = 1;
        flags[1] = 0;
        _assertOrder(B.group(flags, types, bodies), FormCodec.NOT_CANONICAL, 0, "flags 1 first");
    }

    function test_order_positions_above_255() public pure {
        // 258 members of type `*2`, none with a callee. Member 0 names
        // member 1 and member 1 names member 257, each at a dead position,
        // with the same other bytes. All 4 position bytes are written as
        // zeros, so the two placeholder encodings are equal and the group is
        // tied at step 0. The other members have a larger label.
        uint256 k = 258;
        uint8[] memory flags = new uint8[](k);
        B.Term[] memory types = new B.Term[](k);
        B.Term[] memory bodies = new B.Term[](k);
        for (uint256 p = 0; p < k; ++p) {
            uint256 named = p == 0 ? 1 : (p == 1 ? 257 : 0);
            types[p] = B.typ2();
            bodies[p] = B.sig(1, B.ref(named), B.enu(p < 2 ? bytes("a") : bytes("b")));
        }
        bytes memory g = B.group(flags, types, bodies);
        FormCodec.Layout memory lay = _decoded(g);
        assertEq(FormCodec.placeholder(g, lay, 0), FormCodec.placeholder(g, lay, 1), "positions 1 and 257");
        _assertOrder(g, FormCodec.TIED, 0, "tied at 0");
    }

    function test_compare_placeholders() public pure {
        assertTrue(FormCodec.comparePlaceholders("", "") == 0, "empty");
        assertTrue(FormCodec.comparePlaceholders("", hex"00") < 0, "a prefix is smaller");
        assertTrue(FormCodec.comparePlaceholders(hex"00", "") > 0, "a longer one is larger");
        assertTrue(FormCodec.comparePlaceholders(hex"0001", hex"0100") < 0, "first byte decides");
        assertTrue(FormCodec.comparePlaceholders(hex"01", hex"0001ff") > 0, "first byte decides over length");
        bytes memory a = new bytes(70);
        bytes memory b = new bytes(70);
        assertTrue(FormCodec.comparePlaceholders(a, b) == 0, "equal, 70 bytes");
        b[69] = 0x01;
        assertTrue(FormCodec.comparePlaceholders(a, b) < 0, "last byte");
        assertTrue(FormCodec.comparePlaceholders(b, a) > 0, "last byte, reversed");
        a[32] = 0x01;
        assertTrue(FormCodec.comparePlaceholders(a, b) > 0, "byte 32 decides");
        bytes memory c = new bytes(64);
        assertTrue(FormCodec.comparePlaceholders(c, new bytes(65)) < 0, "a prefix of a full word");
        // The bytes after the end of the shorter one are not compared.
        bytes memory d = new bytes(3);
        bytes memory f = hex"000000ff";
        assertTrue(FormCodec.comparePlaceholders(d, f) < 0, "3 zero bytes before 000000ff");
    }

    function test_compare_placeholders_ignores_memory_after_their_ends() public pure {
        // Each `a` below is followed in memory by the byte 0xff, which is not
        // one of its bytes.
        bytes memory a = _withoutLast(hex"00000000000000000000000000000000000000000000000000000000000000ff", 1);
        bytes memory b = new bytes(31);
        assertEq(a.length, 31, "31 bytes");
        assertTrue(FormCodec.comparePlaceholders(a, b) == 0, "equal, 31 bytes");
        assertTrue(FormCodec.comparePlaceholders(b, a) == 0, "equal, 31 bytes, reversed");
        a = _withoutLast(hex"00ff", 1);
        assertTrue(FormCodec.comparePlaceholders(a, hex"0000") < 0, "a prefix is smaller");
        assertTrue(FormCodec.comparePlaceholders(hex"0000", a) > 0, "a prefix is smaller, reversed");
    }

    function test_u32At_edges_ignore_memory_after_end() public pure {
        bytes memory g = hex"112233445566778899aabbccddeeff00102030405060708090a0b0c0d0e0f0fe";
        // Allocate non-zero words directly after `g` to confirm `u32At` reads
        // the right bytes at every offset, including `0` and `g.length - 4`.
        bytes memory after_ = hex"ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff";
        assertEq(after_.length, 32, "sentinel allocated");
        assertEq(g.length, 32, "32-byte aligned array");
        assertEq(FormCodec.u32At(g, 0), 0x11223344, "at 0");
        assertEq(FormCodec.u32At(g, 1), 0x22334455, "at 1");
        assertEq(FormCodec.u32At(g, 16), 0x10203040, "at 16");
        assertEq(FormCodec.u32At(g, 28), 0xd0e0f0fe, "at length - 4");
        bytes memory small = hex"a1b2c3d4";
        assertEq(FormCodec.u32At(small, 0), 0xa1b2c3d4, "4-byte array at 0");
    }

    function _u32AtVoid(uint256 at, uint256 expected) external pure {
        bytes memory g = new bytes(32);
        g[0] = 0x11;
        g[1] = 0x22;
        g[2] = 0x33;
        g[3] = 0x44;
        g[28] = 0xd0;
        g[29] = 0xe0;
        g[30] = 0xf0;
        g[31] = 0xfe;
        if (FormCodec.u32At(g, at) != expected) revert();
    }

    function test_u32At_does_not_expand_memory_past_end() public view {
        // Reading `g`'s last four bytes runs the same opcodes as reading offset
        // 0; touching memory past `g` would expand memory and add gas.
        this._u32AtVoid(0, 0x11223344);
        uint256 gasAt0 = vm.lastCallGas().gasTotalUsed;
        this._u32AtVoid(28, 0xd0e0f0fe);
        uint256 gasAt28 = vm.lastCallGas().gasTotalUsed;
        assertEq(gasAt28, gasAt0, "u32At at length - 4 expands no extra memory");
    }

    /// A group of `k` members, each of type `λ{}`. The body of member 0 is a
    /// tag 0x13 node with position `named`; every other body is `λ{}`.
    function _manyMembers(uint256 k, uint256 named) internal pure returns (bytes memory g) {
        uint256 n0 = 5 + 9 * k;
        g = new bytes(n0 + 6 + 2 * (k - 1));
        g[0] = 0x01;
        _putU32(g, 1, k);
        _putU32(g, 6, n0);
        _putU32(g, 10, n0 + 1);
        g[n0] = 0x0f;
        g[n0 + 1] = 0x13;
        _putU32(g, n0 + 2, named);
        for (uint256 p = 1; p < k; ++p) {
            uint256 t = n0 + 6 + 2 * (p - 1);
            _putU32(g, 5 + 9 * p + 1, t);
            _putU32(g, 5 + 9 * p + 5, t + 1);
            g[t] = 0x0f;
            g[t + 1] = 0x0f;
        }
    }

    function _putU32(bytes memory g, uint256 at, uint256 v) internal pure {
        assembly ("memory-safe") {
            let p := add(add(g, 0x20), at)
            mstore8(p, shr(24, v))
            mstore8(add(p, 1), shr(16, v))
            mstore8(add(p, 2), shr(8, v))
            mstore8(add(p, 3), v)
        }
    }

    /// The fields of a layout that `placeholder` reads, for member 0 of a
    /// group of `_manyMembers`: its flags, the start and the end of its
    /// range.
    function _member0Layout(uint256 k) internal pure returns (FormCodec.Layout memory lay) {
        uint256 n0 = 5 + 9 * k;
        lay.k = k;
        lay.n0 = n0;
        lay.flags = new uint256[](1);
        lay.start = new uint256[](1);
        lay.end = new uint256[](1);
        lay.start[0] = n0;
        lay.end[0] = n0 + 6;
    }

    function test_placeholder_positions_above_65535() public pure {
        // In a small group, decode gives member 0 the fields of
        // `_member0Layout`.
        bytes memory small = _manyMembers(3, 2);
        FormCodec.Layout memory lay = _decoded(small);
        FormCodec.Layout memory given = _member0Layout(3);
        assertEq(lay.flags[0], given.flags[0], "flags");
        assertEq(lay.start[0], given.start[0], "start");
        assertEq(lay.end[0], given.end[0], "end");
        assertEq(FormCodec.placeholder(small, lay, 0), hex"000f1300000000", "placeholder, 3 members");
        // 65,537 members: member 0 names member 65,536, whose position has
        // the bytes 00 01 00 00. All 4 position bytes are written as zeros.
        // The decoded layout of so many members takes more memory than the
        // gas of a test allows, so the fields are given.
        bytes memory g = _manyMembers(65537, 65536);
        assertEq(FormCodec.placeholder(g, _member0Layout(65537), 0), hex"000f1300000000", "placeholder of member 0");
    }

    // ---------------------------------------------------------------------
    // Check 7: the live check (section 12.1, check 7, and section 12.2)
    // ---------------------------------------------------------------------

    /// Check 7 on a group of one member of type `*2` with this body: true
    /// when the member passes.
    function _live(B.Term memory body) internal pure returns (bool) {
        bytes memory g = B.group1(B.typ2(), body);
        (bool found,) = LiveCheck.firstNotLive(g, _decoded(g));
        return !found;
    }

    /// `λ{(,): λ{.S: λ{(,): λp λu => call}; λ{}}}`: a pair whose first part
    /// is the tag `S`, and whose second part is the pair of the fields p and
    /// u. In `call`, p is `Var 1` and u is `Var 0`.
    function _onSucc(B.Term memory call) internal pure returns (B.Term memory) {
        return B.prj(B.mat("S", B.prj(B.lam(1, B.lam(1, call))), B.efq()));
    }

    /// `f v`, a call of member 0 on one argument.
    function _self(B.Term memory arg) internal pure returns (B.Term memory) {
        return B.app(1, B.ref(0), arg);
    }

    function test_live_examples() public pure {
        bytes memory g = V.EXAMPLE1;
        (bool found,) = LiveCheck.firstNotLive(g, _decoded(g));
        assertTrue(!found, "example 1");
        // The reference of `Nat.double` to itself is a call on a field of
        // its argument.
        g = V.EXAMPLE2;
        (found,) = LiveCheck.firstNotLive(g, _decoded(g));
        assertTrue(!found, "example 2");
    }

    function test_live_allows() public pure {
        assertTrue(LiveCheck.allows(0, 0), "Q0, 0 uses");
        assertTrue(!LiveCheck.allows(0, 1), "Q0, 1 use");
        assertTrue(LiveCheck.allows(1, 1), "Q1, 1 use");
        assertTrue(!LiveCheck.allows(1, 2), "Q1, 2 uses");
        assertTrue(LiveCheck.allows(2, 2), "Q2, 2 uses");
        assertTrue(LiveCheck.allows(2, 0), "Q2, 0 uses");
    }

    function test_live_uses() public pure {
        B.Term memory x = B.var_(0);
        assertTrue(_live(B.lam(1, x)), "lam1 x => x");
        assertTrue(!_live(B.lam(1, B.tup(1, x, x))), "lam1 x => (x, x)");
        assertTrue(_live(B.lam(2, B.tup(1, x, x))), "lam2 x => (x, x)");
        assertTrue(!_live(B.lam(0, x)), "lam0 x => x");
        assertTrue(_live(B.lam(0, B.tup(0, x, B.lab("a")))), "lam0: the a of Tup Q0 is dead");
        assertTrue(_live(B.lam(0, B.app(0, B.lab("f"), x))), "lam0: the x of App Q0 is dead");
        assertTrue(_live(B.lam(1, B.ann(x, x))), "lam1: the T of Ann is dead");
        assertTrue(_live(B.lam(0, B.sig(1, x, B.var_(1)))), "lam0: Sig is dead");
        assertTrue(_live(B.lam(0, B.rwt(B.lab("e"), B.var_(2), B.lab("f")))), "lam0: the P of Rwt is dead");
        assertTrue(!_live(B.lam(1, B.min(x, x))), "lam1: Min adds");
        assertTrue(!_live(B.lam(1, B.rwt(x, B.lab("P"), x))), "lam1: e and f of Rwt add");
        assertTrue(!_live(B.lam(1, B.mat("a", x, B.mat("b", x, B.efq())))), "lam1: the arms of a match add up");
        assertTrue(!_live(B.let_(1, B.lab("a"), B.tup(1, x, x))), "Let Q1, used twice");
        assertTrue(_live(B.let_(2, B.lab("a"), B.tup(1, x, x))), "Let Q2, used twice");
        assertTrue(!_live(B.let_(0, B.lab("a"), x)), "Let Q0, used");
        // v is not under the binder of its Let.
        assertTrue(_live(B.lam(1, B.let_(1, x, x))), "lam1 x => !1 y = x; y");
        assertTrue(!_live(B.lam(1, B.let_(1, x, B.var_(1)))), "lam1 x => !1 y = x; x");
        assertTrue(_live(B.lam(1, B.let_(0, B.tup(1, x, x), B.lab("a")))), "the v of Let Q0 is dead");
        assertTrue(!_live(B.lam(1, B.lam(1, B.tup(1, B.var_(1), B.var_(1))))), "lam1 x => lam1 y => (x, x)");
        assertTrue(_live(B.lam(1, B.lam(1, B.tup(1, x, B.var_(1))))), "lam1 x => lam1 y => (y, x)");
        // A binder at a dead position is not read.
        assertTrue(_live(B.sig(1, B.lab("A"), B.lam(1, B.tup(1, x, x)))), "a Lam under Sig");
        // The first member that fails gives the position.
        bytes memory g = B.group2(B.typ2(), B.lam(1, x), B.typ2(), B.lam(0, x));
        (bool found, uint256 p) = LiveCheck.firstNotLive(g, _decoded(g));
        assertTrue(found, "member 1 fails");
        assertEq(p, 1, "position");
    }

    function test_live_calls() public pure {
        // A key names a definition stored before the group.
        assertTrue(_live(B.key(keccak256("k"))), "a key at the top");
        assertTrue(_live(B.app(1, B.key(keccak256("k")), B.lab("a"))), "a call of a key");
        // The member itself, with no argument that descends.
        assertTrue(!_live(B.ref(0)), "itself at the top");
        assertTrue(!_live(_self(B.lab("a"))), "itself on a label");
        assertTrue(!_live(B.lam(1, _self(B.var_(0)))), "lamx => f x");
        assertTrue(!_live(B.app(1, B.ann(B.ref(0), B.typ2()), B.lab("a"))), "itself under Ann at the head");
        // References at dead positions are not calls.
        assertTrue(_live(B.sig(1, B.ref(0), B.enu("()"))), "itself under Sig");
        assertTrue(_live(B.app(0, B.lab("f"), B.ref(0))), "itself as the x of App Q0");
        // A head that is not a reference.
        assertTrue(_live(B.app(1, B.lab("a"), B.lab("b"))), "a label at the head");
        // Positions in a group.
        bytes memory g = B.group2(B.typ2(), B.enu("z"), B.typ2(), B.app(1, B.ref(0), B.lab("a")));
        (bool found, uint256 p) = LiveCheck.firstNotLive(g, _decoded(g));
        assertTrue(!found, "member 1 calls member 0");
        g = B.group2(B.typ2(), B.app(1, B.ref(1), B.lab("a")), B.typ2(), B.enu("z"));
        (found, p) = LiveCheck.firstNotLive(g, _decoded(g));
        assertTrue(found, "member 0 calls member 1");
        assertEq(p, 0, "position");
        // A made-up group: A calls B, and B names A only in its type.
        g = B.group2(B.sig(1, B.ref(1), B.enu("()")), B.enu("z"), B.typ2(), B.app(1, B.ref(0), B.lab("a")));
        (found,) = LiveCheck.firstNotLive(g, _decoded(g));
        assertTrue(!found, "[B, A]");
    }

    /// `λx λy => (λ{(,): λ{.S: λ{(,): λp λu λz => f a z}; λ{}}} x y)`, where
    /// `a` is the first argument of the call: p is `Var 2`, u is `Var 1` and
    /// z is `Var 0`.
    function _chainOfTwo(B.Term memory a) internal pure returns (B.Term memory) {
        B.Term memory call = B.app(1, _self(a), B.var_(0));
        B.Term memory tree = B.prj(B.mat("S", B.prj(B.lam(1, B.lam(1, B.lam(1, call)))), B.efq()));
        return B.lam(1, B.lam(1, B.app(1, B.app(1, tree, B.var_(1)), B.var_(0))));
    }

    function test_live_descent() public pure {
        B.Term memory p = B.var_(1);
        B.Term memory u = B.var_(0);
        // λ{(,): λa λb => f b} and f a: the parts of a pair are not fields.
        assertTrue(!_live(B.prj(B.lam(1, B.lam(1, _self(B.var_(0)))))), "f b");
        assertTrue(!_live(B.prj(B.lam(1, B.lam(1, _self(B.var_(1)))))), "f a");
        // p is the first field of S; u is the rest.
        assertTrue(_live(_onSucc(_self(p))), "f p");
        assertTrue(!_live(_onSucc(_self(u))), "f u");
        assertTrue(_live(_onSucc(B.app(1, _self(p), B.lab("a")))), "f p .a: the first argument descends");
        // The same value built again is not smaller.
        B.Term memory same = B.tup(1, B.lab("S"), B.tup(1, p, u));
        assertTrue(!_live(_onSucc(_self(same))), "f (S, (p, u))");
        B.Term memory other = B.tup(1, B.lab("T"), B.tup(1, p, u));
        assertTrue(!_live(_onSucc(_self(other))), "f (T, (p, u))");
        // A case tree applied to the variable: its tag is passed on.
        assertTrue(_live(B.lam(1, B.app(1, _onSucc(_self(p)), B.var_(0)))), "lamx => (lam{...} x)");
        // Two of these cases in a chain: `λx λy => (λ{...} x y)`. The tag of
        // x is pending first, and then the tag of y; the case tree takes x
        // apart and binds y as z. The call `f p z` descends in the column of
        // x; `f u z` does not descend. With the tags in the other order, the
        // case tree would take y apart, and `f p z` would not descend.
        assertTrue(_live(_chainOfTwo(B.var_(2))), "lamx lamy => (lam{...} x y), f p z");
        assertTrue(!_live(_chainOfTwo(B.var_(1))), "lamx lamy => (lam{...} x y), f u z");
        // A Let ends the case tree: the variables after it have no tags.
        B.Term memory afterLet = B.let_(1, B.lab("a"), B.lam(1, B.lam(1, _self(p))));
        assertTrue(!_live(B.prj(B.mat("S", B.prj(afterLet), B.efq()))), "a Let before lamp lamu");
        // Two levels down: the first field of the first field.
        B.Term memory inner = B.prj(B.lam(1, B.lam(1, B.lam(1, _self(B.var_(2))))));
        assertTrue(_live(B.prj(B.mat("S", B.prj(B.prj(B.mat("S", inner, B.efq()))), B.efq()))), "two levels");
        inner = B.prj(B.lam(1, B.lam(1, B.lam(1, _self(B.var_(1))))));
        assertTrue(!_live(B.prj(B.mat("S", B.prj(B.prj(B.mat("S", inner, B.efq()))), B.efq()))), "two levels, rest");
    }

    function test_live_columns() public pure {
        // λ0 T => λ{(,): λ{.S: λ{(,): λp λu => f T p}}}: T is a dead column.
        B.Term memory call = B.app(1, B.app(0, B.ref(0), B.var_(2)), B.var_(1));
        assertTrue(_live(B.lam(0, _onSucc(call))), "a dead column, then a descent");
        // The second argument dead in a live column.
        call = B.app(0, B.app(0, B.ref(0), B.var_(2)), B.var_(1));
        assertTrue(!_live(B.lam(0, _onSucc(call))), "a dead argument in a live column");
        // λx => f x .a: the second argument has no column.
        assertTrue(!_live(B.lam(1, B.app(1, _self(B.var_(0)), B.lab("a")))), "no column");
    }

    function test_live_offsets_above_65535() public pure {
        // A type of 70,005 bytes puts every node of the body after offset
        // 65,535.
        B.Term memory big = B.lab(new bytes(70000));
        bytes memory g = B.group1(big, B.ref(0));
        (bool found, uint256 p) = LiveCheck.firstNotLive(g, _decoded(g));
        assertTrue(found, "itself at the top");
        assertEq(p, 0, "position");
        B.Term memory call = B.app(1, B.ref(0), B.var_(1));
        g = B.group1(big, B.prj(B.mat("S", B.prj(B.lam(1, B.lam(1, call))), B.efq())));
        (found,) = LiveCheck.firstNotLive(g, _decoded(g));
        assertTrue(!found, "a call on a field of the argument");
        call = B.app(1, B.ref(0), B.var_(0));
        g = B.group1(big, B.prj(B.mat("S", B.prj(B.lam(1, B.lam(1, call))), B.efq())));
        (found,) = LiveCheck.firstNotLive(g, _decoded(g));
        assertTrue(found, "a call on the rest of the argument");
    }

    function test_live_both_arms() public pure {
        B.Term memory good = B.prj(B.lam(1, B.lam(1, _self(B.var_(1)))));
        B.Term memory bad = B.prj(B.lam(1, B.lam(1, _self(B.var_(0)))));
        assertTrue(_live(B.prj(B.mat("S", good, B.mat("T", good, B.efq())))), "both arms descend");
        assertTrue(!_live(B.prj(B.mat("S", good, B.mat("T", bad, B.efq())))), "the second arm does not");
        assertTrue(!_live(B.prj(B.mat("S", bad, B.mat("T", good, B.efq())))), "the first arm does not");
    }

    /// `f a b`, a call of member 0 on two arguments.
    function _self2(B.Term memory a, B.Term memory b) internal pure returns (B.Term memory) {
        return B.app(1, B.app(1, B.ref(0), a), b);
    }

    function test_live_case_tree_ends_at_a_live_node() public pure {
        // `Term.tree` reads a `Let` as `Term.live`, and `Term.live` makes no
        // column: the case trees below it give the call no column.
        assertTrue(!_live(B.let_(1, B.lab("a"), _onSucc(_self(B.var_(1))))), "a Let before the case tree");
        assertTrue(!_live(B.let_(1, B.lab("a"), B.lam(0, _onSucc(_self(B.var_(1)))))), "a Lam after a Let");
    }

    function test_live_binders_of_live_nodes() public pure {
        // A `Let` and a `Lam` read by `Term.live` bind a variable with no
        // tag. The variables bound before them keep their tags.
        B.Term memory call = B.let_(1, B.lab("a"), _self(B.var_(2)));
        assertTrue(_live(_onSucc(call)), "f p after a Let");
        call = B.let_(1, B.lab("a"), B.lam(0, _self(B.var_(3))));
        assertTrue(_live(_onSucc(call)), "f p after a Let and a Lam");
        // λ2 x => λ{(,): λ{.S: λ{(,): λp λu => !y = .a; f y p}}}: y has no
        // tag, so it is not the column of x, and f y p does not descend.
        call = B.let_(1, B.lab("a"), _self2(B.var_(0), B.var_(2)));
        assertTrue(!_live(B.lam(2, _onSucc(call))), "f y p, y bound by a Let");
        call = B.let_(1, B.lab("a"), B.lam(1, _self2(B.var_(0), B.var_(3))));
        assertTrue(!_live(B.lam(2, _onSucc(call))), "f z p, z bound by a Lam after a Let");
    }

    function test_live_label_of_a_field() public pure {
        // λ{(,): λx => λ{(,): λ{.S: f .S}}}: the label S is the tag of the
        // first field of the second part of the argument, so `.S` is below
        // the argument.
        B.Term memory body = B.prj(B.lam(1, B.prj(B.mat("S", _self(B.lab("S")), B.efq()))));
        assertTrue(_live(body), "f .S");
        body = B.prj(B.lam(1, B.prj(B.mat("S", _self(B.lab("T")), B.efq()))));
        assertTrue(!_live(body), "f .T");
    }

    function test_live_columns_and_quantities() public pure {
        // λ2 x => ...: the column of x is live, and the first argument is
        // dead, so the call does not descend.
        B.Term memory call = B.app(1, B.app(0, B.ref(0), B.lab("a")), B.var_(1));
        assertTrue(!_live(B.lam(2, _onSucc(call))), "a dead argument in a live column");
        // λ0 x => ...: a dead argument in a dead column is equal, whatever
        // it is; the second argument descends.
        assertTrue(_live(B.lam(0, _onSucc(call))), "a dead label in a dead column");
        // λ{.S: λ{(,): λ{.T: λ{(,): λp λu => f .S p}}}}: the `Mat` at the root
        // makes a live column, and `.S` is equal to its label.
        call = _self2(B.lab("S"), B.var_(1));
        B.Term memory body = B.mat("S", B.prj(B.mat("T", B.prj(B.lam(1, B.lam(1, call))), B.efq())), B.efq());
        assertTrue(_live(body), "f .S p");
    }

    function test_live_columns_of_each_branch() public pure {
        // λ{.S: λ0 x => .a; λz => λ{(,): λ{.S: λ{(,): λp λu => f z p}}}}: the
        // column of x is in the first branch only, so the case tree of the
        // second branch gives the second column.
        B.Term memory second = B.lam(1, _onSucc(_self2(B.var_(2), B.var_(1))));
        assertTrue(_live(B.mat("S", B.lam(0, B.lab("a")), second)), "f z p");
    }

    function test_live_arguments_of_one_call_only() public pure {
        // λx => λ{(,): λ{.S: λ{(,): λp λu => (.k p, f x)}}}: the argument of
        // the call before `f x` is not an argument of `f x`.
        B.Term memory pair = B.tup(1, B.app(1, B.lab("k"), B.var_(1)), _self(B.var_(2)));
        assertTrue(!_live(B.lam(1, _onSucc(pair))), "(.k p, f x)");
    }

    function test_live_head_that_takes_the_tag() public pure {
        // ((λz => f z) p): the Lam at the head binds z with the tag of p.
        assertTrue(_live(_onSucc(B.app(1, B.lam(1, _self(B.var_(0))), B.var_(1)))), "(lamz => f z) p");
        // λ{(,): λa λb => (λ{.S: (λ{(,): λp λu => f p} b); λ{}} a)}: the
        // `Mat` and the `Prj` at the heads take the tags of a and b.
        B.Term memory inner = B.app(1, B.prj(B.lam(1, B.lam(1, _self(B.var_(1))))), B.var_(0));
        B.Term memory body = B.prj(B.lam(2, B.lam(1, B.app(1, B.mat("S", inner, B.efq()), B.var_(1)))));
        assertTrue(_live(body), "Mat and Prj at the heads");
    }

    function test_live_split_twice() public pure {
        // λ{(,): λa λb => (λ{(,): λc λd => (λ{(,): λe λg => f c} b)} b)}: the
        // tag of b splits two times into the same two parts, and c is the
        // first of them.
        B.Term memory third = B.prj(B.lam(2, B.lam(2, _self(B.var_(3)))));
        B.Term memory second = B.prj(B.lam(1, B.lam(2, B.app(1, third, B.var_(2)))));
        assertTrue(_live(B.prj(B.lam(2, B.lam(2, B.app(1, second, B.var_(0)))))), "f c");
    }

    /// `λ{(,): λ{.S: λ{(,): λ{(,): λ{.S: λ{(,): λq λw => λ{(,): λu λv => call}}}}}}}`
    /// (the arms after each `Mat` are `λ{}`): the argument is S with two
    /// fields; the first field is S with the fields q and w, and the second
    /// field is a pair of u and v. In `call`, q, w, u and v are `Var 3` to
    /// `Var 0`.
    function _twoLevels(B.Term memory call) internal pure returns (B.Term memory) {
        B.Term memory inner = B.prj(B.lam(1, B.lam(1, B.prj(B.lam(1, B.lam(1, call))))));
        return B.prj(B.mat("S", B.prj(B.prj(B.mat("S", inner, B.efq()))), B.efq()));
    }

    function test_live_fields_in_order() public pure {
        B.Term memory q = B.var_(3);
        B.Term memory w = B.var_(2);
        B.Term memory uv = B.tup(1, B.var_(1), B.var_(0));
        // (S, (q, (u, v))): q is below the first field and (u, v) is equal
        // to the second, so the argument is smaller.
        assertTrue(_live(_twoLevels(_self(B.tup(1, B.lab("S"), B.tup(1, q, uv))))), "(S, (q, (u, v)))");
        // The same with S as a dead first field.
        assertTrue(_live(_twoLevels(_self(B.tup(0, B.lab("S"), B.tup(1, q, uv))))), "(0 S, (q, (u, v)))");
        // (S, (q, w)) is equal to the first field: smaller.
        assertTrue(_live(_twoLevels(_self(B.tup(1, B.lab("S"), B.tup(1, q, w))))), "(S, (q, w))");
        // λ{(,): λ{.S: λ{(,): λp λu => f (0 S, (p, u))}}}: equal, not smaller.
        B.Term memory same = B.tup(0, B.lab("S"), B.tup(1, B.var_(1), B.var_(0)));
        assertTrue(!_live(_onSucc(_self(same))), "(0 S, (p, u))");
    }

    function test_live_field_after_a_greater_field() public pure {
        // λ{(,): λ{.S: λ{(,): λp => λ{(,): λ{(,): λ{.S: λ{(,): λq λw => λv => f (S, (q, w))}}}}}}}:
        // q is greater than p, the first field, but the whole argument is
        // equal to the first part of the second field.
        B.Term memory call = _self(B.tup(1, B.lab("S"), B.tup(1, B.var_(2), B.var_(1))));
        B.Term memory deep = B.prj(B.prj(B.mat("S", B.prj(B.lam(1, B.lam(1, B.lam(2, call)))), B.efq())));
        assertTrue(_live(B.prj(B.mat("S", B.prj(B.lam(2, deep)), B.efq()))), "(S, (q, w))");
    }

    function test_live_tuple_of_untagged_variables() public pure {
        // λ2 x => λ{(,): λ{.S: λ{(,): λp λu => !y = .a; f (y, y) p}}}: the
        // column of x is a hole, so the pair is greater.
        B.Term memory call = B.let_(2, B.lab("a"), _self2(B.tup(1, B.var_(0), B.var_(0)), B.var_(2)));
        assertTrue(!_live(B.lam(2, _onSucc(call))), "f (y, y) p");
    }

    function test_live_many_calls() public pure {
        // Seventeen calls `f p` in one body; each descends.
        B.Term memory calls = _self(B.var_(1));
        for (uint256 i = 0; i < 16; ++i) {
            calls = B.tup(1, _self(B.var_(1)), calls);
        }
        assertTrue(_live(B.prj(B.mat("S", B.prj(B.lam(2, B.lam(1, calls))), B.efq()))), "seventeen calls");
    }

    function test_live_many_arguments() public pure {
        // λx0 ... λx16 => f x0 ... x16: each argument is equal to its
        // column, so the call does not descend.
        B.Term memory body = B.ref(0);
        for (uint256 i = 0; i < 17; ++i) {
            body = B.app(1, body, B.var_(16 - i));
        }
        for (uint256 i = 0; i < 17; ++i) {
            body = B.lam(1, body);
        }
        assertTrue(!_live(body), "17 equal arguments");
    }

    function test_live_each_member_starts_with_no_column() public pure {
        // Member 0, `λ0 x => Σ(1) <()>`, leaves a dead column when its walk
        // ends. Member 1 calls itself on a field of its argument.
        B.Term memory body0 = B.lam(0, B.sig(1, B.ref(1), B.enu("()")));
        B.Term memory body1 = _onSucc(B.app(1, B.ref(1), B.var_(1)));
        bytes memory g = B.group2(B.typ2(), body0, B.sig(1, B.ref(0), B.enu("()")), body1);
        (bool found,) = LiveCheck.firstNotLive(g, _decoded(g));
        assertTrue(!found, "both members pass");
    }

    /// `λ{(,): λ2 p λ2 u λ2 z => ((f x, f x), f x)}`: p is `Var 2` and u is
    /// `Var 1`.
    function _armOf(B.Term memory x) internal pure returns (B.Term memory) {
        B.Term memory t = B.tup(1, B.tup(1, _self(x), _self(x)), _self(x));
        return B.prj(B.lam(2, B.lam(2, B.lam(2, t))));
    }

    /// Calls in two arms, each under binders. The live check counts the
    /// entries of the guard from one call to the next, and takes the
    /// binders and the hit of the first arm out before the second arm.
    function test_live_self_calls_in_two_arms() public pure {
        B.Term memory good = _armOf(B.var_(2));
        B.Term memory bad = _armOf(B.var_(1));
        assertTrue(_live(B.prj(B.mat("S", good, B.mat("T", good, B.efq())))), "both arms call f p");
        assertTrue(!_live(B.prj(B.mat("S", good, B.mat("T", bad, B.efq())))), "the second arm calls f u");
        assertTrue(!_live(B.prj(B.mat("S", bad, B.mat("T", good, B.efq())))), "the first arm calls f u");
    }

    /// `λ{(,): λ2 p λ2 u => (λ{.a: (λ{.b: f .k p; λ{}} x); λ{}} x)}`, where x
    /// is `Var 2` and p is `Var 1`.
    function _labelArm(bytes memory a, bytes memory b, bytes memory k) internal pure returns (B.Term memory) {
        B.Term memory x = B.var_(2);
        B.Term memory call = B.app(1, B.app(1, B.ref(0), B.lab(k)), B.var_(1));
        B.Term memory inner = B.app(1, B.mat(b, call, B.efq()), x);
        B.Term memory outer = B.app(1, B.mat(a, inner, B.efq()), x);
        return B.prj(B.lam(2, B.lam(2, outer)));
    }

    /// Calls whose first argument is a label, under matches on x. The live
    /// check keeps the number of hits for each node and label, and takes the
    /// hits of the first arm out before the second arm.
    function test_live_label_calls_in_two_arms() public pure {
        B.Term memory one = _labelArm("A", "B", "B");
        assertTrue(_live(B.lam(2, B.prj(B.mat("S", one, B.efq())))), "f .B p under the match on .B");
        B.Term memory first = _labelArm("A", "B", "A");
        assertTrue(_live(B.lam(2, B.prj(B.mat("S", first, B.efq())))), "f .A p under the match on .A");
        B.Term memory none = _labelArm("A", "B", "C");
        assertTrue(!_live(B.lam(2, B.prj(B.mat("S", none, B.efq())))), "f .C p with no match on .C");
        B.Term memory own = _labelArm("C", "D", "D");
        B.Term memory gone = _labelArm("C", "D", "B");
        assertTrue(_live(B.lam(2, B.prj(B.mat("S", one, B.mat("T", own, B.efq()))))), "each arm calls on its own match");
        assertTrue(
            !_live(B.lam(2, B.prj(B.mat("S", one, B.mat("T", gone, B.efq()))))),
            "the second arm calls on the match of the first arm"
        );
    }

    /// `f .k p`, a call of member 0 on a label and on p (`Var 1`).
    function _labelCall(bytes memory k) internal pure returns (B.Term memory) {
        return B.app(1, B.app(1, B.ref(0), B.lab(k)), B.var_(1));
    }

    /// `λ{(,): λ2 p λ2 u => (λ{.l0: ... (λ{.ln: body; λ{}} x) ...; λ{}} x)}`:
    /// one match on x (`Var 2`) for each label, the first label outermost.
    function _labelChain(bytes[] memory labels, B.Term memory body) internal pure returns (B.Term memory) {
        B.Term memory t = body;
        for (uint256 i = labels.length; i > 0; --i) {
            t = B.app(1, B.mat(labels[i - 1], t, B.efq()), B.var_(2));
        }
        return B.prj(B.lam(2, B.lam(2, t)));
    }

    /// The labels `prefix` followed by one letter, from A, `n` of them.
    function _labels(bytes memory prefix, uint256 n) internal pure returns (bytes[] memory labels) {
        labels = new bytes[](n);
        for (uint256 i = 0; i < n; ++i) {
            labels[i] = abi.encodePacked(prefix, bytes1(uint8(65 + i)));
        }
    }

    /// `λ2 x => λ{(,): λ{.S: arm; λ{}}}`.
    function _armBody(B.Term memory arm) internal pure returns (B.Term memory) {
        return B.lam(2, B.prj(B.mat("S", arm, B.efq())));
    }

    /// Twenty matches on one variable give the guard twenty hits at one
    /// node, each with its own label. A call on each of the labels
    /// descends. A call on a label with no match does not, and a label in
    /// the place of p is not below the argument.
    function test_live_label_calls_under_twenty_matches() public pure {
        bytes[] memory labels = _labels("L", 20);
        B.Term memory calls = _labelCall(labels[0]);
        for (uint256 i = 1; i < 20; ++i) {
            calls = B.tup(1, _labelCall(labels[i]), calls);
        }
        assertTrue(_live(_armBody(_labelChain(labels, calls))), "a call on each label");
        bytes[] memory others = _labels("M", 8);
        for (uint256 i = 0; i < 8; ++i) {
            assertTrue(!_live(_armBody(_labelChain(labels, _labelCall(others[i])))), "a label with no match");
        }
        for (uint256 i = 0; i < 20; ++i) {
            B.Term memory call = B.app(1, B.app(1, B.ref(0), B.lab(labels[i])), B.lab(labels[i]));
            assertTrue(!_live(_armBody(_labelChain(labels, call))), "a matched label in the place of p");
        }
    }

    /// Nine matches in the first arm and one in the second. The hits of the
    /// first arm are gone in the second arm.
    function test_live_label_of_the_first_arm_in_the_second_arm() public pure {
        bytes[] memory nine = _labels("L", 9);
        bytes[] memory one = _labels("K", 1);
        B.Term memory first = _labelChain(nine, _labelCall(nine[0]));
        B.Term memory own = _labelChain(one, _labelCall(one[0]));
        B.Term memory gone = _labelChain(one, _labelCall(nine[0]));
        assertTrue(
            _live(B.lam(2, B.prj(B.mat("S", first, B.mat("T", own, B.efq()))))), "each arm calls on its own match"
        );
        assertTrue(
            !_live(B.lam(2, B.prj(B.mat("S", first, B.mat("T", gone, B.efq()))))),
            "the second arm calls on a match of the first arm"
        );
    }

    /// `λ2 x => (λ{.S: h; m} x)`.
    function _matchOnX(B.Term memory h, B.Term memory m) internal pure returns (B.Term memory) {
        return B.lam(2, B.app(1, B.mat("S", h, m), B.var_(0)));
    }

    /// The first arm binds eight variables and calls f; the second arm binds
    /// fewer. The second arm's call `f r` descends on the tags of its own
    /// binders.
    function test_live_tags_of_the_second_arm() public pure {
        // λz => (λ{(,): λa λb => (λ{(,): λc λd λ2 e λ2 k => f x c} b)} z),
        // where x is `Var 7` and c is `Var 3`.
        B.Term memory inner = B.prj(B.lam(1, B.lam(1, B.lam(2, B.lam(2, _self2(B.var_(7), B.var_(3)))))));
        B.Term memory h = B.lam(1, B.app(1, B.prj(B.lam(1, B.lam(1, B.app(1, inner, B.var_(0))))), B.var_(0)));
        // λ{(,): λq λw => (λ{(,): λr λs => f r} w)}.
        B.Term memory m = B.prj(B.lam(1, B.lam(1, B.app(1, B.prj(B.lam(1, B.lam(1, _self(B.var_(1))))), B.var_(0)))));
        assertTrue(_live(_matchOnX(h, m)), "f x c, then f r");
    }

    /// The first arm adds three hits and calls f; the second arm adds two.
    /// The second arm's call `f .U` descends on the hits of its own matches.
    function test_live_hits_of_the_second_arm() public pure {
        // λz => (λ{(,): λ{.V: λ{(,): λ{.W: f x .W}}}} z), where x is `Var 1`.
        B.Term memory call = _self2(B.var_(1), B.lab("W"));
        B.Term memory onZ = B.prj(B.mat("V", B.prj(B.mat("W", call, B.efq())), B.efq()));
        B.Term memory h = B.lam(1, B.app(1, onZ, B.var_(0)));
        // λ{(,): λ{.T: λ{(,): λ{.U: f .U}}}}.
        B.Term memory m = B.prj(B.mat("T", B.prj(B.mat("U", _self(B.lab("U")), B.efq())), B.efq()));
        assertTrue(_live(_matchOnX(h, m)), "f x .W, then f .U");
    }

    /// After the last call of an arm, a binder of the other arm of a match
    /// takes a tag, and then the walk goes back to a frame before both.
    function test_live_binder_after_the_last_call() public pure {
        // λ{(,): λ{.S: λ{(,): λp λu λz => (λ{.T: f p; λw => .a} z)}; λ{}}}.
        B.Term memory onZ = B.app(1, B.mat("T", _self(B.var_(2)), B.lam(1, B.lab("a"))), B.var_(0));
        B.Term memory body = B.prj(B.mat("S", B.prj(B.lam(1, B.lam(1, B.lam(1, onZ)))), B.efq()));
        assertTrue(_live(body), "f p");
    }

    /// The tag of b has one child with a tag, c. The first arm binds y to
    /// the tag of b again; the second arm's call `f c` descends after y is
    /// gone.
    function test_live_tag_bound_twice_in_one_arm() public pure {
        // λ{(,): λa λ2 b => (λ{(,): λ2 c => (λ{.S: ((λy => f c) b); f c} a)} b)}.
        B.Term memory h = B.app(1, B.lam(1, _self(B.var_(1))), B.var_(1));
        B.Term memory cases = B.app(1, B.mat("S", h, _self(B.var_(0))), B.var_(2));
        B.Term memory body = B.prj(B.lam(1, B.lam(2, B.app(1, B.prj(B.lam(2, cases)), B.var_(0)))));
        assertTrue(_live(body), "f c in both arms");
    }

    /// A dead first field is compared with the path by `Guard.at` only.
    function test_live_dead_first_field() public pure {
        // λ{(,): λa λw => (λ{(,): λc λd => (λ{(,): λv λz => f (0 v, w)} d)} a)}:
        // v is below the path of the first field, but is not at it, so the
        // pair is greater.
        B.Term memory call = _self(B.tup(0, B.var_(1), B.var_(4)));
        B.Term memory onD = B.app(1, B.prj(B.lam(1, B.lam(1, call))), B.var_(0));
        B.Term memory body = B.prj(B.lam(1, B.lam(1, B.app(1, B.prj(B.lam(1, B.lam(1, onD))), B.var_(1)))));
        assertTrue(!_live(body), "f (0 v, w)");
    }

    /// `λ0 d1 ... λ0 dk => λ2 x => λ{(,): λ{.S: λ{(,): λ2 p λ2 u => λy1 ... λy8 => call}}}`,
    /// with a match on `.L` for each of y1 to y8, and the call
    /// `f (0 d1) ... (0 dk) .L p`. x has no match.
    function _labelOnUnmatched(uint256 k) internal pure returns (B.Term memory) {
        B.Term memory call = B.ref(0);
        for (uint256 j = 0; j < k; ++j) {
            call = B.app(0, call, B.var_(10 + k - j));
        }
        call = B.app(1, B.app(1, call, B.lab("L")), B.var_(9));
        for (uint256 i = 8; i > 0; --i) {
            call = B.app(1, B.mat("L", call, B.efq()), B.var_(8 - i));
        }
        for (uint256 i = 0; i < 8; ++i) {
            call = B.lam(1, call);
        }
        B.Term memory body = B.lam(2, B.prj(B.mat("S", B.prj(B.lam(2, B.lam(2, call))), B.efq())));
        for (uint256 j = 0; j < k; ++j) {
            body = B.lam(0, body);
        }
        return body;
    }

    /// Eight variables have a match on `.L`, and x has none: `.L` in the
    /// column of x is greater, whatever column x is.
    function test_live_label_at_a_variable_with_no_match() public pure {
        for (uint256 k = 0; k < 12; ++k) {
            assertTrue(!_live(_labelOnUnmatched(k)), "a label with no match at x");
        }
    }

    /// Twelve members, each with eight matches on its variable with labels
    /// of its own. The last member calls itself on a label with no match.
    function test_live_matches_in_twelve_members() public pure {
        uint8[] memory flags = new uint8[](12);
        B.Term[] memory types = new B.Term[](12);
        B.Term[] memory bodies = new B.Term[](12);
        for (uint256 p = 0; p < 12; ++p) {
            bytes[] memory labels = _labels(abi.encodePacked("N", bytes1(uint8(65 + p))), 8);
            B.Term memory t = p == 11 ? B.app(1, B.ref(11), B.lab("Z")) : B.lab("z");
            for (uint256 i = 8; i > 0; --i) {
                t = B.app(1, B.mat(labels[i - 1], t, B.efq()), B.var_(0));
            }
            types[p] = B.typ2();
            bodies[p] = B.lam(2, t);
        }
        bytes memory g = B.group(flags, types, bodies);
        (bool found, uint256 p11) = LiveCheck.firstNotLive(g, _decoded(g));
        assertTrue(found, "the last member calls itself on a label with no match");
        assertEq(p11, 11, "position");
    }

    /// The gas of one transaction on a chain whose cap on code
    /// `foundry.toml` sets, as in `StoreGas.t.sol`.
    uint256 internal constant TX_GAS = 32_000_000;

    /// Check 7 on the group `g`, as an external call, so that a test can
    /// give it a gas limit.
    function liveCheckOf(bytes memory g) external pure returns (bool found, uint256 p) {
        return LiveCheck.firstNotLive(g, _decoded(g));
    }

    /// Check 7 on the group `g` with the gas of one transaction. A call that
    /// does not end within that gas fails the test.
    function _liveCheckWithinGas(bytes memory g) internal view returns (bool, uint256) {
        try this.liveCheckOf{gas: TX_GAS}(g) returns (bool found, uint256 p) {
            return (found, p);
        } catch {
            revert("check 7 did not end within the gas of one transaction");
        }
    }

    /// The labels of `labels`, in order, whose pair with node 1 of the tree
    /// of paths has a first slot of parity `parity` in the table of hits
    /// (bit 0 of keccak256 of the node and the label hash), nine at most.
    function _labelsAtParity(bytes[] memory labels, uint256 parity)
        internal
        pure
        returns (bytes[] memory picked, uint256 n)
    {
        picked = new bytes[](9);
        for (uint256 i = 0; i < labels.length && n < 9; ++i) {
            uint256 h = uint256(keccak256(abi.encode(uint256(1), keccak256(labels[i]))));
            if ((h & 1) == parity) {
                picked[n] = labels[i];
                n += 1;
            }
        }
    }

    /// `λ{.l1: λ{}; λ{.l2: λ{}; ... λ{.l9: λ{}; λ{}} ...}}`: nine matches on
    /// one piece, the root of the first column (node 1 of the tree of
    /// paths), each with its own label. A new table of hits has 16 slots and
    /// holds 8 pairs before it grows. The first slots of the nine pairs all
    /// have the same parity, so the first eight pairs are at every slot of
    /// that parity when the ninth is added. The member has no call and no
    /// binder, so it passes, and check 7 ends within the gas of one
    /// transaction.
    function test_live_nine_matches_at_slots_of_one_parity() public view {
        // Of 17 labels, nine or more have the same parity.
        bytes[] memory labels = _labels("L", 17);
        (bytes[] memory picked, uint256 n) = _labelsAtParity(labels, 0);
        if (n < 9) (picked, n) = _labelsAtParity(labels, 1);
        assertEq(n, 9, "nine labels of one parity");
        B.Term memory body = B.efq();
        for (uint256 i = 9; i > 0; --i) {
            body = B.mat(picked[i - 1], B.efq(), body);
        }
        (bool found,) = _liveCheckWithinGas(B.group1(B.typ2(), body));
        assertTrue(!found, "nine matches and no call");
    }

    /// `λ0 d1 λ1 x1 ... λ0 d9 λ1 x9 => f a1 x1 ... a9 x9`, where each `ak` is
    /// a dead argument, a label whose bytes are zeros. Each `xk` is equal to
    /// its column, so the call does not descend and the member fails. The
    /// column of `xk` has node `2k` of the tree of paths, and the `Pat.cmp`
    /// result for `xk` has the key `2k << 128 | o`, with `o` the offset of
    /// `xk`. The length of each `ak` is the first that gives that key, in a
    /// new memo table of 16 slots, an even first slot that no earlier key
    /// has. Then the results of x1 to x8 are at every even slot, and the key
    /// of x9 has an even first slot too. Check 7 ends within the gas of one
    /// transaction.
    function test_live_equal_arguments_with_results_at_even_slots() public view {
        // The offset of the body in a group of one member of type `*2`: the
        // header of 5 bytes, 9 bytes for the member, and the type.
        uint256 start = 5 + 9 + B.typ2().b.length;
        bool[16] memory taken;
        B.Term memory call = B.ref(0);
        for (uint256 k = 1; k <= 9; ++k) {
            B.Term memory padded;
            for (uint256 len = 0;; ++len) {
                padded = B.app(0, call, B.lab(new bytes(len)));
                uint256 key = ((2 * k) << 128) | (start + padded.b.length);
                uint256 slot = uint256(keccak256(abi.encode(key))) & 15;
                if ((slot & 1) == 0 && (k == 9 || !taken[slot])) {
                    taken[slot] = true;
                    break;
                }
            }
            call = B.app(1, padded, B.var_(18 - 2 * k));
        }
        B.Term memory body = call;
        for (uint256 k = 0; k < 9; ++k) {
            body = B.lam(0, B.lam(1, body));
        }
        (bool found, uint256 p) = _liveCheckWithinGas(B.group1(B.typ2(), body));
        assertTrue(found, "nine equal arguments");
        assertEq(p, 0, "position");
    }

    /// Member 0 ends its walk under eight binders: six columns, and the two
    /// parts of its first column, whose nodes come after the nodes that
    /// member 1 makes before its call. Member 1 is the body of
    /// `test_live_tuple_of_untagged_variables`, with f member 1: its first
    /// argument `(y, y)` is greater than the hole of the column of x, so
    /// member 1 fails. The tags of member 0 are not in the guard of member 1,
    /// so they make no pair in the column of x.
    function test_live_tags_of_an_earlier_member_are_gone() public pure {
        // λ1 c1 λ0 c2 λ0 c3 λ0 c4 λ0 c5 λ0 c6 => (λ{(,): λ0 a λ0 b => Σ(1) <()>} c1):
        // the tag of c1 splits into two parts after the six columns.
        B.Term memory parts = B.prj(B.lam(0, B.lam(0, B.sig(1, B.ref(1), B.enu("()")))));
        B.Term memory body0 = B.app(1, parts, B.var_(5));
        body0 = B.lam(0, B.lam(0, B.lam(0, B.lam(0, B.lam(0, body0)))));
        body0 = B.lam(1, body0);
        // λ2 x => λ{(,): λ{.S: λ{(,): λp λu => !y = .a; f (y, y) p}}}.
        B.Term memory call = B.app(1, B.app(1, B.ref(1), B.tup(1, B.var_(0), B.var_(0))), B.var_(2));
        B.Term memory body1 = B.lam(2, _onSucc(B.let_(2, B.lab("a"), call)));
        bytes memory g = B.group2(B.typ2(), body0, B.sig(1, B.ref(0), B.enu("()")), body1);
        (bool found, uint256 p) = LiveCheck.firstNotLive(g, _decoded(g));
        assertTrue(found, "member 1 fails");
        assertEq(p, 1, "position");
        // The checks before the live check pass on this group.
        (uint256 code, uint256 at) = _checks(g, new bytes32[](0));
        assertEq(code, uint256(FormCodec.NOT_LIVE), "refusal code");
        assertEq(at, 1, "refusal position");
    }

    /// `λ{(,): λx0 λ2 x1 => (λ{(,): λz1 => ... λ{(,): λz12 => λz =>
    /// λ{(,): λy0 => λ{(,): λy1 => λ{(,): λw1 => ... λ{(,): λw20 => λw =>
    /// (λ{(,): λp λq => f ((p, q), x1) y1} x0)}...} x1)}`. The first argument
    /// is equal to the column of x, and y1 is below the column of y, so the
    /// call descends. x0 is split after the column of y is made, so the path
    /// of p has a node number above the root of the column of y.
    function _rootAndArgumentBody() internal pure returns (B.Term memory body) {
        B.Term memory call = B.app(1, _self(B.tup(1, B.tup(1, B.var_(1), B.var_(0)), B.var_(38))), B.var_(23));
        body = B.app(1, B.prj(B.lam(1, B.lam(1, call))), B.var_(37));
        body = B.lam(1, body);
        for (uint256 i = 0; i < 22; ++i) {
            body = B.prj(B.lam(1, body));
        }
        body = B.lam(1, body);
        for (uint256 i = 0; i < 12; ++i) {
            body = B.prj(B.lam(1, body));
        }
        body = B.prj(B.lam(1, B.lam(2, B.app(1, body, B.var_(0)))));
    }

    /// The first comparison of a column reads the results of the call under
    /// the column's root and its argument. The first argument keeps eq under
    /// the path of p and the offset of p; for one of the types of 0 to 15
    /// bytes, the offset of p is the root of the column of y and the path of
    /// p has the offset of y1, and the call still descends.
    function test_live_first_comparison_of_a_column_reads_its_root_and_argument() public pure {
        B.Term memory body = _rootAndArgumentBody();
        for (uint256 n = 0; n < 16; ++n) {
            bytes memory g = B.group1(B.lab(new bytes(n)), body);
            (bool found,) = LiveCheck.firstNotLive(g, _decoded(g));
            assertTrue(!found, "f ((p, q), x1) y1 descends in the column of y");
        }
    }

    /// `λ{(,): λy => λ{(,): λs => λ{(,): λe1 => ... λ{(,): λek =>
    /// (λ{(,): λu => λ{(,): λa λb => f (y, (a, .Z))}} s)}...}}}`, with k
    /// pairs in the chain of e1 to ek. a is below s, but (y, (a, .Z)) is not
    /// below s, so the call does not descend.
    function _ownPathBody(uint256 k) internal pure returns (B.Term memory body) {
        B.Term memory call = _self(B.tup(1, B.var_(k + 4), B.tup(1, B.var_(1), B.lab("Z"))));
        body = B.app(1, B.prj(B.lam(1, B.prj(B.lam(1, B.lam(1, call))))), B.var_(k));
        for (uint256 i = 0; i < k; ++i) {
            body = B.prj(B.lam(1, body));
        }
        body = B.prj(B.lam(1, B.prj(B.lam(1, body))));
    }

    /// The comparison of a with the path of s gives lt, and is kept under
    /// that path and the offset of a only. The later comparison of the whole
    /// argument with the path of s is greater. The chain of 30 pairs gives
    /// the paths below s node numbers above the offsets of the argument, and
    /// types of 0 to 31 bytes put the argument at 32 offsets.
    function test_live_result_kept_under_its_own_path_and_argument() public pure {
        B.Term memory body = _ownPathBody(30);
        for (uint256 n = 0; n < 32; ++n) {
            bytes memory g = B.group1(B.lab(new bytes(n)), body);
            (bool found,) = LiveCheck.firstNotLive(g, _decoded(g));
            assertTrue(found, "f (y, (a, .Z)) does not descend");
        }
    }

    /// `λ{(,): λa => λ{(,): λb => λ{(,): λc λd => f c}}}`: c is the first
    /// part of the third pair on the right spine of the argument. The
    /// argument is compared with the path of b (greater) and then with the
    /// path of c (equal), so the call descends. Types of 0 to 7 bytes put
    /// the argument at eight offsets.
    function test_live_first_part_of_the_third_pair() public pure {
        B.Term memory third = B.prj(B.lam(1, B.lam(1, _self(B.var_(1)))));
        B.Term memory body = B.prj(B.lam(1, B.prj(B.lam(1, third))));
        assertTrue(_live(body), "f c");
        for (uint256 n = 0; n < 8; ++n) {
            bytes memory g = B.group1(B.lab(new bytes(n)), body);
            (bool found,) = LiveCheck.firstNotLive(g, _decoded(g));
            assertTrue(!found, "f c, after a type of n bytes");
        }
    }

    /// `λx1 ... λxe => λ{(,): λ{.S: λ{(,): λ{(,): λ{.S: λ{(,): λk λ2 v λw =>
    /// (λ{(,): λa λb => f x1 ... xe (S, (a, v))} v)}; λ{}}}}; λ{}}}`: the
    /// argument is S with the fields (S, (k, v)) and w, and v is the pair of a
    /// and b. The last argument (S, (a, v)) is not below the argument: a is
    /// greater than k.
    function _afterGrowthBody(uint256 e) internal pure returns (B.Term memory body) {
        B.Term memory call = B.ref(0);
        for (uint256 i = 0; i < e; ++i) {
            call = B.app(1, call, B.var_(4 + e - i));
        }
        call = B.app(1, call, B.tup(1, B.lab("S"), B.tup(1, B.var_(1), B.var_(3))));
        B.Term memory onV = B.app(1, B.prj(B.lam(1, B.lam(1, call))), B.var_(1));
        B.Term memory inner = B.prj(B.lam(1, B.lam(2, B.lam(1, onV))));
        body = B.prj(B.mat("S", B.prj(B.prj(B.mat("S", inner, B.efq()))), B.efq()));
        for (uint256 i = 0; i < e; ++i) {
            body = B.lam(1, body);
        }
    }

    /// The comparison of a with the path of k (greater) is made inside the
    /// comparison of a with the path of (S, (k, v)), and is read again in the
    /// comparison of the whole argument with that path. Each of the e equal
    /// arguments before it adds one result to the memo table, so for some e
    /// the table grows between the two, and the result read is still gt.
    function test_live_result_read_after_the_memo_table_grows() public pure {
        for (uint256 e = 0; e < 9; ++e) {
            assertTrue(!_live(_afterGrowthBody(e)), "(S, (a, v)) after e equal arguments");
        }
    }

    /// `λ{(,): λ{.S: λ{(,): λ{(,): λ{.S: λ{(,): λu λy => call}}}}}}` (the arms
    /// after each `Mat` are `λ{}`): the argument is S with two fields, and
    /// its first field is S with the fields u and y. In `call`, u is `Var 1`
    /// and y is `Var 0`.
    function _firstFieldOfS(B.Term memory call) internal pure returns (B.Term memory) {
        B.Term memory inner = B.prj(B.mat("S", B.prj(B.lam(1, B.lam(1, call))), B.efq()));
        return B.prj(B.mat("S", B.prj(inner), B.efq()));
    }

    /// `Pat.visit` does not compare the whole argument with the path at which
    /// `Pat.fields` failed. `(S, (0 u, y))` has S, u and y at the paths of the
    /// parts of the first field of the argument. But `Pat.fields` compares
    /// the dead first field u of its second part with the path of the first
    /// field, where u is not, and fails with that path. `Pat.visit` skips
    /// that path, and the next node of its spine is a hole, so the call does
    /// not descend. With u live, `Pat.fields` finds u below that path and
    /// fails one step later, and `Pat.visit` finds the whole argument equal
    /// to the first field: the call descends.
    function test_live_visit_skips_the_path_where_the_fields_failed() public pure {
        B.Term memory u = B.var_(1);
        B.Term memory y = B.var_(0);
        assertTrue(!_live(_firstFieldOfS(_self(B.tup(1, B.lab("S"), B.tup(0, u, y))))), "f (S, (0 u, y))");
        assertTrue(_live(_firstFieldOfS(_self(B.tup(1, B.lab("S"), B.tup(1, u, y))))), "f (S, (u, y))");
    }

    // ---------------------------------------------------------------------
    // The stack
    // ---------------------------------------------------------------------

    function test_stack_grows() public pure {
        FormCodec.Stack memory s = FormCodec.newStack();
        for (uint256 i = 0; i < 100; ++i) {
            FormCodec.push(s, i * 3);
        }
        assertEq(s.size, 100, "size");
        for (uint256 i = 100; i > 0; --i) {
            assertEq(FormCodec.pop(s), (i - 1) * 3, "value");
        }
        assertEq(s.size, 0, "empty");
        FormCodec.Stack memory empty;
        FormCodec.push(empty, 7);
        assertEq(FormCodec.pop(empty), 7, "a stack with no items array");
    }

    /// The address in memory of an array.
    function _at(uint256[] memory a) internal pure returns (uint256 p) {
        assembly ("memory-safe") {
            p := a
        }
    }

    function test_stack_grows_in_place_when_last() public pure {
        FormCodec.Stack memory s = FormCodec.newStack();
        uint256 first = _at(s.items);
        // Nothing else is allocated in the loop, so the array is always the
        // last block of memory.
        for (uint256 i = 0; i < 40; ++i) {
            FormCodec.push(s, i + 1);
        }
        assertEq(_at(s.items), first, "the array did not move");
        assertEq(s.items.length, 64, "room for 64 entries");
        assertEq(s.size, 40, "size");
        for (uint256 i = 40; i > 0; --i) {
            assertEq(FormCodec.pop(s), i, "value");
        }
    }

    function test_stack_grows_from_an_empty_array() public pure {
        // An items array of no entries that is the last block of memory: the
        // first push gives the stack room for 16 entries.
        FormCodec.Stack memory s;
        s.items = new uint256[](0);
        FormCodec.push(s, 7);
        assertEq(s.items.length, 16, "room for 16 entries");
        assertEq(s.size, 1, "size");
        assertEq(FormCodec.pop(s), 7, "value");
        // A stack with no items array.
        FormCodec.Stack memory empty;
        FormCodec.push(empty, 9);
        assertEq(empty.items.length, 16, "room for 16 entries, no items array");
        assertEq(FormCodec.pop(empty), 9, "value, no items array");
    }

    function test_stack_that_moves_gets_twice_the_room() public pure {
        FormCodec.Stack memory s = FormCodec.newStack();
        // An array after the items of `s`, so they cannot grow where they
        // are.
        uint256[] memory after_ = new uint256[](1);
        for (uint256 i = 0; i < 16; ++i) {
            FormCodec.push(s, i);
        }
        uint256 first = _at(s.items);
        assertEq(s.items.length, 16, "full at 16 entries");
        FormCodec.push(s, 16);
        assertTrue(_at(s.items) != first, "the entries moved");
        assertEq(s.items.length, 32, "room for 32 entries");
        assertEq(after_.length, 1, "the array after it");
        for (uint256 i = 17; i > 0; --i) {
            assertEq(FormCodec.pop(s), i - 1, "value");
        }
    }

    function test_stacks_grow_in_turn() public pure {
        // Two stacks that grow in turn: each growth of one finds the other
        // after it in memory, so the entries move. Both keep their entries.
        FormCodec.Stack memory a = FormCodec.newStack();
        FormCodec.Stack memory b = FormCodec.newStack();
        uint256 firstA = _at(a.items);
        for (uint256 i = 0; i < 100; ++i) {
            FormCodec.push(a, i * 2);
            FormCodec.push(b, i * 2 + 1);
        }
        assertTrue(_at(a.items) != firstA, "a moved");
        for (uint256 i = 100; i > 0; --i) {
            assertEq(FormCodec.pop(b), (i - 1) * 2 + 1, "value of b");
            assertEq(FormCodec.pop(a), (i - 1) * 2, "value of a");
        }
        // A stack made after other memory, and then grown: it is the last
        // block, so it grows where it is, and the stack before it keeps its
        // entries.
        FormCodec.Stack memory c = FormCodec.newStack();
        uint256 firstC = _at(c.items);
        for (uint256 i = 0; i < 17; ++i) {
            FormCodec.push(c, i);
        }
        assertEq(_at(c.items), firstC, "c did not move");
        assertEq(FormCodec.pop(c), 16, "top of c");
        FormCodec.push(a, 5);
        assertEq(FormCodec.pop(a), 5, "a after c");
    }
}
