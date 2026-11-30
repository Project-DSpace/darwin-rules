// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.38;

import {IFormStore} from "../src/IFormStore.sol";
import {FormStore} from "../src/FormStore.sol";
import {FormCodec} from "../src/FormCodec.sol";
import {TestBase, Vm} from "./utils/TestBase.sol";
import {FormBuilder as B} from "./utils/FormBuilder.sol";
import {Vectors as V} from "./Vectors.sol";

/// A contract that stores a group, to show that any caller may store.
contract StoreCaller {
    function storeIn(IFormStore fs, bytes memory g) external returns (bytes32[] memory) {
        return fs.store(g);
    }
}

/// Tests of `FormStore`: the checks in their order, the code of a stored
/// group at its CREATE2 address, the record of each key and the events.
contract FormStoreTest is TestBase {
    FormStore internal fs;

    bytes32 internal constant STORED_TOPIC = keccak256("Stored(bytes32,address,uint32)");

    function setUp() public {
        fs = new FormStore();
    }

    // ---------------------------------------------------------------------
    // Helpers
    // ---------------------------------------------------------------------

    /// Stores `g` and requires the revert `Refused(code, at)`.
    function _refused(bytes memory g, uint256 code, uint256 at, string memory what) internal {
        try fs.store(g) returns (bytes32[] memory) {
            revert(string.concat(what, ": stored; a refusal was expected"));
        } catch (bytes memory err) {
            assertEq(err.length, 68, string.concat(what, ": length of the revert data"));
            uint256 word;
            uint256 c;
            uint256 a;
            assembly ("memory-safe") {
                word := mload(add(err, 0x20))
                c := mload(add(err, 0x24))
                a := mload(add(err, 0x44))
            }
            assertEq(bytes32(bytes4(bytes32(word))), bytes32(IFormStore.Refused.selector), what);
            assertEq(c, code, string.concat(what, ": code"));
            assertEq(a, at, string.concat(what, ": position"));
        }
    }

    /// Stores `g` and requires the revert `NotCreated()`.
    function _notCreated(bytes memory g) internal {
        try fs.store(g) returns (bytes32[] memory) {
            revert("stored; NotCreated was expected");
        } catch (bytes memory err) {
            assertEq(err, abi.encodeWithSelector(IFormStore.NotCreated.selector), "NotCreated");
        }
    }

    /// The address of the code of `g` by the rule of `FORMAT.md` section
    /// 12.4, computed here without the store.
    function _codeAddress(bytes memory g) internal view returns (address) {
        bytes memory creation = abi.encodePacked(hex"63", uint32(g.length + 1), hex"80600e6000396000f300", g);
        bytes32 h = keccak256(abi.encodePacked(hex"ff", address(fs), keccak256(g), keccak256(creation)));
        return address(uint160(uint256(h)));
    }

    function _assertStored(bytes memory g, bytes32[] memory keys) internal view {
        address code = _codeAddress(g);
        assertEq(code.code, bytes.concat(hex"00", g), "the code is 0x00 and the group");
        bytes32 h = keccak256(g);
        for (uint256 p = 0; p < keys.length; ++p) {
            assertEq(keys[p], FormCodec.keyOf(h, p), "key");
            assertTrue(fs.stored(keys[p]), "stored");
            (address c, uint32 position) = fs.codeOf(keys[p]);
            assertEq(c, code, "code address");
            assertEq(position, p, "position");
        }
    }

    // ---------------------------------------------------------------------
    // Storing
    // ---------------------------------------------------------------------

    function test_store_example1() public {
        bytes memory g = V.EXAMPLE1;
        vm.recordLogs();
        bytes32[] memory keys = fs.store(g);
        Vm.Log[] memory logs = vm.getRecordedLogs();
        assertEq(keys.length, 2, "number of keys");
        assertEq(keys[0], V.EXAMPLE1_KEY0, "key of Nat.arms");
        assertEq(keys[1], V.EXAMPLE1_KEY1, "key of Nat");
        _assertStored(g, keys);
        address code = _codeAddress(g);
        assertEq(logs.length, 2, "one event for each member");
        for (uint256 p = 0; p < 2; ++p) {
            assertEq(logs[p].emitter, address(fs), "emitter");
            assertEq(logs[p].topics.length, 3, "topics");
            assertEq(logs[p].topics[0], STORED_TOPIC, "event");
            assertEq(logs[p].topics[1], keys[p], "event key");
            assertEq(logs[p].topics[2], bytes32(uint256(uint160(code))), "event code");
            assertEq(logs[p].data, abi.encode(uint32(p)), "event position");
        }
    }

    function test_store_twice_changes_nothing() public {
        bytes memory g = V.EXAMPLE1;
        bytes32[] memory first = fs.store(g);
        vm.recordLogs();
        bytes32[] memory second = fs.store(g);
        assertEq(vm.getRecordedLogs().length, 0, "no event the second time");
        assertEq(second.length, first.length, "number of keys");
        for (uint256 p = 0; p < first.length; ++p) {
            assertEq(second[p], first[p], "same key");
        }
        _assertStored(g, second);
    }

    function test_store_twice_one_member() public {
        // A group of one member has only key 0.
        bytes memory g = B.group1(B.typ2(), B.enu("a"));
        bytes32[] memory first = fs.store(g);
        vm.recordLogs();
        bytes32[] memory second = fs.store(g);
        assertEq(vm.getRecordedLogs().length, 0, "no event the second time");
        assertEq(second.length, 1, "number of keys");
        assertEq(second[0], first[0], "same key");
        _assertStored(g, second);
    }

    function test_store_example2_needs_example1() public {
        _refused(V.EXAMPLE2, FormCodec.UNKNOWN_KEY, 14, "example 2 alone");
        fs.store(V.EXAMPLE1);
        bytes32[] memory keys = fs.store(V.EXAMPLE2);
        assertEq(keys.length, 1, "number of keys");
        assertEq(keys[0], V.EXAMPLE2_KEY0, "key of Nat.double");
        _assertStored(V.EXAMPLE2, keys);
    }

    function test_store_any_caller() public {
        StoreCaller caller = new StoreCaller();
        bytes32[] memory keys = caller.storeIn(fs, V.EXAMPLE1);
        assertEq(keys[0], V.EXAMPLE1_KEY0, "key");
        assertTrue(fs.stored(V.EXAMPLE1_KEY0), "stored");
    }

    function test_unstored_key() public view {
        assertTrue(!fs.stored(V.EXAMPLE1_KEY0), "not stored");
        (address code, uint32 position) = fs.codeOf(V.EXAMPLE1_KEY0);
        assertEq(code, address(0), "no code");
        assertEq(position, 0, "position 0");
        (code, position) = fs.codeOf(bytes32(0));
        assertEq(code, address(0), "no code for zero");
    }

    function test_refusal_stores_nothing() public {
        _refused(V.EXAMPLE1_OTHER_ORDER, FormCodec.NOT_CANONICAL, 0, "other order");
        bytes memory g = V.EXAMPLE1_OTHER_ORDER;
        bytes32 h = keccak256(g);
        assertTrue(!fs.stored(FormCodec.keyOf(h, 0)), "key 0 not stored");
        assertTrue(!fs.stored(FormCodec.keyOf(h, 1)), "key 1 not stored");
        assertEq(_codeAddress(g).code.length, 0, "no code");
    }

    // ---------------------------------------------------------------------
    // The refusals of FORMAT.md section 15
    // ---------------------------------------------------------------------

    function test_section15_decode() public {
        bytes memory g = V.EXAMPLE1;
        g[0] = 0x02;
        _refused(g, FormCodec.DECODE, 0, "version 2");
        g = V.EXAMPLE1;
        assembly ("memory-safe") {
            mstore(g, sub(mload(g), 1))
        }
        _refused(g, FormCodec.DECODE, 191, "without the last byte");
    }

    function test_section15_opaque() public {
        bytes memory g = V.EXAMPLE2;
        g[5] = 0x01;
        // Example 1 is not stored: check 2 runs before check 3.
        _refused(g, FormCodec.OPAQUE, 0, "opaque, example 1 not stored");
        fs.store(V.EXAMPLE1);
        _refused(g, FormCodec.OPAQUE, 0, "opaque, example 1 stored");
        // The other order of example 1: check 2 runs before check 6.
        g = V.EXAMPLE1_OTHER_ORDER;
        g[5] = 0x01;
        _refused(g, FormCodec.OPAQUE, 0, "opaque, other order");
    }

    function test_section15_order_and_component() public {
        _refused(V.EXAMPLE1_OTHER_ORDER, FormCodec.NOT_CANONICAL, 0, "other order");
        // Check 6 runs before check 7.
        _refused(V.LATE_CALLEE, FormCodec.NOT_CANONICAL, 0, "late callee");
        // Check 5 runs before check 6 (the two members are also tied).
        _refused(V.TWO_COMPONENTS, FormCodec.NOT_CANONICAL, 1, "two components");
        _refused(V.TIED_PAIR, FormCodec.TIED, 0, "tied pair");
    }

    function test_section15_not_closed() public {
        _refused(V.OPEN_BODY, FormCodec.NOT_CLOSED, 0, "open body");
    }

    // ---------------------------------------------------------------------
    // The order of the checks
    // ---------------------------------------------------------------------

    function test_check_order_unknown_key_before_not_closed() public {
        bytes memory g = B.group1(B.key(keccak256("not stored")), B.var_(0));
        // The key node is the type, at offset 14.
        _refused(g, FormCodec.UNKNOWN_KEY, 14, "unknown key");
    }

    function test_check_order_not_closed_before_component() public {
        // Two members that do not name each other; member 1 is open.
        bytes memory g = B.group2(B.typ2(), B.enu("a"), B.typ2(), B.var_(0));
        _refused(g, FormCodec.NOT_CLOSED, 1, "not closed");
    }

    function test_check_order_decode_before_opaque() public {
        bytes memory g = V.EXAMPLE2;
        g[5] = 0x01;
        g[290] = 0x00;
        // The `Prj` at 286 now reads distance 0x00000000, so it is refused.
        _refused(g, FormCodec.DECODE, 286, "decode");
    }

    function test_check_order_decode_before_unknown_key() public {
        // Example 1 is not stored, so the key at 14 is unknown.
        bytes memory g = V.EXAMPLE2;
        g[290] = 0x00;
        _refused(g, FormCodec.DECODE, 286, "decode");
    }

    function test_check_order_opaque_before_not_closed() public {
        bytes memory g = V.OPEN_BODY;
        g[5] = 0x01;
        _refused(g, FormCodec.OPAQUE, 0, "open body, opaque");
        // Member 0 is open and member 1 is opaque: the refusal names member
        // 1.
        uint8[] memory flags = new uint8[](2);
        B.Term[] memory types = new B.Term[](2);
        B.Term[] memory bodies = new B.Term[](2);
        flags[1] = 1;
        types[0] = B.typ2();
        types[1] = B.typ2();
        bodies[0] = B.var_(0);
        bodies[1] = B.enu("a");
        _refused(B.group(flags, types, bodies), FormCodec.OPAQUE, 1, "member 0 open, member 1 opaque");
    }

    function test_check_order_opaque_before_component() public {
        bytes memory g = V.TWO_COMPONENTS;
        g[5] = 0x01;
        _refused(g, FormCodec.OPAQUE, 0, "two components, opaque");
    }

    function test_check_order_unknown_key_before_component() public {
        // Two members that do not name each other. The key is the body of
        // member 1, at offset 57 (header 23, type 12, Enu 10, type 12).
        bytes memory g = B.group2(B.typ2(), B.enu("a"), B.typ2(), B.key(keccak256("not stored")));
        _refused(g, FormCodec.UNKNOWN_KEY, 57, "unknown key");
    }

    function test_check_order_unknown_key_before_order() public {
        B.Term memory unknown = B.key(keccak256("not stored"));
        // Member 0 makes a live call to member 1, as in the group "late
        // callee" of FORMAT.md section 15. The key is the type of member 0,
        // the first node, at offset 23.
        bytes memory g = B.group2(unknown, B.app(1, B.ref(1), B.lab("()")), B.typ2(), B.sig(1, B.ref(0), B.enu("()")));
        _refused(g, FormCodec.UNKNOWN_KEY, 23, "unknown key, late callee");
        // Equal placeholder encodings, as in the group "tied" of section 15,
        // with the key as the type of both members.
        g = B.group2(unknown, B.sig(1, B.ref(1), B.enu("()")), unknown, B.sig(1, B.ref(0), B.enu("()")));
        _refused(g, FormCodec.UNKNOWN_KEY, 23, "unknown key, tied");
    }

    function test_check_order_not_closed_before_order() public {
        // Member 0 makes a live call to member 1; member 1 is open.
        B.Term memory openBody = B.tup(1, B.var_(0), B.sig(1, B.ref(0), B.enu("()")));
        bytes memory g = B.group2(B.typ2(), B.app(1, B.ref(1), B.lab("()")), B.typ2(), openBody);
        _refused(g, FormCodec.NOT_CLOSED, 1, "not closed, late callee");
        // Equal placeholder encodings; both members are open.
        B.Term memory b0 = B.tup(1, B.var_(0), B.sig(1, B.ref(1), B.enu("()")));
        g = B.group2(B.typ2(), b0, B.typ2(), openBody);
        _refused(g, FormCodec.NOT_CLOSED, 0, "not closed, tied");
    }

    /// `λ1 x => (x, x)`: a body that fails check 7, since a Q1 variable is
    /// used two times.
    function _twice() internal pure returns (B.Term memory) {
        return B.lam(1, B.tup(1, B.var_(0), B.var_(0)));
    }

    function test_check_order_before_not_live() public {
        // Each group below also fails check 7. The earlier check gives the
        // refusal.
        // Check 2.
        uint8[] memory flags = new uint8[](1);
        B.Term[] memory types = new B.Term[](1);
        B.Term[] memory bodies = new B.Term[](1);
        flags[0] = 1;
        types[0] = B.typ2();
        bodies[0] = _twice();
        _refused(B.group(flags, types, bodies), FormCodec.OPAQUE, 0, "opaque");
        // Check 3: the key node is at offset 36 (header 14, type 12, two Var
        // nodes 10).
        B.Term memory body = B.lam(1, B.tup(1, B.var_(0), B.tup(1, B.var_(0), B.key(keccak256("not stored")))));
        _refused(B.group1(B.typ2(), body), FormCodec.UNKNOWN_KEY, 36, "unknown key");
        // Check 4: Var 0 is free, and the call of itself does not descend.
        body = B.tup(1, B.app(1, B.ref(0), B.lab("a")), B.var_(0));
        _refused(B.group1(B.typ2(), body), FormCodec.NOT_CLOSED, 0, "not closed");
        // Check 5: the two members do not name each other.
        _refused(B.group2(B.typ2(), _twice(), B.typ2(), B.enu("a")), FormCodec.NOT_CANONICAL, 1, "one component");
        // Check 6, tied: equal placeholder encodings, each naming the other
        // at a dead position.
        B.Term memory b0 = B.lam(1, B.tup(1, B.var_(0), B.tup(1, B.var_(0), B.sig(1, B.ref(1), B.enu("()")))));
        B.Term memory b1 = B.lam(1, B.tup(1, B.var_(0), B.tup(1, B.var_(0), B.sig(1, B.ref(0), B.enu("()")))));
        _refused(B.group2(B.typ2(), b0, B.typ2(), b1), FormCodec.TIED, 0, "tied");
    }

    function test_unknown_key_first_in_offset_order() public {
        fs.store(V.EXAMPLE1);
        // The type names a stored key; the body names two keys that are not
        // stored. The refusal names the first of them.
        B.Term memory body = B.app(1, B.key(keccak256("first")), B.key(keccak256("second")));
        bytes memory g = B.group1(B.key(V.EXAMPLE1_KEY1), body);
        _refused(g, FormCodec.UNKNOWN_KEY, 47, "first unknown key");
    }

    // ---------------------------------------------------------------------
    // Groups that are stored
    // ---------------------------------------------------------------------

    function test_store_callee_first_group() public {
        // Member A makes a live call to member B; B names A only in its
        // type. The order is [B, A].
        B.Term memory typeOfB = B.sig(1, B.ref(1), B.enu("()"));
        B.Term memory bodyOfA = B.app(1, B.ref(0), B.lab("a"));
        bytes memory g = B.group2(typeOfB, B.enu("z"), B.typ2(), bodyOfA);
        bytes32[] memory keys = fs.store(g);
        assertEq(keys.length, 2, "number of keys");
        _assertStored(g, keys);
        // The order [A, B] is refused.
        typeOfB = B.sig(1, B.ref(0), B.enu("()"));
        bodyOfA = B.app(1, B.ref(1), B.lab("a"));
        _refused(B.group2(B.typ2(), bodyOfA, typeOfB, B.enu("z")), FormCodec.NOT_CANONICAL, 0, "[A, B]");
    }

    function test_store_descending_recursion() public {
        // λ{(,): λ{.S: λ{(,): λp λu => (f p)}; λ{}}}: a call of itself on a
        // field of its argument.
        B.Term memory call = B.app(1, B.ref(0), B.var_(1));
        B.Term memory body = B.prj(B.mat("S", B.prj(B.lam(1, B.lam(1, call))), B.efq()));
        bytes memory g = B.group1(B.typ2(), body);
        _assertStored(g, fs.store(g));
    }

    // ---------------------------------------------------------------------
    // The shared vectors of vectors/checks.json
    // ---------------------------------------------------------------------

    /// Each vector of `CHECKS`, which the Rust tests also read, in a store
    /// that holds exactly the keys the vector lists as stored: the store
    /// gives the vector's refusal code and position, or stores the group
    /// when the code is 0. The record of each listed key is written to the
    /// store's storage (slot 0 is the map of keys), since no group of the
    /// file has those keys. The state is set back after each vector.
    function test_shared_vectors() public {
        string memory json = vm.readFile(CHECKS);
        uint256 n = 0;
        while (vm.keyExistsJson(json, vectorAt(n, ""))) {
            string memory name = vm.parseJsonString(json, vectorAt(n, ".name"));
            bytes memory g = vm.parseJsonBytes(json, vectorAt(n, ".group"));
            bytes32[] memory held = vm.parseJsonBytes32Array(json, vectorAt(n, ".stored"));
            uint256 code = vm.parseJsonUint(json, vectorAt(n, ".code"));
            uint256 at = vm.parseJsonUint(json, vectorAt(n, ".at"));
            uint256 saved = vm.snapshotState();
            for (uint256 i = 0; i < held.length; ++i) {
                bytes32 slot = keccak256(abi.encode(held[i], uint256(0)));
                vm.store(address(fs), slot, bytes32(uint256(uint160(address(this)))));
                assertTrue(fs.stored(held[i]), string.concat(name, ": the listed key is stored"));
            }
            if (code == 0) {
                _assertStored(g, fs.store(g));
            } else {
                _refused(g, code, at, name);
            }
            vm.revertToState(saved);
            n += 1;
        }
        assertTrue(n > 0, "the file has vectors");
    }

    function test_store_ill_typed_group() public {
        // `(.a .b)`: a label applied to a label. The store runs no type
        // check.
        bytes memory g = B.group1(B.typ2(), B.app(1, B.lab("a"), B.lab("b")));
        _assertStored(g, fs.store(g));
    }

    // ---------------------------------------------------------------------
    // Check 7: not live
    // ---------------------------------------------------------------------

    function test_not_live_uses() public {
        _refused(B.group1(B.typ2(), _twice()), FormCodec.NOT_LIVE, 0, "lam1 x => (x, x)");
        _refused(B.group1(B.typ2(), B.lam(0, B.var_(0))), FormCodec.NOT_LIVE, 0, "lam0 x => x");
    }

    function test_not_live_calls() public {
        _refused(B.group1(B.typ2(), B.ref(0)), FormCodec.NOT_LIVE, 0, "itself at the top");
        B.Term memory body = B.lam(1, B.app(1, B.ref(0), B.var_(0)));
        _refused(B.group1(B.typ2(), body), FormCodec.NOT_LIVE, 0, "lamx => (f x)");
        // λ{(,): λ{.S: λ{(,): λp λu => (f u)}; λ{}}}: u is not a field.
        B.Term memory call = B.app(1, B.ref(0), B.var_(0));
        body = B.prj(B.mat("S", B.prj(B.lam(1, B.lam(1, call))), B.efq()));
        _refused(B.group1(B.typ2(), body), FormCodec.NOT_LIVE, 0, "f u");
    }

    function test_not_live_second_member() public {
        // The order [B, A] of `test_store_callee_first_group`, with A using
        // its Q1 variable two times.
        B.Term memory typeOfB = B.sig(1, B.ref(1), B.enu("()"));
        B.Term memory callB = B.app(1, B.ref(0), B.lab("a"));
        B.Term memory bodyOfA = B.lam(1, B.tup(1, B.var_(0), B.tup(1, B.var_(0), callB)));
        _refused(B.group2(typeOfB, B.enu("z"), B.typ2(), bodyOfA), FormCodec.NOT_LIVE, 1, "member 1");
    }

    // ---------------------------------------------------------------------
    // Other orders of the same members
    // ---------------------------------------------------------------------

    /// The group `g` with member `p` moved to position `perm[p]`, and the
    /// position `q` of each tag 0x13 node written as `perm[q]`. The ranges
    /// move unchanged otherwise, since child distances are relative.
    function _permuted(bytes memory g, uint256[] memory perm) internal pure returns (bytes memory) {
        (bool ok,, FormCodec.Layout memory lay) = FormCodec.decode(g);
        assertTrue(ok, "the group decodes");
        uint256[] memory from = new uint256[](lay.k);
        for (uint256 p = 0; p < lay.k; ++p) {
            from[perm[p]] = p;
        }
        bytes memory header = abi.encodePacked(hex"01", uint32(lay.k));
        bytes memory nodes = "";
        for (uint256 i = 0; i < lay.k; ++i) {
            uint256 p = from[i];
            header = bytes.concat(header, _entry(lay, p, lay.n0 + nodes.length));
            nodes = bytes.concat(nodes, _movedRange(g, lay.start[p], lay.end[p], perm));
        }
        return bytes.concat(header, nodes);
    }

    /// The member entry of member `p` of `lay`, when its range starts at
    /// offset `at`.
    function _entry(FormCodec.Layout memory lay, uint256 p, uint256 at) internal pure returns (bytes memory) {
        uint256 start = lay.start[p];
        return abi.encodePacked(
            uint8(lay.flags[p]), uint32(at + lay.typeRoot[p] - start), uint32(at + lay.bodyRoot[p] - start)
        );
    }

    /// The bytes `start` to `end` of `g`, with each tag 0x13 position `q`
    /// written as `perm[q]`.
    function _movedRange(bytes memory g, uint256 start, uint256 end, uint256[] memory perm)
        internal
        pure
        returns (bytes memory r)
    {
        r = new bytes(end - start);
        for (uint256 o = start; o < end; ++o) {
            r[o - start] = g[o];
        }
        for (uint256 o = start; o < end; o += FormCodec.nodeSize(g, o)) {
            if (FormCodec.tagAt(g, o) != FormCodec.TAG_REF_MEMBER) continue;
            bytes4 q = bytes4(uint32(perm[FormCodec.u32At(g, o + 1)]));
            for (uint256 b = 0; b < 4; ++b) {
                r[o - start + 1 + b] = q[b];
            }
        }
    }

    /// Order `i` (0 to 5) of the positions 0, 1 and 2. Order 0 changes
    /// nothing.
    function _order3(uint256 i) internal pure returns (uint256[] memory p) {
        p = new uint256[](3);
        uint256 first = i / 2;
        uint256 low = first == 0 ? 1 : 0;
        uint256 high = first == 2 ? 1 : 2;
        p[0] = first;
        p[1] = i % 2 == 0 ? low : high;
        p[2] = i % 2 == 0 ? high : low;
    }

    function test_permuted_example1_is_the_other_order() public pure {
        uint256[] memory swap = new uint256[](2);
        swap[0] = 1;
        swap[1] = 0;
        assertEq(_permuted(V.EXAMPLE1, swap), V.EXAMPLE1_OTHER_ORDER, "example 1, swapped");
        assertEq(_permuted(V.EXAMPLE1_OTHER_ORDER, swap), V.EXAMPLE1, "the other order, swapped");
    }

    function test_reordered_members_give_one_group() public {
        // The store accepts one order of the same three members, whatever
        // order a book gives them in. A group holds no names (FORMAT.md
        // section 5), so a book with other names gives the same bytes.
        // Member 2 calls member 0; members 0 and 1 name the next member at a
        // dead position.
        bytes memory canonical =
            B.group3(B.sig(1, B.ref(1), B.enu("a")), B.sig(1, B.ref(2), B.enu("b")), B.app(1, B.ref(0), B.lab("c")));
        uint256 accepted = 0;
        bytes32[] memory keys;
        for (uint256 i = 0; i < 6; ++i) {
            bytes memory g = _permuted(canonical, _order3(i));
            try fs.store(g) returns (bytes32[] memory got) {
                accepted += 1;
                keys = got;
                assertEq(g, canonical, "the order that is stored");
            } catch (bytes memory err) {
                assertEq(bytes32(bytes4(err)), bytes32(IFormStore.Refused.selector), "a refusal");
            }
        }
        assertEq(accepted, 1, "exactly one order is stored");
        _assertStored(canonical, keys);
        // Example 1 in its two orders: one key set.
        bytes32[] memory first = fs.store(V.EXAMPLE1);
        _refused(V.EXAMPLE1_OTHER_ORDER, FormCodec.NOT_CANONICAL, 0, "the other order");
        assertEq(first[0], V.EXAMPLE1_KEY0, "key of Nat.arms");
        assertEq(first[1], V.EXAMPLE1_KEY1, "key of Nat");
    }

    // ---------------------------------------------------------------------
    // The chain's caps on code and on creation code (FORMAT.md section 12.3)
    // ---------------------------------------------------------------------
    //
    // The code of a group is the group plus 1 byte, and its creation code is
    // the group plus 15 bytes (FORMAT.md section 12.4). The cap on code is
    // `code_size_limit` of foundry.toml, 98,304 bytes. These tests take the
    // cap on creation code of forge's EVM to be twice that cap, 196,608
    // bytes, as EIP-3860 sets it from the cap on code. The two tests of the
    // creation code fail when forge applies another cap on creation code.

    /// A group of `len` bytes (20 or more): one member, type `λ{}`, body a
    /// `Lab` whose label is `len - 20` zero bytes.
    function _bigGroup(uint256 len) internal pure returns (bytes memory g) {
        g = new bytes(len);
        bytes memory head =
            abi.encodePacked(hex"01", uint32(1), hex"00", uint32(14), uint32(15), hex"0f", hex"0d", uint32(len - 20));
        for (uint256 i = 0; i < head.length; ++i) {
            g[i] = head[i];
        }
    }

    function test_largest_group_under_the_cap() public {
        // The code is 1 byte longer than the group: 98,303 bytes give code of
        // 98,304 bytes, the cap that foundry.toml sets.
        bytes memory g = _bigGroup(98303);
        bytes32[] memory keys = fs.store(g);
        _assertStored(g, keys);
        assertEq(_codeAddress(g).code.length, 98304, "code length");
    }

    function test_group_over_the_cap_not_created() public {
        // Depends on `code_size_limit` of foundry.toml. 98,304 bytes give
        // code of 98,305 bytes, 1 byte over that cap. The creation code is
        // under the cap on creation code, so it runs, and the CREATE2 fails
        // on the code that it returns.
        bytes memory g = _bigGroup(98304);
        _notCreated(g);
        assertTrue(!fs.stored(FormCodec.keyOf(keccak256(g), 0)), "not stored");
    }

    function test_largest_creation_code_under_its_cap_not_created() public {
        // Depends on the cap on creation code of forge's EVM, twice
        // `code_size_limit` of foundry.toml. 196,593 bytes give creation code
        // of 196,608 bytes, equal to that cap. The creation code runs and
        // returns code over the cap on code, so the CREATE2 fails and store
        // reverts NotCreated.
        bytes memory g = _bigGroup(196593);
        _notCreated(g);
        assertTrue(!fs.stored(FormCodec.keyOf(keccak256(g), 0)), "not stored");
        assertEq(_codeAddress(g).code.length, 0, "no code");
    }

    function test_creation_code_over_its_cap_ends_with_no_revert_data() public {
        // Depends on the cap on creation code of forge's EVM, twice
        // `code_size_limit` of foundry.toml. 196,594 bytes give creation code
        // of 196,609 bytes, 1 byte over that cap. The CREATE2 instruction
        // stops the call of store itself (EIP-3860), before store can revert
        // NotCreated: the call ends with no revert data and uses all the gas
        // given to it.
        bytes memory g = _bigGroup(196594);
        bytes memory data = abi.encodeCall(IFormStore.store, (g));
        address target = address(fs);
        // A part of the test's gas, so that the test keeps gas for the
        // checks that follow.
        uint256 budget = gasleft() / 4;
        uint256 before = gasleft();
        (bool ok, bytes memory ret) = target.call{gas: budget}(data);
        uint256 used = before - gasleft();
        assertTrue(!ok, "not stored");
        assertEq(ret.length, 0, "no revert data");
        assertTrue(used >= budget, "all the gas given is used");
        bytes32 key = FormCodec.keyOf(keccak256(g), 0);
        assertTrue(!fs.stored(key), "no key");
        (address code, uint32 position) = fs.codeOf(key);
        assertEq(code, address(0), "no code address");
        assertEq(position, 0, "no position");
        assertEq(_codeAddress(g).code.length, 0, "no code");

        // The group 1 byte shorter, with less gas than the call above got,
        // passes the checks and reaches its CREATE2: the store reverts
        // NotCreated. So the call above did not fail for want of gas in the
        // checks.
        bytes memory shorter = _bigGroup(196593);
        uint256 less = gasleft() / 4;
        assertTrue(less < budget, "less gas than the call above");
        (ok, ret) = target.call{gas: less}(abi.encodeCall(IFormStore.store, (shorter)));
        assertTrue(!ok, "the shorter group is not stored");
        assertEq(ret, abi.encodeWithSelector(IFormStore.NotCreated.selector), "the shorter group: NotCreated");
    }
}
