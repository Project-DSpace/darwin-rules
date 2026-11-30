// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.38;

import {TestBase} from "../utils/TestBase.sol";
import {Groups, FixedStore} from "../utils/Groups.sol";
import {IFormEvaluator} from "../../src/IFormEvaluator.sol";
import {Slots} from "../../src/eval/Slots.sol";
import {Values} from "../../src/eval/Values.sol";
import {Env} from "../../src/eval/Env.sol";
import {Group} from "../../src/eval/Group.sol";
import {Machine, Runs, Frames} from "../../src/eval/Machine.sol";

/// The reference of `label(h)`, without a write.
function labelRef(bytes32 h) pure returns (bytes32) {
    return Values.make(Values.meta(Values.LABEL, 1, 0), h, 0, 0);
}

contract ValuesTest is TestBase {
    function test_a_label_is_kept_once() public {
        bytes32 a = Values.label(false, keccak256("Zero"));
        bytes32 b = Values.label(false, keccak256("Zero"));
        eq(a, b, "the same label has one reference");
        eq(a, labelRef(keccak256("Zero")), "make and put give the same reference");
        check(a != Values.label(false, keccak256("Succ")), "another label has another reference");
        eq(Values.labelOf(false, a), keccak256("Zero"), "label hash");
        eq(uint256(Values.kind(a)), uint256(Values.LABEL), "kind");
        check(Values.isData(a), "a label is data");
    }

    function test_data_flags() public {
        bytes32 l = Values.label(false, keccak256("A"));
        bytes32 c = Values.closure(false, (1 << 32) | 5, Env.EMPTY);
        bytes32 w = Values.waiting(false, (1 << 32) | 6, Env.EMPTY);
        bytes32 d = Values.dead(false, (1 << 32) | 7, Env.EMPTY);
        check(!Values.isData(c), "a closure is not data");
        check(!Values.isData(w), "a waiting call is not data");
        check(Values.isData(Values.PROOF_REF), "proof is data");
        check(Values.isData(Values.lazyNat(false, 2 ** 255)), "a lazy number is data");
        check(Values.isData(Values.lazyList(false, 3)), "a lazy list is data");
        check(Values.isData(Values.pair(false, 1, l, l)), "a pair of labels is data");
        check(Values.isData(Values.pair(false, 2, l, Values.PROOF_REF)), "a pair at Q2 of data is data");
        check(!Values.isData(Values.pair(false, 1, c, l)), "a live closure field is not data");
        check(!Values.isData(Values.pair(false, 1, l, c)), "a closure as the second field is not data");
        check(!Values.isData(Values.pair(false, 0, l, c)), "a closure as the second field at Q0 is not data");
        check(Values.isData(Values.pair(false, 0, d, l)), "a dead first field at Q0 is not read");
        check(Values.isData(Values.pair(false, 0, c, l)), "a closure as the first field at Q0 is not read");
        bytes32 inner = Values.pair(false, 1, l, c);
        check(!Values.isData(Values.pair(false, 1, l, inner)), "the flag of a pair is that of its fields");
    }

    function test_kinds_and_quantities() public {
        bytes32 l = Values.label(false, keccak256("A"));
        bytes32 d = Values.dead(false, (1 << 32) | 7, Env.EMPTY);
        eq(uint256(Values.pairQ(Values.pair(false, 0, l, l))), 0, "Q0");
        eq(uint256(Values.pairQ(Values.pair(false, 1, l, l))), 1, "Q1");
        eq(uint256(Values.pairQ(Values.pair(false, 2, l, l))), 2, "Q2");
        check(Values.pair(false, 1, l, l) != Values.pair(false, 2, l, l), "the quantity is part of a pair");
        check(Values.pair(false, 1, l, l) == Values.pair(false, 1, l, l), "equal pairs have one reference");
        check(!Values.isValue(d), "a dead term is not a value");
        check(!Values.isValue(Env.EMPTY), "the empty environment is not a value");
        check(Values.isValue(Values.PROOF_REF), "proof is a value");
        check(Values.isLazy(Values.lazyList(false, 0)), "a lazy list is lazy");
        check(!Values.isLazy(l), "a label is not lazy");
        check(
            Values.closure(false, (1 << 32) | 5, Env.EMPTY) != Values.waiting(false, (1 << 32) | 5, Env.EMPTY),
            "the kind is part of a reference"
        );
    }

    function test_parts_read_back() public {
        bytes32 l = Values.label(false, keccak256("A"));
        bytes32 e = Env.push(false, Env.EMPTY, l);
        bytes32 c = Values.closure(false, (1 << 32) | 5, e);
        bytes32 p = Values.pair(false, 1, c, l);
        (bytes32 a, bytes32 b) = Values.pairOf(false, p);
        eq(a, c, "first field");
        eq(b, l, "second field");
        (uint256 t, bytes32 e2) = Values.termOf(false, c);
        eq(t, (1 << 32) | 5, "node pointer");
        eq(e2, e, "environment");
        eq(Values.lazyOf(false, Values.lazyNat(false, 2 ** 255 + 9)), 2 ** 255 + 9, "lazy number");
        eq(Values.lazyOf(false, Values.lazyList(false, 0)), 0, "lazy list 0 writes no word");
    }

    function test_transient_storage_is_separate() public {
        bytes32 v = Values.lazyNat(true, 5);
        eq(Values.lazyOf(true, v), 5, "read in transient storage");
        eq(Values.lazyOf(false, v), 0, "not in storage");
    }

    /// `Values.meta` masks `flags` to three bits and `len_` to 32 bits, so
    /// neither `Values.meta` nor `Values.pair` can set bit 247 (`Values.MEM`)
    /// or overwrite the kind byte on a stored or transient reference.
    function test_meta_and_pair_mask_flags_below_memory_tag() public {
        uint256 m = Values.meta(Values.PAIR, 0x1ff, type(uint256).max);
        eq(m >> 248, uint256(Values.PAIR), "kind is preserved");
        eq(m & Values.MEM, 0, "MEM bit is clear");
        eq((m >> 240) & 0xff, 7, "flags masked to 3 bits");
        eq((m >> 208) & 0xffffffff, 0xffffffff, "length masked to 32 bits");

        uint256 mFlags = Values.meta(Values.LABEL, type(uint256).max, 0);
        eq(mFlags >> 248, uint256(Values.LABEL), "oversized flags preserve kind");
        eq(mFlags & Values.MEM, 0, "oversized flags leave MEM bit clear");
        eq((mFlags >> 240) & 0xff, 7, "oversized flags masked to 3 bits");
        eq((mFlags >> 208) & 0xffffffff, 0, "zero length preserved");

        bytes32 l1 = Values.label(Values.TRANSIENT, keccak256("A"));
        bytes32 l2 = Values.label(Values.TRANSIENT, keccak256("B"));
        uint8[3] memory qs = [uint8(0x40), uint8(0x41), uint8(0xff)];
        for (uint256 i = 0; i < qs.length; i++) {
            bytes32 p = Values.pair(Values.TRANSIENT, qs[i], l1, l2);
            eq(uint256(p) & Values.MEM, 0, "pair never sets MEM on transient ref");
            eq(uint256(Values.kind(p)), uint256(Values.PAIR), "pair kind");
            (bytes32 a, bytes32 b) = Values.pairOf(Values.TRANSIENT, p);
            eq(a, l1, "first field reads back");
            eq(b, l2, "second field reads back");
        }
    }
}

contract EnvTest is TestBase {
    uint256 internal constant N = 40;

    function test_every_slot_is_found() public {
        _everySlot(false);
    }

    function test_every_slot_is_found_in_transient_storage() public {
        _everySlot(true);
    }

    function _everySlot(bool tr) internal {
        bytes32[] memory envs = new bytes32[](N + 1);
        envs[0] = Env.EMPTY;
        for (uint256 k = 0; k < N; k++) {
            envs[k + 1] = Env.push(tr, envs[k], labelRef(bytes32(k + 1)));
        }
        for (uint256 d = 0; d <= N; d++) {
            bytes32 e = envs[d];
            eq(Env.len(e), d, "length");
            for (uint256 i = 0; i < d; i++) {
                (bytes32 s, bool ok) = Env.at(tr, e, i);
                check(ok, "an index below the length is found");
                // Index 0 is the slot added last.
                eq(s, labelRef(bytes32(d - i)), "slot");
            }
            (bytes32 s2, bool ok2) = Env.at(tr, e, d);
            check(!ok2 && s2 == 0, "the index equal to the length is not found");
        }
    }

    /// The jumps follow `MACHINE.md` section 4.4, checked against the rule
    /// written on lengths.
    function test_jumps_follow_the_rule() public {
        uint256[] memory jumpLen = new uint256[](N + 1);
        bytes32 e = Env.EMPTY;
        for (uint256 c = 1; c <= N; c++) {
            uint256 prev = c - 1;
            uint256 expected = prev;
            if (prev >= 1) {
                uint256 j = jumpLen[prev];
                if (j >= 1 && prev - j == j - jumpLen[j]) expected = jumpLen[j];
            }
            jumpLen[c] = expected;
            e = Env.push(false, e, labelRef(bytes32(c)));
            eq(Env.len(e), c, "length");
            eq(Env.len(Env.nextOf(false, e)), prev, "next");
            eq(Env.len(Env.jumpOf(false, e)), expected, "jump");
            eq(Env.slotOf(false, e), labelRef(bytes32(c)), "slot");
        }
    }

    /// An environment longer than 255 slots keeps its length and finds
    /// every slot: `len` is a `u32` (`MACHINE.md` section 4.4).
    function test_a_long_environment() public {
        uint256 n = 300;
        bytes32 e = Env.EMPTY;
        for (uint256 k = 1; k <= n; k++) {
            e = Env.push(true, e, labelRef(bytes32(k)));
        }
        eq(Env.len(e), n, "length");
        for (uint256 i = 0; i < n; i++) {
            (bytes32 s, bool ok) = Env.at(true, e, i);
            check(ok, "an index below the length is found");
            eq(s, labelRef(bytes32(n - i)), "slot");
        }
        (, bool ok2) = Env.at(true, e, n);
        check(!ok2, "the index equal to the length is not found");
    }

    /// A lookup visits a number of cells that grows as the logarithm of the
    /// length (`MACHINE.md` section 4.4): in an environment of 1024 slots,
    /// at most `2 * log2(1024) + 1` cells for every index. A visit reads at
    /// most three words (`jump`, coded in word 2 or word 1, then `next`),
    /// and the slot is one more read.
    function test_a_lookup_reads_logarithmically_many_words() public {
        uint256 n = 1024;
        uint256 bound = 3 * (2 * 10 + 1) + 1;
        bytes32 e = Env.EMPTY;
        for (uint256 k = 1; k <= n; k++) {
            e = Env.push(false, e, labelRef(bytes32(k)));
        }
        for (uint256 i = 0; i < n; i++) {
            vm.record();
            (bytes32 s, bool ok) = Env.at(false, e, i);
            (bytes32[] memory reads,) = vm.accesses(address(this));
            check(ok && s == labelRef(bytes32(n - i)), "slot");
            check(reads.length <= bound, "a lookup reads at most a logarithmic number of words");
        }
    }

    function test_equal_cells_have_one_reference() public {
        bytes32 a = Env.push(false, Env.EMPTY, Values.PROOF_REF);
        bytes32 b = Env.push(false, Env.EMPTY, Values.PROOF_REF);
        eq(a, b, "the same slot on the same environment");
        check(Env.push(false, a, Values.PROOF_REF) != a, "a longer environment");
        eq(uint256(Values.kind(a)), uint256(Values.CELL), "kind");
    }
}

contract GroupTest is TestBase {
    address internal constant NAT = address(0x1000);
    address internal constant DOUBLE = address(0x2000);
    address internal constant SHAPES = address(0x3000);

    function setUp() public {
        vm.etch(NAT, Groups.code(Groups.nat()));
        vm.etch(DOUBLE, Groups.code(Groups.natDouble()));
        // Not a group: nodes only, for the reads below.
        //  0: Efq
        //  1: Lam Q1, f at 0
        //  7: Var 0
        // 12: App Q1, f at 1, x at 7
        // 22: Var 1
        // 27: App Q1, f at 12, x at 22
        vm.etch(
            SHAPES,
            hex"00" hex"0f" hex"070100000001" hex"0000000000" hex"08010000000b00000005" hex"0000000001"
            hex"08010000000f00000005"
        );
    }

    function test_body_roots() public view {
        eq(Group.bodyRoot(NAT, 0), Group.ptr(NAT, 121), "Nat.arms");
        eq(Group.bodyRoot(NAT, 1), Group.ptr(NAT, 191), "Nat");
        eq(Group.bodyRoot(DOUBLE, 0), Group.ptr(DOUBLE, 286), "Nat.double");
    }

    function test_pointer_parts() public pure {
        uint256 p = Group.ptr(NAT, 121);
        check(Group.codeAt(p) == NAT, "code");
        eq(Group.offsetOf(p), 121, "offset");
        check(p != 0, "a pointer is not 0");
    }

    function test_mat_and_its_label() public view {
        Group.Node memory n = Group.read(Group.ptr(NAT, 121));
        eq(uint256(n.tag), uint256(Group.MAT), "tag");
        eq(n.c0, Group.ptr(NAT, 66), "h");
        eq(n.c1, Group.ptr(NAT, 104), "m");
        eq(n.n, 4, "label length");
        eq(n.lab, 130, "label offset");
        eq(n.p, Group.ptr(NAT, 121), "own pointer");
        eq(Group.labelHash(n), keccak256("Zero"), "label hash");
        eq(Group.labelHash(n), 0x3983b4460d01879651d35150379070ca757b73fbb4d27d8b95411fbe423d6c71, "FORMAT.md");
        n = Group.read(Group.ptr(NAT, 104));
        eq(Group.labelHash(n), keccak256("Succ"), "Succ");
        eq(n.c0, Group.ptr(NAT, 93), "h of Succ");
        eq(n.c1, Group.ptr(NAT, 103), "m of Succ");
    }

    function test_labels() public view {
        Group.Node memory n = Group.read(Group.ptr(NAT, 44));
        eq(uint256(n.tag), uint256(Group.LAB), "tag");
        eq(n.n, 2, "length");
        eq(n.lab, 45, "label offset");
        eq(Group.labelHash(n), keccak256("Q2"), "Q2");
        n = Group.read(Group.ptr(DOUBLE, 99));
        eq(Group.labelHash(n), 0x861731d50c3880a2ca1994d5ec287b94b2f4bd832a67d3e41c08177bdd5674fe, "()");
    }

    function test_binders_and_pairs() public view {
        Group.Node memory n = Group.read(Group.ptr(NAT, 56));
        eq(uint256(n.tag), uint256(Group.ALL), "All");
        eq(uint256(n.q), 1, "All quantity");
        eq(n.c0, Group.ptr(NAT, 23), "All A");
        eq(n.c1, Group.ptr(NAT, 51), "All B");
        n = Group.read(Group.ptr(DOUBLE, 240));
        eq(uint256(n.tag), uint256(Group.LAM), "Lam");
        eq(uint256(n.q), 1, "Lam quantity");
        eq(n.c0, Group.ptr(DOUBLE, 225), "Lam f");
        n = Group.read(Group.ptr(DOUBLE, 106));
        eq(uint256(n.tag), uint256(Group.TUP), "Tup");
        eq(n.c0, Group.ptr(DOUBLE, 90), "Tup a");
        eq(n.c1, Group.ptr(DOUBLE, 99), "Tup b");
        n = Group.read(Group.ptr(DOUBLE, 286));
        eq(uint256(n.tag), uint256(Group.PRJ), "Prj");
        eq(n.c0, Group.ptr(DOUBLE, 269), "Prj h");
        n = Group.read(Group.ptr(NAT, 51));
        eq(uint256(n.tag), uint256(Group.TYP), "Typ");
        eq(n.c0, Group.ptr(NAT, 44), "Typ child");
        n = Group.read(Group.ptr(NAT, 191));
        eq(uint256(n.tag), uint256(Group.SIG), "Sig");
        eq(n.c0, Group.ptr(NAT, 150), "Sig A");
        eq(n.c1, Group.ptr(NAT, 181), "Sig B");
    }

    function test_references_and_variables() public view {
        // FORMAT.md section 13: offset 171 is the reference to member 0
        // (`Nat.arms`), offset 77 the reference to member 1 (`Nat`).
        Group.Node memory n = Group.read(Group.ptr(NAT, 171));
        eq(uint256(n.tag), uint256(Group.REF_POS), "reference to a member");
        eq(n.n, 0, "position");
        n = Group.read(Group.ptr(NAT, 77));
        eq(uint256(n.tag), uint256(Group.REF_POS), "reference to a member");
        eq(n.n, 1, "position");
        n = Group.read(Group.ptr(NAT, 176));
        eq(uint256(n.tag), uint256(Group.VAR), "Var");
        eq(n.n, 0, "index");
        n = Group.read(Group.ptr(DOUBLE, 14));
        eq(uint256(n.tag), uint256(Group.REF_KEY), "reference by key");
        eq(n.key, Groups.NAT_KEY, "key");
        n = Group.read(Group.ptr(NAT, 23));
        eq(uint256(n.tag), uint256(Group.ENU), "Enu");
        eq(n.n, 2, "count");
        n = Group.read(Group.ptr(NAT, 103));
        eq(uint256(n.tag), uint256(Group.EFQ), "Efq");
        eq(n.c0, 0, "no child");
    }

    function test_heads_and_match_nodes() public view {
        Group.Node memory n = Group.read(Group.ptr(NAT, 181));
        eq(uint256(n.tag), uint256(Group.APP), "App");
        eq(n.c0, Group.ptr(NAT, 171), "App f");
        eq(n.c1, Group.ptr(NAT, 176), "App x");
        (uint256 h, uint8 tag) = Group.head(Group.ptr(NAT, 181));
        eq(h, Group.ptr(NAT, 171), "head");
        eq(uint256(tag), uint256(Group.REF_POS), "head tag");
        check(!Group.isMatchNode(n), "a call of a reference is not a match node");
        check(!Group.isMatchNode(Group.read(Group.ptr(DOUBLE, 160))), "Nat.double x0");

        n = Group.read(Group.ptr(SHAPES, 12));
        check(Group.isMatchNode(n), "App of Lam on Var");
        (h, tag) = Group.head(Group.ptr(SHAPES, 27));
        eq(h, Group.ptr(SHAPES, 1), "head through two App nodes");
        eq(uint256(tag), uint256(Group.LAM), "head tag Lam");
        check(Group.isMatchNode(Group.read(Group.ptr(SHAPES, 27))), "App of App of Lam on Var");
        // A match node is an App node: a Lam whose body is a case tree is not one.
        check(!Group.isMatchNode(Group.read(Group.ptr(SHAPES, 1))), "a Lam node is not a match node");
        eq(uint256(Group.tagAt(Group.ptr(SHAPES, 0))), uint256(Group.EFQ), "tag at 0");
        (h, tag) = Group.head(Group.ptr(SHAPES, 7));
        eq(h, Group.ptr(SHAPES, 7), "a node that is not App is its own head");
        check(Group.isCaseTree(Group.EFQ) && Group.isCaseTree(Group.PRJ), "case tree tags");
        check(!Group.isCaseTree(Group.APP) && !Group.isCaseTree(Group.TUP), "other tags");
    }

    function test_find() public {
        FixedStore store = new FixedStore();
        store.set(Groups.NAT_KEY, NAT, 1);
        (address code, uint32 position) = Group.find(store, Groups.NAT_KEY);
        check(code == NAT && position == 1, "stored key");
        (code, position) = Group.find(store, Groups.NAT_DOUBLE_KEY);
        check(code == address(0) && position == 0, "key not stored");
    }
}

contract MachineTest is TestBase {
    uint256 internal constant PTR = (0x1000 << 32) | 7;

    function _machine(bool tr, uint256 runId) internal view returns (Machine memory) {
        return Runs.open(tr, Slots.runBase(address(this), runId));
    }

    function _labels() internal pure returns (IFormEvaluator.RunLabels memory l) {
        l.cell = keccak256("List.Cons");
        l.end = keccak256("List.Nil");
        l.record = keccak256("Record");
        l.zero = keccak256("Nat.Zero");
        l.succ = keccak256("Nat.Succ");
    }

    function test_push_pop_top() public {
        Machine memory m = _machine(false, 1);
        Frames.pushArg(m, 2, PTR, Env.EMPTY);
        Frames.pushGive(m, 1, Values.PROOF_REF);
        eq(m.depth, 2, "depth");
        (bytes32 w0, bytes32 w1) = Frames.top(m);
        eq(uint256(Frames.kindOf(w0)), uint256(Frames.GIVE), "Give");
        eq(uint256(Frames.qOf(w0)), 1, "Give quantity");
        eq(Frames.nodeOf(w0), 0, "Give has no node");
        eq(w1, Values.PROOF_REF, "Give slot");
        Frames.pop(m);
        (w0, w1) = Frames.top(m);
        eq(uint256(Frames.kindOf(w0)), uint256(Frames.ARG), "Arg");
        eq(uint256(Frames.qOf(w0)), 2, "Arg quantity");
        eq(Frames.nodeOf(w0), PTR, "Arg node");
        eq(w1, Env.EMPTY, "Arg environment");
        // A frame pushed where a popped frame was reads only its own words.
        Frames.pushRwtE(m, PTR, Env.EMPTY);
        (w0, w1) = Frames.top(m);
        eq(uint256(Frames.kindOf(w0)), uint256(Frames.RWTE), "RwtE");
        eq(w1, Env.EMPTY, "the old slot is overwritten with 0");
        eq(m.depth, 2, "depth after the push");
    }

    function test_spine_top() public {
        Machine memory m = _machine(true, 1);
        bytes32 l = Values.label(true, keccak256("A"));
        Frames.pushGive(m, 1, l);
        Frames.pushGive(m, 0, Values.PROOF_REF);
        m.j = 2;
        (uint8 q, bytes32 s) = Frames.spineTop(m);
        eq(uint256(q), 0, "quantity of the first pair");
        eq(s, Values.PROOF_REF, "slot of the first pair");
    }

    function test_save_and_open() public {
        Machine memory m = _machine(false, 2);
        Runs.toWalk(m, PTR, Values.PROOF_REF, 3);
        m.status = Runs.RUNNING;
        m.depth = 5;
        m.steps = 11;
        Runs.save(m);
        Machine memory n = _machine(false, 2);
        eq(uint256(n.status), uint256(Runs.RUNNING), "status");
        eq(uint256(n.mode), uint256(Runs.WALK), "mode");
        eq(n.t, PTR, "node");
        eq(n.r, Values.PROOF_REF, "reference");
        eq(n.j, 3, "spine");
        eq(n.depth, 5, "depth");
        eq(n.steps, 11, "steps");
        eq(n.frames, Slots.frameBase(Slots.runBase(address(this), 2)), "frames");
        eq(uint256(Runs.statusAt(false, n.base)), uint256(Runs.RUNNING), "status by one read");
    }

    function test_start_and_seal() public {
        Machine memory m = _machine(false, 3);
        Runs.start(m, PTR, bytes32(uint256(77)), 42, _labels());
        Machine memory n = _machine(false, 3);
        eq(uint256(n.status), uint256(Runs.BEGUN), "Begun");
        eq(uint256(n.mode), uint256(Runs.WALK), "Walk");
        eq(n.t, PTR, "the root of the entry");
        eq(n.r, Env.EMPTY, "empty environment");
        eq(n.j, 0, "empty spine");
        eq(n.depth, 2, "two frames");
        eq(n.steps, 0, "no step");
        (bytes32 w0, bytes32 w1) = Frames.top(n);
        eq(w0, Frames.head(Frames.GIVE, 1, 0), "top frame: Give at Q1");
        eq(w1, Values.make(Values.meta(Values.LAZY_NAT, 1, 0), bytes32(uint256(42)), 0, 0), "lazy number");
        eq(Values.lazyOf(false, w1), 42, "the argument");
        Frames.pop(n);
        (w0, w1) = Frames.top(n);
        eq(w0, Frames.head(Frames.GIVE, 1, 0), "second frame: Give at Q1");
        eq(w1, Values.make(Values.meta(Values.LAZY_LIST, 1, 0), 0, 0, 0), "lazy list from 0");

        IFormEvaluator.RunState memory st = Runs.state(false, m.base);
        eq(uint256(st.status), 1, "state Begun");
        eq(st.entryKey, bytes32(uint256(77)), "entry key");
        eq(st.argument, 42, "argument");
        eq(st.labels.record, keccak256("Record"), "labels");
        eq(st.count, 0, "no count");

        Runs.seal(false, m.base, 9);
        n = _machine(false, 3);
        eq(uint256(n.status), uint256(Runs.RUNNING), "Running");
        eq(uint256(n.mode), uint256(Runs.WALK), "mode kept");
        eq(n.t, PTR, "node kept");
        eq(Runs.count(n), 9, "count");
    }

    /// Two runs at one base in transient storage, in one transaction: the
    /// second reads none of the first's words.
    function test_start_writes_every_word() public {
        Machine memory m = _machine(true, 4);
        Runs.start(m, PTR, bytes32(uint256(1)), 5, _labels());
        Runs.seal(true, m.base, 3);
        Machine memory n = _machine(true, 4);
        IFormEvaluator.RunLabels memory none;
        Runs.start(n, PTR, bytes32(uint256(2)), 6, none);
        IFormEvaluator.RunState memory st = Runs.state(true, n.base);
        eq(uint256(st.status), 1, "Begun again");
        eq(st.count, 0, "count written");
        eq(st.labels.cell, 0, "labels written");
        eq(st.labels.succ, 0, "labels written");
        eq(st.argument, 6, "argument");
    }

    function test_modes() public pure {
        Machine memory m;
        Runs.toEval(m, PTR, Values.PROOF_REF);
        check(m.mode == Runs.EVAL && m.t == PTR && m.r == Values.PROOF_REF && m.j == 0, "Eval");
        Runs.toReturn(m, Values.PROOF_REF);
        check(m.mode == Runs.RETURN && m.t == 0 && m.r == Values.PROOF_REF, "Return");
        Runs.toValue(m, keccak256("Done"));
        check(m.mode == Runs.DONE && m.status == Runs.VALUE && m.r == keccak256("Done"), "Value");
        Runs.toStuck(m);
        check(m.mode == Runs.DONE && m.status == Runs.STUCK && m.r == 0, "Stuck");
    }

    function test_state_of_nothing() public view {
        IFormEvaluator.RunState memory st = Runs.state(false, Slots.runBase(address(this), 99));
        eq(uint256(st.status), 0, "None");
        eq(st.entryKey, 0, "entry key");
        eq(st.steps, 0, "steps");
        eq(st.result, 0, "result");
    }
}
