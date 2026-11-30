// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.38;

import {IFormStore} from "../src/IFormStore.sol";
import {FormStore} from "../src/FormStore.sol";
import {TestBase} from "./utils/TestBase.sol";

/// The gas of `store` on dense groups that pass every check, at growing
/// sizes. `FORMAT.md` section 12.3 lets a group that passes the checks run
/// out of gas. For each shape below, a test finds the largest size whose
/// `store` fits in the gas of one transaction, and prints that size, the
/// bytes of the group and the gas of the call.
///
/// The shapes:
///
/// - a Tup chain: `Tup Q1 (Tup Q1 (... Rfl ...) Rfl) Rfl`, nested in its
///   first field, so that the walk keeps one frame for each level;
/// - an App spine: `λ2 x => App(... App(λ{}, x) ..., x)`, the case of
///   `Term.tree` for an `App` on a variable at each level;
/// - many members: `k` members that name the next member in their type,
///   so that every member is ready at each step of the order check and the
///   check compares about `k * k / 2` pairs;
/// - a binder nest: `λ2 => λ2 => ... => Var 0`, one column for each binder.
///
/// A last test stores self-calls under binders at a grid of sizes and
/// prints the gas of each.
contract StoreGasTest is TestBase {
    /// The gas of one transaction on a chain whose cap on code
    /// `foundry.toml` sets.
    uint256 internal constant TX_GAS = 32_000_000;

    /// The largest group whose code is under the cap on code of
    /// `foundry.toml` (`FORMAT.md` section 12.3).
    uint256 internal constant MAX_GROUP = 98_303;

    /// The gas of a transaction before it runs, and of each zero byte and
    /// each other byte of its calldata (EIP-2028).
    uint256 internal constant TX_BASE = 21_000;
    uint256 internal constant ZERO_BYTE = 4;
    uint256 internal constant OTHER_BYTE = 16;

    /// The address at which forge prints the calls it gets.
    address internal constant CONSOLE = 0x000000000000000000636F6e736F6c652e6c6f67;

    uint256 internal constant TUP_CHAIN = 0;
    uint256 internal constant APP_SPINE = 1;
    uint256 internal constant MEMBERS = 2;
    uint256 internal constant BINDERS = 3;

    /// The offset of the first node of the body in a group of one member
    /// of type `*2` (`_oneMember`).
    uint256 internal constant BODY = 26;

    FormStore internal fs;

    function setUp() public {
        fs = new FormStore();
    }

    // ---------------------------------------------------------------------
    // The tests
    // ---------------------------------------------------------------------

    function test_gas_tup_chain() public {
        _largest(TUP_CHAIN, "Tup chain");
    }

    function test_gas_app_spine() public {
        _largest(APP_SPINE, "App spine");
    }

    function test_gas_many_members() public {
        _largest(MEMBERS, "many members");
    }

    function test_gas_binder_nest() public {
        _largest(BINDERS, "binder nest");
    }

    /// Self-calls under binders: `_selfCalls(b, c)` has `c` calls of the
    /// member on a field of its argument, under `b + 2` binders. Each call
    /// is a `Term.called` that compares its argument, so the live check
    /// reads the pattern of the guard once for each call. The test prints
    /// the gas of `store` for each pair of sizes, each in a new store. It
    /// requires that the gas of more binders does not grow with the number
    /// of calls: the work of one call does not read again the binders that
    /// are already in the guard.
    function test_gas_self_calls_under_binders() public {
        uint256[4] memory sizes = [uint256(32), 64, 128, 256];
        uint256[4] memory both;
        uint256[4] memory byCalls;
        uint256[4] memory byBinders;
        for (uint256 i = 0; i < 4; ++i) {
            uint256 s = sizes[i];
            both[i] = _selfCallGas(s, s);
            byCalls[i] = _selfCallGas(sizes[0], s);
            byBinders[i] = _selfCallGas(s, sizes[0]);
            _log("self-calls", string.concat("binders and calls ", _dec(s)), both[i]);
            _log("self-calls", string.concat("binders 32, calls ", _dec(s)), byCalls[i]);
            _log("self-calls", string.concat("calls 32, binders ", _dec(s)), byBinders[i]);
        }
        // The gas of 224 more binders, with 32 calls and with 256 calls.
        uint256 with32 = byBinders[3] - both[0];
        uint256 with256 = both[3] - byCalls[3];
        _log("self-calls", "gas of 224 more binders with 32 calls", with32);
        _log("self-calls", "gas of 224 more binders with 256 calls", with256);
        assertTrue(with256 < 2 * with32, "the gas of the binders grows with the number of calls");
    }

    /// Self-calls whose first argument is a label, under many matches:
    /// `_labelCalls(h, c)` has `c` calls `f .Lh p` under `h` matches on the
    /// same variable, each with its own label. Each call compares the label
    /// `.Lh` with the hits of the guard (`Guard.at`), and the hit of `.Lh` is
    /// the last one. The test prints the gas of `store` for each pair of
    /// sizes, each in a new store. It requires that the gas of more matches
    /// does not grow with the number of calls: a call does not read every
    /// hit of the guard again.
    function test_gas_label_calls_under_matches() public {
        uint256[4] memory sizes = [uint256(32), 64, 128, 256];
        uint256[4] memory both;
        uint256[4] memory byCalls;
        uint256[4] memory byMatches;
        for (uint256 i = 0; i < 4; ++i) {
            uint256 s = sizes[i];
            both[i] = _labelCallGas(s, s);
            byCalls[i] = _labelCallGas(sizes[0], s);
            byMatches[i] = _labelCallGas(s, sizes[0]);
            _log("label calls", string.concat("matches and calls ", _dec(s)), both[i]);
            _log("label calls", string.concat("matches 32, calls ", _dec(s)), byCalls[i]);
            _log("label calls", string.concat("calls 32, matches ", _dec(s)), byMatches[i]);
        }
        // The gas of 224 more matches, with 32 calls and with 256 calls.
        uint256 with32 = byMatches[3] - both[0];
        uint256 with256 = both[3] - byCalls[3];
        _log("label calls", "gas of 224 more matches with 32 calls", with32);
        _log("label calls", "gas of 224 more matches with 256 calls", with256);
        assertTrue(with256 < 2 * with32, "the gas of the matches grows with the number of calls");
    }

    // ---------------------------------------------------------------------
    // The search
    // ---------------------------------------------------------------------

    /// Finds the largest size of `shape` whose group is stored with the gas
    /// of one transaction and is under the cap on code, and prints it. The
    /// gas grows with the size, so a binary search finds it.
    function _largest(uint256 shape, string memory name) internal {
        (uint256 base, uint256 per) = _shape(shape);
        // The largest size under the cap on code.
        uint256 hi = (MAX_GROUP - base) / per;
        (bool ok, uint256 used) = _tryStore(_build(shape, 1));
        assertTrue(ok, string.concat(name, ": the group of size 1 is stored"));
        uint256 lo = 1;
        uint256 loGas = used;
        (ok, used) = _tryStore(_build(shape, hi));
        if (ok) {
            lo = hi;
            loGas = used;
        }
        // Size lo is stored. Size hi is not, unless lo is hi.
        while (hi - lo > 1) {
            uint256 mid = (lo + hi) / 2;
            (ok, used) = _tryStore(_build(shape, mid));
            if (ok) {
                lo = mid;
                loGas = used;
            } else {
                hi = mid;
            }
        }
        bytes memory data = abi.encodeCall(IFormStore.store, (_build(shape, lo)));
        _log(name, "largest size", lo);
        _log(name, "bytes of the group", base + per * lo);
        _log(name, "gas of the call", loGas);
        _log(name, "gas of the call and the calldata", loGas + _intrinsic(data));
    }

    /// Stores `g` with the gas that one transaction gives to the call after
    /// its calldata. Returns whether the group is stored, and the gas that
    /// the call used. A call that fails must run out of gas: a refusal fails
    /// the test, since every group of these shapes passes the checks.
    function _tryStore(bytes memory g) internal returns (bool ok, uint256 used) {
        bytes memory data = abi.encodeCall(IFormStore.store, (g));
        uint256 budget = TX_GAS - _intrinsic(data);
        address target = address(fs);
        bytes memory ret;
        uint256 before = gasleft();
        (ok, ret) = target.call{gas: budget}(data);
        used = before - gasleft();
        if (ok) return (ok, used);
        // Out of gas gives no revert data. When the gas runs out in the
        // CREATE2, the store keeps 1/64 of its gas and reverts NotCreated.
        bool outOfGas = ret.length == 0 || bytes4(ret) == IFormStore.NotCreated.selector;
        assertTrue(outOfGas, "the store refused a group that passes every check");
    }

    /// The gas of a transaction with calldata `data`, before it runs.
    function _intrinsic(bytes memory data) internal pure returns (uint256) {
        uint256 zeros = 0;
        assembly ("memory-safe") {
            let p := add(data, 0x20)
            let end := add(p, mload(data))
            for {} lt(p, end) { p := add(p, 1) } {
                if iszero(byte(0, mload(p))) { zeros := add(zeros, 1) }
            }
        }
        return TX_BASE + ZERO_BYTE * zeros + OTHER_BYTE * (data.length - zeros);
    }

    /// Prints `name: what` and `v`.
    function _log(string memory name, string memory what, uint256 v) internal view {
        (bool sent,) =
            CONSOLE.staticcall(abi.encodeWithSignature("log(string,uint256)", string.concat(name, ": ", what), v));
        if (!sent) return;
    }

    // ---------------------------------------------------------------------
    // The groups
    // ---------------------------------------------------------------------

    /// The bytes of a group of `shape` and size `n` are `base + per * n`.
    function _shape(uint256 shape) internal pure returns (uint256 base, uint256 per) {
        if (shape == TUP_CHAIN) return (BODY + 1, 11);
        if (shape == APP_SPINE) return (BODY + 1 + 6, 15);
        if (shape == MEMBERS) return (5, 23);
        return (BODY + 5, 6);
    }

    /// The group of `shape` and size `n` (1 or more).
    function _build(uint256 shape, uint256 n) internal pure returns (bytes memory) {
        if (shape == TUP_CHAIN) return _tupChain(n);
        if (shape == APP_SPINE) return _appSpine(n);
        if (shape == MEMBERS) return _members(n);
        return _binders(n);
    }

    /// Writes `v` as `n` bytes, big-endian, at offset `at` of `g`.
    function _put(bytes memory g, uint256 at, uint256 v, uint256 n) internal pure {
        for (uint256 i = 0; i < n; ++i) {
            g[at + i] = bytes1(uint8(v >> (8 * (n - 1 - i))));
        }
    }

    /// Writes the header and the type of a group of one member that is not
    /// opaque, of type `*2`, with its body root at `bodyRoot`. The type is
    /// the label `Q2` at 14 and its `Typ` at 21; the body starts at 26.
    function _oneMember(bytes memory g, uint256 bodyRoot) internal pure {
        _put(g, 0, 0x01, 1);
        _put(g, 1, 1, 4);
        _put(g, 5, 0, 1);
        _put(g, 6, 21, 4);
        _put(g, 10, bodyRoot, 4);
        _put(g, 14, 0x0d, 1);
        _put(g, 15, 2, 4);
        _put(g, 19, 0x5132, 2);
        _put(g, 21, 0x04, 1);
        _put(g, 22, 7, 4);
    }

    /// `Tup Q1 (Tup Q1 (... (Tup Q1 Rfl Rfl) ...) Rfl) Rfl`, with `n` Tup
    /// nodes. Each level is an `Rfl` (the second field) and the `Tup`, whose
    /// first field is the chain before that `Rfl`.
    function _tupChain(uint256 n) internal pure returns (bytes memory g) {
        g = new bytes(BODY + 1 + 11 * n);
        uint256 o = BODY;
        g[o] = 0x11;
        uint256 rootSize = 1;
        o += 1;
        for (uint256 i = 0; i < n; ++i) {
            g[o] = 0x11;
            o += 1;
            _put(g, o, 0x0a01, 2);
            _put(g, o + 2, 1 + rootSize, 4);
            _put(g, o + 6, 1, 4);
            rootSize = 10;
            o += 10;
        }
        _oneMember(g, o - rootSize);
    }

    /// `λ2 x => App Q1 (... (App Q1 λ{} x) ...) x`, with `n` App nodes. Each
    /// level is `Var 0` (5 zero bytes) and the `App`, whose f is the spine
    /// before that `Var`.
    function _appSpine(uint256 n) internal pure returns (bytes memory g) {
        g = new bytes(BODY + 1 + 15 * n + 6);
        uint256 o = BODY;
        g[o] = 0x0f;
        uint256 rootSize = 1;
        o += 1;
        for (uint256 i = 0; i < n; ++i) {
            o += 5;
            _put(g, o, 0x0801, 2);
            _put(g, o + 2, 5 + rootSize, 4);
            _put(g, o + 6, 5, 4);
            rootSize = 10;
            o += 10;
        }
        _put(g, o, 0x0702, 2);
        _put(g, o + 2, rootSize, 4);
        _oneMember(g, o);
    }

    /// `k` members. Member `p` has the type `Ref (p + 1) mod k` (tag 0x13)
    /// and the body `Lab` of the 4 bytes of `p`, big-endian. So the group is
    /// one component, no member has a callee, and the placeholder encodings
    /// grow with the position: the order is canonical, with no tie.
    function _members(uint256 k) internal pure returns (bytes memory g) {
        g = new bytes(5 + 23 * k);
        _put(g, 0, 0x01, 1);
        _put(g, 1, k, 4);
        uint256 n0 = 5 + 9 * k;
        for (uint256 p = 0; p < k; ++p) {
            uint256 at = n0 + 14 * p;
            uint256 entry = 5 + 9 * p;
            _put(g, entry + 1, at, 4);
            _put(g, entry + 5, at + 5, 4);
            _put(g, at, 0x13, 1);
            _put(g, at + 1, (p + 1) % k, 4);
            _put(g, at + 5, 0x0d, 1);
            _put(g, at + 6, 4, 4);
            _put(g, at + 10, p, 4);
        }
    }

    /// Stores `_selfCalls(b, c)`, which must pass every check, in a new
    /// store, and returns the gas of the call.
    function _selfCallGas(uint256 b, uint256 c) internal returns (uint256 used) {
        bytes memory g = _selfCalls(b, c);
        FormStore fresh = new FormStore();
        uint256 before = gasleft();
        fresh.store(g);
        used = before - gasleft();
    }

    /// `λ{(,): λ{.S: λ{(,): λ2 p λ2 u λ2 z1 ... λ2 zb => T}; λ{}}}`, where
    /// `T` is `((... (f p, f p) ...), f p)` with `c` calls `f p` of the
    /// member (`App Q1 (Ref 0) (Var b+1)`). p is the first field of the tag
    /// `S`, so each call descends. The type is `Rfl`.
    function _selfCalls(uint256 b, uint256 c) internal pure returns (bytes memory g) {
        g = new bytes(30 * c + 6 * b + 42);
        _put(g, 0, 0x01, 1);
        _put(g, 1, 1, 4);
        _put(g, 6, 14, 4);
        g[14] = 0x11;
        uint256 o = 15;
        uint256 root = _selfCall(g, o, b + 1);
        o += 20;
        for (uint256 i = 1; i < c; ++i) {
            uint256 a = _selfCall(g, o, b + 1);
            o += 20;
            _put(g, o, 0x0a01, 2);
            _put(g, o + 2, o - root, 4);
            _put(g, o + 6, o - a, 4);
            root = o;
            o += 10;
        }
        for (uint256 i = 0; i < b + 2; ++i) {
            _put(g, o, 0x0702, 2);
            _put(g, o + 2, o - root, 4);
            root = o;
            o += 6;
        }
        uint256 h = o;
        _put(g, o, 0x0b, 1);
        _put(g, o + 1, o - root, 4);
        o += 5;
        uint256 e = o;
        g[o] = 0x0f;
        o += 1;
        uint256 m = o;
        _put(g, o, 0x0e, 1);
        _put(g, o + 1, o - h, 4);
        _put(g, o + 5, o - e, 4);
        _put(g, o + 9, 1, 4);
        g[o + 13] = "S";
        o += 14;
        _put(g, o, 0x0b, 1);
        _put(g, o + 1, o - m, 4);
        _put(g, 10, o, 4);
    }

    /// Writes `App Q1 (Ref 0) (Var v)` at `o`, 20 bytes, and returns the
    /// offset of the `App`.
    function _selfCall(bytes memory g, uint256 o, uint256 v) internal pure returns (uint256) {
        g[o] = 0x13;
        _put(g, o + 6, v, 4);
        _put(g, o + 10, 0x0801, 2);
        _put(g, o + 12, 10, 4);
        _put(g, o + 16, 5, 4);
        return o + 10;
    }

    /// Stores `_labelCalls(h, c)`, which must pass every check, in a new
    /// store, and returns the gas of the call.
    function _labelCallGas(uint256 h, uint256 c) internal returns (uint256 used) {
        bytes memory g = _labelCalls(h, c);
        FormStore fresh = new FormStore();
        uint256 before = gasleft();
        fresh.store(g);
        used = before - gasleft();
    }

    /// `λ2 x => λ{(,): λ{.S: λ{(,): λ2 p λ2 u => M1}; λ{}}}`, where `Mi` is
    /// `(λ{.Li: Mi+1; λ{}} x)` for `i` from 1 to `h`, `Mh+1` is `T`, and `T`
    /// is `((... (f .Lh p, f .Lh p) ...), f .Lh p)` with `c` calls of the
    /// member (`App Q1 (App Q1 (Ref 0) .Lh) (Var 1)`). The label `Li` is the
    /// 2 bytes of `i`, big-endian. Each match on x adds the hit of `Li` at
    /// the root of the column of x. In each call, `.Lh` is equal to the last
    /// hit, and p descends, as in `_selfCalls`. The type is `Rfl`.
    function _labelCalls(uint256 h, uint256 c) internal pure returns (bytes memory g) {
        g = new bytes(47 * c + 31 * h + 48);
        _put(g, 0, 0x01, 1);
        _put(g, 1, 1, 4);
        _put(g, 6, 14, 4);
        g[14] = 0x11;
        uint256 o = 15;
        uint256 root = _labelCall(g, o, h);
        o += 37;
        for (uint256 i = 1; i < c; ++i) {
            uint256 a = _labelCall(g, o, h);
            o += 37;
            _put(g, o, 0x0a01, 2);
            _put(g, o + 2, o - root, 4);
            _put(g, o + 6, o - a, 4);
            root = o;
            o += 10;
        }
        // The matches, from the innermost: `Efq`, `Mat`, `Var 2`, `App`.
        for (uint256 i = h; i > 0; --i) {
            g[o] = 0x0f;
            _put(g, o + 1, 0x0e, 1);
            _put(g, o + 2, o + 1 - root, 4);
            _put(g, o + 6, 1, 4);
            _put(g, o + 10, 2, 4);
            _put(g, o + 14, i, 2);
            _put(g, o + 16, 0, 1);
            _put(g, o + 17, 2, 4);
            _put(g, o + 21, 0x0801, 2);
            _put(g, o + 23, 20, 4);
            _put(g, o + 27, 5, 4);
            root = o + 21;
            o += 31;
        }
        for (uint256 i = 0; i < 2; ++i) {
            _put(g, o, 0x0702, 2);
            _put(g, o + 2, o - root, 4);
            root = o;
            o += 6;
        }
        uint256 inner = o;
        _put(g, o, 0x0b, 1);
        _put(g, o + 1, o - root, 4);
        o += 5;
        uint256 e = o;
        g[o] = 0x0f;
        o += 1;
        uint256 m = o;
        _put(g, o, 0x0e, 1);
        _put(g, o + 1, o - inner, 4);
        _put(g, o + 5, o - e, 4);
        _put(g, o + 9, 1, 4);
        g[o + 13] = "S";
        o += 14;
        _put(g, o, 0x0b, 1);
        _put(g, o + 1, o - m, 4);
        root = o;
        o += 5;
        _put(g, o, 0x0702, 2);
        _put(g, o + 2, o - root, 4);
        _put(g, 10, o, 4);
    }

    /// Writes `App Q1 (App Q1 (Ref 0) .Lh) (Var 1)` at `o`, 37 bytes, where
    /// the label is the 2 bytes of `h`, and returns the offset of the outer
    /// `App`.
    function _labelCall(bytes memory g, uint256 o, uint256 h) internal pure returns (uint256) {
        g[o] = 0x13;
        _put(g, o + 5, 0x0d, 1);
        _put(g, o + 6, 2, 4);
        _put(g, o + 10, h, 2);
        _put(g, o + 12, 0x0801, 2);
        _put(g, o + 14, 12, 4);
        _put(g, o + 18, 7, 4);
        _put(g, o + 22, 0, 1);
        _put(g, o + 23, 1, 4);
        _put(g, o + 27, 0x0801, 2);
        _put(g, o + 29, 15, 4);
        _put(g, o + 33, 5, 4);
        return o + 27;
    }

    /// `λ2 => λ2 => ... => Var 0`, with `n` Lam nodes.
    function _binders(uint256 n) internal pure returns (bytes memory g) {
        g = new bytes(BODY + 5 + 6 * n);
        uint256 o = BODY + 5;
        uint256 rootSize = 5;
        for (uint256 i = 0; i < n; ++i) {
            _put(g, o, 0x0702, 2);
            _put(g, o + 2, rootSize, 4);
            rootSize = 6;
            o += 6;
        }
        _oneMember(g, o - rootSize);
    }
}
