// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.38;

import {IFormStore} from "../src/IFormStore.sol";
import {FormStore} from "../src/FormStore.sol";
import {TestBase} from "./utils/TestBase.sol";

/// The cheat codes of forge that read the case files, set storage and copy
/// code. forge answers calls to the cheat code address in tests.
interface VmFiles {
    function readFile(string calldata path) external view returns (string memory);
    function parseJsonUint(string calldata json, string calldata key) external pure returns (uint256);
    function parseJsonUintArray(string calldata json, string calldata key) external pure returns (uint256[] memory);
    function parseJsonBytesArray(string calldata json, string calldata key) external pure returns (bytes[] memory);
    function parseJsonBytes32Array(string calldata json, string calldata key) external pure returns (bytes32[] memory);
    function envOr(string calldata name, uint256 defaultValue) external view returns (uint256);
    function store(address target, bytes32 slot, bytes32 value) external;
    function etch(address target, bytes calldata code) external;
}

/// The differential check of the store: the cases that
/// `crates/form/examples/storediff.rs` writes to `contracts/storediff/`
/// hold the bytes of a group, the keys taken as stored, and the answer of
/// the Rust checks of `crates/form` (FORMAT.md section 12.1): code 0 and
/// keccak256 of the keys of the members when the group is accepted, or the
/// refusal code and position. Each case is sent to a fresh `FormStore`, and
/// the answers are compared. `scripts/storediff.sh` writes the cases and
/// runs this test.
///
/// The test prints `STOREDIFF <d> disagreements of <n> cases`, the first
/// disagreements with their case numbers, and the number of cases of each
/// answer of the store. It passes when the files are read; the
/// disagreements are its result.
contract StoreDiffTest is TestBase {
    VmFiles internal constant files = VmFiles(address(uint160(uint256(keccak256("hevm cheat code")))));
    address internal constant CONSOLE = 0x000000000000000000636F6e736F6c652e6c6f67;

    /// The store whose code each case copies to a new address.
    FormStore internal template;

    /// The code that marks an answer other than an accepted group or a
    /// `Refused` revert: another revert, or a call that ran out of gas.
    uint256 internal constant OTHER = 8;

    /// The most disagreements printed, by default.
    uint256 internal constant SHOWN = 40;

    function setUp() public {
        template = new FormStore();
    }

    function _log(string memory s) internal view {
        (bool ok,) = CONSOLE.staticcall(abi.encodeWithSignature("log(string)", s));
        ok;
    }

    /// The bytes of a value written with one leading byte 0x00.
    function _unpad(bytes memory b) internal pure returns (bytes memory out) {
        require(b.length >= 1, "a value without its leading byte");
        out = new bytes(b.length - 1);
        for (uint256 i = 1; i < b.length; ++i) {
            out[i - 1] = b[i];
        }
    }

    /// A fresh store for case `id`: the template's code at a new address,
    /// with no storage.
    function _fresh(uint256 id) internal returns (FormStore fs) {
        fs = FormStore(address(uint160(uint256(keccak256(abi.encode("store diff", id))))));
        files.etch(address(fs), address(template).code);
    }

    /// Marks each 32-byte key of `keys` as stored in `fs`: the entry of the
    /// key in the mapping at slot 0 gets a code address that is not zero.
    function _mark(FormStore fs, bytes memory keys) internal {
        require(keys.length % 32 == 0, "stored keys are 32 bytes each");
        for (uint256 i = 0; i < keys.length; i += 32) {
            bytes32 key;
            assembly ("memory-safe") {
                key := mload(add(add(keys, 0x20), i))
            }
            files.store(address(fs), keccak256(abi.encode(key, uint256(0))), bytes32(uint256(0xd1ff)));
            require(fs.stored(key), "a marked key is not stored: the slot of the mapping moved");
        }
    }

    /// The answer of the store: code 0 and keccak256 of the keys, a refusal
    /// code and position, or `OTHER` with the first four bytes of the revert
    /// data as `at`.
    function _ask(FormStore fs, bytes memory g, uint256 gas) internal returns (uint256 code, uint256 at, bytes32 keys) {
        try fs.store{gas: gas}(g) returns (bytes32[] memory ks) {
            return (0, 0, keccak256(abi.encodePacked(ks)));
        } catch (bytes memory err) {
            if (err.length == 68 && bytes4(err) == IFormStore.Refused.selector) {
                assembly ("memory-safe") {
                    code := mload(add(err, 0x24))
                    at := mload(add(err, 0x44))
                }
                return (code, at, bytes32(0));
            }
            return (OTHER, err.length >= 4 ? uint256(uint32(bytes4(err))) : err.length, bytes32(0));
        }
    }

    /// The result of one file.
    struct FileResult {
        uint256 cases;
        uint256 disagreements;
        uint256[9] codes;
        string lines;
        uint256 shown;
    }

    /// The cases of one file, as the generator wrote them.
    struct Cases {
        uint256 first;
        bytes[] groups;
        bytes[] stored;
        uint256[] codes;
        uint256[] ats;
        bytes32[] keys;
    }

    /// Runs the cases of file `i`. An external call, so that the memory of
    /// each file is released when it returns.
    function runFile(uint256 i, uint256 gas, uint256 room) external returns (FileResult memory r) {
        string memory json = files.readFile(string.concat("storediff/cases-", _dec(i), ".json"));
        Cases memory cs;
        cs.first = files.parseJsonUint(json, ".first");
        cs.groups = files.parseJsonBytesArray(json, ".group");
        cs.stored = files.parseJsonBytesArray(json, ".stored");
        cs.codes = files.parseJsonUintArray(json, ".code");
        cs.ats = files.parseJsonUintArray(json, ".at");
        cs.keys = files.parseJsonBytes32Array(json, ".keys");
        uint256 n = cs.groups.length;
        require(
            cs.stored.length == n && cs.codes.length == n && cs.ats.length == n && cs.keys.length == n,
            "arrays of one length"
        );
        r.cases = n;
        for (uint256 c = 0; c < n; ++c) {
            _one(cs, c, gas, room, r);
        }
    }

    /// Runs case `c` of a file and adds its result to `r`.
    function _one(Cases memory cs, uint256 c, uint256 gas, uint256 room, FileResult memory r) internal {
        uint256 id = cs.first + c;
        FormStore fs = _fresh(id);
        _mark(fs, _unpad(cs.stored[c]));
        (uint256 code, uint256 at, bytes32 ks) = _ask(fs, _unpad(cs.groups[c]), gas);
        r.codes[code > OTHER ? OTHER : code] += 1;
        if (code == cs.codes[c] && at == cs.ats[c] && ks == cs.keys[c]) return;
        r.disagreements += 1;
        if (r.shown >= room) return;
        r.shown += 1;
        r.lines = string.concat(
            r.lines,
            "STOREDIFF case ",
            _dec(id),
            ": rust ",
            _answer(cs.codes[c], cs.ats[c]),
            ", store ",
            _answer(code, at),
            code == 0 && cs.codes[c] == 0 ? ", keys differ" : "",
            "\n"
        );
    }

    function _answer(uint256 code, uint256 at) internal pure returns (string memory) {
        if (code == 0) return "accepted";
        if (code == OTHER) return string.concat("other revert ", _dec(at));
        return string.concat("code ", _dec(code), " at ", _dec(at));
    }

    function test_storeDiff() public {
        string memory index = files.readFile("storediff/index.json");
        uint256 count = files.parseJsonUint(index, ".files");
        uint256 gas = files.envOr("STOREDIFF_GAS", gasleft());
        uint256 shown = files.envOr("STOREDIFF_SHOWN", SHOWN);
        uint256 n;
        uint256 d;
        uint256[9] memory codes;
        string memory lines;
        uint256 room = shown;
        for (uint256 i = 0; i < count; ++i) {
            FileResult memory r = this.runFile(i, gas, room);
            n += r.cases;
            d += r.disagreements;
            room -= r.shown;
            lines = string.concat(lines, r.lines);
            for (uint256 c = 0; c <= OTHER; ++c) {
                codes[c] += r.codes[c];
            }
        }
        _log(string.concat("STOREDIFF ", _dec(d), " disagreements of ", _dec(n), " cases"));
        if (bytes(lines).length != 0) _log(lines);
        _log(
            string.concat(
                "STOREDIFF store answers: accepted=",
                _dec(codes[0]),
                " decode=",
                _dec(codes[1]),
                " unknown key=",
                _dec(codes[2]),
                " not closed=",
                _dec(codes[3]),
                " not live=",
                _dec(codes[4]),
                string.concat(" opaque=", _dec(codes[5]), " not canonical=", _dec(codes[6]), " tied=", _dec(codes[7])),
                " other=",
                _dec(codes[8])
            )
        );
    }
}
