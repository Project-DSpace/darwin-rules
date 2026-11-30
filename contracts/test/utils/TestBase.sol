// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.38;

/// The cheat codes of forge that these tests use. forge answers calls to
/// this address in tests.
interface Vm {
    struct Log {
        bytes32[] topics;
        bytes data;
        address emitter;
    }

    /// The answer of `lastCallGas`.
    struct Gas {
        uint64 gasLimit;
        uint64 gasTotalUsed;
        uint64 gasMemoryUsed;
        int64 gasRefunded;
        uint64 gasRemaining;
    }

    function etch(address target, bytes calldata code) external;
    function prank(address sender) external;
    function expectRevert(bytes calldata revertData) external;
    function load(address target, bytes32 slot) external view returns (bytes32);

    /// Marks the account and every storage slot of `target` cold, as at the
    /// start of a transaction.
    function cool(address target) external;

    /// The gas of the last call that the test made, counted in the frame of
    /// the called contract.
    function lastCallGas() external view returns (Gas memory);

    /// Starts to record the storage reads and writes that follow, and clears
    /// those recorded before.
    function record() external;

    /// The storage slots of `target` read and written since `record`.
    function accesses(address target) external returns (bytes32[] memory readSlots, bytes32[] memory writeSlots);

    /// Starts to record the logs of the calls that follow.
    function recordLogs() external;

    /// Returns the logs recorded since `recordLogs` or since the last call
    /// of this function, and clears them.
    function getRecordedLogs() external returns (Log[] memory logs);

    /// Writes `value` to the storage slot `slot` of `target`.
    function store(address target, bytes32 slot, bytes32 value) external;

    /// Saves the state of every account and returns its number.
    function snapshotState() external returns (uint256 snapshotId);

    /// Sets every account back to the state saved as `snapshotId`.
    function revertToState(uint256 snapshotId) external returns (bool success);

    /// The text of a file. The path is relative to the folder of
    /// `foundry.toml`, and `fs_permissions` must allow it.
    function readFile(string calldata path) external view returns (string memory data);

    /// Whether the JSON text `json` has a value at the path `key`.
    function keyExistsJson(string calldata json, string calldata key) external view returns (bool);

    function parseJsonString(string calldata json, string calldata key) external pure returns (string memory);
    function parseJsonBytes(string calldata json, string calldata key) external pure returns (bytes memory);
    function parseJsonUint(string calldata json, string calldata key) external pure returns (uint256);
    function parseJsonBytes32Array(string calldata json, string calldata key) external pure returns (bytes32[] memory);
}

/// A base for tests, with no library: forge runs each function whose name
/// starts with `test`, and a test fails when it reverts. The assertions
/// revert with a message.
abstract contract TestBase {
    bool public IS_TEST = true;

    Vm internal constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));

    function check(bool ok, string memory what) internal pure {
        if (!ok) revert(what);
    }

    function eq(bytes32 a, bytes32 b, string memory what) internal pure {
        if (a != b) revert(what);
    }

    function eq(uint256 a, uint256 b, string memory what) internal pure {
        if (a != b) revert(what);
    }

    function assertEq(uint256 a, uint256 b, string memory what) internal pure {
        if (a != b) revert(string.concat(what, ": got ", _dec(a), ", expected ", _dec(b)));
    }

    function assertEq(bytes32 a, bytes32 b, string memory what) internal pure {
        if (a != b) revert(string.concat(what, ": got ", _hex(a), ", expected ", _hex(b)));
    }

    function assertEq(address a, address b, string memory what) internal pure {
        if (a != b) {
            revert(string.concat(what, ": got ", _dec(uint160(a)), ", expected ", _dec(uint160(b))));
        }
    }

    function assertEq(bytes memory a, bytes memory b, string memory what) internal pure {
        if (keccak256(a) != keccak256(b)) {
            revert(string.concat(what, ": bytes differ, lengths ", _dec(a.length), " and ", _dec(b.length)));
        }
    }

    function assertTrue(bool c, string memory what) internal pure {
        if (!c) revert(what);
    }

    /// The path of the shared vectors of the checks, which the Rust tests
    /// also read.
    string internal constant CHECKS = "../vectors/checks.json";

    /// The JSON path of a field of vector `i` of `CHECKS`: `.vectors[i]`
    /// followed by `field`.
    function vectorAt(uint256 i, string memory field) internal pure returns (string memory) {
        return string.concat(".vectors[", _dec(i), "]", field);
    }

    function _dec(uint256 v) internal pure returns (string memory) {
        if (v == 0) return "0";
        uint256 n = 0;
        for (uint256 t = v; t != 0; t /= 10) {
            n += 1;
        }
        bytes memory s = new bytes(n);
        while (v != 0) {
            n -= 1;
            s[n] = bytes1(uint8(48 + (v % 10)));
            v /= 10;
        }
        return string(s);
    }

    function _hex(bytes32 v) internal pure returns (string memory) {
        bytes16 digits = "0123456789abcdef";
        bytes memory s = new bytes(66);
        s[0] = "0";
        s[1] = "x";
        for (uint256 i = 0; i < 32; ++i) {
            uint8 b = uint8(v[i]);
            s[2 + 2 * i] = digits[b >> 4];
            s[3 + 2 * i] = digits[b & 15];
        }
        return string(s);
    }
}
