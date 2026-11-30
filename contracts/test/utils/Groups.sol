// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.38;

import {IFormStore} from "../../src/IFormStore.sol";

/// The groups of the worked examples of `FORMAT.md`, and their keys.
library Groups {
    /// `FORMAT.md` section 13: the group of `Nat.arms` (member 0) and `Nat`
    /// (member 1), 201 bytes.
    function nat() internal pure returns (bytes memory) {
        return hex"01000000020000000038000000790000000091000000bf0c00000002000000045a65726f00000004537563630d"
            hex"0000000251320400000007060100000021000000050c0000000100000002282913000000010c000000010000000228"
            hex"290901000000100000000b0f0e0000000b0000000100000004537563630e0000003700000011000000045a65726f0d"
            hex"00000002513204000000070c00000002000000045a65726f00000004537563631300000000000000000008010000000a"
            hex"000000050901000000290000000a";
    }

    bytes32 internal constant NAT_ARMS_KEY = 0x48a50f1e6a96e7806b3136b09211281548fad43806841f7def965d2d6e3e433f;
    bytes32 internal constant NAT_KEY = 0x84c09c0340b0fe6894646c56c13345024a439b66425bf891e4c486c8f20202e9;

    /// `FORMAT.md` section 14: the group of `Nat.double`, 291 bytes.
    function natDouble() internal pure returns (bytes memory) {
        return hex"010000000100000000500000011e0184c09c0340b0fe6894646c56c13345024a439b66425bf891e4c486c8f20202e9"
            hex"0184c09c0340b0fe6894646c56c13345024a439b66425bf891e4c486c8f20202e9060100000042000000210d00000004"
            hex"5a65726f0d0000000228290a0100000010000000070f0e0000000b000000010000000228290d00000004537563630d00"
            hex"000004537563631300000000000000000008010000000a000000050d0000000228290a0100000011000000070a010000"
            hex"002e0000000a0d0000000228290a0100000011000000070a01000000520000000a0f0e0000000b000000010000000228"
            hex"2907010000000f0b000000060f0e000000060000000100000004537563630e0000009800000011000000045a65726f0b"
            hex"00000011";
    }

    bytes32 internal constant NAT_DOUBLE_KEY = 0x3245451766c90667404561cb0678a6d31eff0923db45922a6c1e5b5e8c6f0a0f;

    /// The code that a store keeps for a group: the byte 0x00, then the group.
    function code(bytes memory group) internal pure returns (bytes memory) {
        return bytes.concat(hex"00", group);
    }
}

/// A store for tests of the evaluator alone: the test says where each key is
/// kept. It runs no check.
contract FixedStore is IFormStore {
    mapping(bytes32 => address) internal _code;
    mapping(bytes32 => uint32) internal _position;

    function set(bytes32 key, address code, uint32 position) external {
        _code[key] = code;
        _position[key] = position;
    }

    function store(bytes calldata) external pure returns (bytes32[] memory) {
        revert NotCreated();
    }

    function stored(bytes32 key) external view returns (bool) {
        return _code[key] != address(0);
    }

    function codeOf(bytes32 key) external view returns (address code, uint32 position) {
        return (_code[key], _position[key]);
    }
}
