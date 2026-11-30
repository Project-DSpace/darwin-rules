// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.38;

import {IFormStore} from "./IFormStore.sol";
import {FormCodec} from "./FormCodec.sol";
import {LiveCheck} from "./LiveCheck.sol";

/// @title The store of BendTT definitions
/// @notice `IFormStore` describes what this contract does. In short: `store`
/// decodes a group, runs the checks of `FORMAT.md` section 12.1 in their
/// order, keeps the group as the code of a contract made with CREATE2
/// (`FORMAT.md` section 12.4) and records the key of each member.
///
/// The contract has no owner, no setter, no pause and no upgrade. It holds
/// no tokens: no function is payable. Anyone may store a group, and the
/// record of a stored key is written once and never changed.
contract FormStore is IFormStore {
    /// Where a stored member is kept: the address of its group's code and
    /// its position in the group. `code` is never zero for a stored key.
    struct Entry {
        address code;
        uint32 position;
    }

    /// The bytes after the 5-byte `PUSH4 R` of the loader of `FORMAT.md`
    /// section 12.4: DUP1, PUSH1 14, PUSH1 0, CODECOPY, PUSH1 0, RETURN.
    bytes9 private constant LOADER_TAIL = 0x80600e6000396000f3;

    mapping(bytes32 key => Entry entry) private _entries;

    /// @inheritdoc IFormStore
    function store(bytes calldata group) external returns (bytes32[] memory keys) {
        bytes memory g = group;
        bytes32 hash = FormCodec.groupHash(g);
        // The same group was stored before: the same keys, and nothing
        // changes. A stored group has passed every check, and the keys it
        // names stay stored, so the checks would pass again.
        if (_entries[FormCodec.keyOf(hash, 0)].code != address(0)) {
            return FormCodec.keysOf(hash, FormCodec.u32At(g, 1));
        }
        uint256 k = _check(g);
        address code = _create(g, hash);
        keys = FormCodec.keysOf(hash, k);
        for (uint256 p = 0; p < k; ++p) {
            // p is less than k, which is a u32 of the group.
            uint32 position = uint32(p);
            _entries[keys[p]] = Entry(code, position);
            emit Stored(keys[p], code, position);
        }
    }

    /// @inheritdoc IFormStore
    function stored(bytes32 key) external view returns (bool) {
        return _entries[key].code != address(0);
    }

    /// @inheritdoc IFormStore
    function codeOf(bytes32 key) external view returns (address code, uint32 position) {
        Entry storage e = _entries[key];
        return (e.code, e.position);
    }

    /// Runs the checks of `FORMAT.md` section 12.1 in their order and
    /// reverts with `Refused` at the first that fails. Returns the number of
    /// members.
    function _check(bytes memory g) private view returns (uint256) {
        // Check 1: decode.
        (bool ok, uint256 at, FormCodec.Layout memory lay) = FormCodec.decode(g);
        if (!ok) revert Refused(FormCodec.DECODE, at);
        // Check 2: opaque.
        for (uint256 p = 0; p < lay.k; ++p) {
            if (lay.flags[p] != 0) revert Refused(FormCodec.OPAQUE, p);
        }
        // Check 3: unknown key.
        _checkKeys(g, lay.n0);
        // Check 4: not closed.
        bool found;
        (found, at) = FormCodec.firstOpenMember(g, lay);
        if (found) revert Refused(FormCodec.NOT_CLOSED, at);
        // Check 5: one component (code "not canonical").
        (found, at) = FormCodec.firstOutsideComponent(g, lay);
        if (found) revert Refused(FormCodec.NOT_CANONICAL, at);
        // Check 6: the canonical order ("not canonical" or "tied").
        uint8 code;
        (code, at) = FormCodec.checkOrder(g, lay);
        if (code != 0) revert Refused(code, at);
        // Check 7: not live.
        (found, at) = _firstNotLive(g, lay);
        if (found) revert Refused(FormCodec.NOT_LIVE, at);
        return lay.k;
    }

    /// Check 3: the first tag 0x01 node, in offset order, whose key is not
    /// stored.
    function _checkKeys(bytes memory g, uint256 n0) private view {
        uint256 len = g.length;
        for (uint256 o = n0; o < len; o += FormCodec.nodeSize(g, o)) {
            if (FormCodec.tagAt(g, o) != FormCodec.TAG_REF_KEY) continue;
            if (_entries[FormCodec.keyAt(g, o)].code == address(0)) revert Refused(FormCodec.UNKNOWN_KEY, o);
        }
    }

    /// Check 7 of `FORMAT.md` section 12.1: the first member, in position
    /// order, whose body fails the kernel's live check. Returns `found`
    /// false when every member passes.
    function _firstNotLive(bytes memory g, FormCodec.Layout memory lay) private pure returns (bool found, uint256 p) {
        return LiveCheck.firstNotLive(g, lay);
    }

    /// Makes the contract that keeps the group: CREATE2 with salt `hash` and
    /// the creation code of `FORMAT.md` section 12.4,
    /// `0x63 ‖ R:u32 ‖ 0x80 0x60 0x0e 0x60 0x00 0x39 0x60 0x00 0xf3 ‖ 0x00 ‖ group`,
    /// where `R` is the length of the group plus 1. Reverts `NotCreated`
    /// when the CREATE2 fails, or when `R` is not in the range of a `u32`
    /// (then the loader cannot hold it). When the creation code (the group
    /// plus 15 bytes) is above the chain's cap on creation code, the CREATE2
    /// instruction itself stops this call with no revert data (EIP-3860), so
    /// this function does not revert `NotCreated`: the call of `store` ends
    /// with no revert data and uses all the gas given to it.
    function _create(bytes memory g, bytes32 hash) private returns (address code) {
        uint256 r = g.length + 1;
        if (r > type(uint32).max) revert NotCreated();
        bytes memory creation = abi.encodePacked(bytes1(0x63), uint32(r), LOADER_TAIL, bytes1(0x00), g);
        assembly ("memory-safe") {
            code := create2(0, add(creation, 0x20), mload(creation), hash)
        }
        if (code == address(0)) revert NotCreated();
    }
}
