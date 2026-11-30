// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.38;

import {Values} from "./Values.sol";

/// @title Environments: chains of cells with a skip pointer in each cell
/// @notice `MACHINE.md` section 4.4 defines an environment, the cells, `len`,
/// `next` and `jump`, how a slot is added at the front and how the slot at
/// an index is found. This library follows it.
///
/// The layout:
///
/// - An environment is a 32-byte word: 0 (`EMPTY`) for the empty
///   environment, or the reference of its first cell, a node of kind
///   `Values.CELL`.
/// - `len(e)` is bits 208 to 239 of the reference (0 for `EMPTY`), so it is
///   read with no storage read. A slot is added only at a binder of a stored
///   body, so `len` is at most the number of binders above a node of one
///   member, which is less than the length of a group, a `u32`
///   (`FORMAT.md` section 2).
/// - Word 0 of a cell is its slot (a reference of a value or a dead term,
///   never 0).
/// - Word 1 is `next`: the environment after this slot (0 when it is the
///   empty environment).
/// - Word 2 codes `jump`: 0 when `jump` is `next`; `JUMP_EMPTY` when `jump`
///   is the empty environment and `next` is not; otherwise the reference of
///   the cell `jump`. In about half of the cells `jump` is `next`, and then
///   word 2 is not written.
///
/// Each function comes in two forms, as in `Values`: with `bool tr` (storage
/// or transient storage) and with a space `uint256 sp` (storage, transient
/// storage or the arena of a `run` call). The `bool tr` forms call the
/// `uint256 sp` forms, so there is one algorithm. A cell in the arena has a
/// memory reference, which keeps `len` in bits 208 to 239.
library Env {
    bytes32 internal constant EMPTY = bytes32(0);
    /// The code of word 2 for a `jump` to the empty environment when `next`
    /// is a cell. No reference is 1, since the kind byte of a reference is
    /// not 0.
    bytes32 internal constant JUMP_EMPTY = bytes32(uint256(1));

    /// `len(e)`, the number of slots of `e`.
    function len(bytes32 e) internal pure returns (uint256) {
        return (uint256(e) >> 208) & 0xffffffff;
    }

    // ---- in storage (`tr` false) or transient storage (`tr` true) ----

    function _sp(bool tr) private pure returns (uint256) {
        return tr ? Values.TRANSIENT : Values.STORAGE;
    }

    /// The slot of the cell `c` (the slot at index 0 of `c`).
    function slotOf(bool tr, bytes32 c) internal view returns (bytes32) {
        return slotOf(_sp(tr), c);
    }

    /// `next(c)` of the cell `c`.
    function nextOf(bool tr, bytes32 c) internal view returns (bytes32) {
        return nextOf(_sp(tr), c);
    }

    /// `jump(c)` of the cell `c`.
    function jumpOf(bool tr, bytes32 c) internal view returns (bytes32) {
        return jumpOf(_sp(tr), c);
    }

    /// The environment `e` with the slot `s` added at the front.
    function push(bool tr, bytes32 e, bytes32 s) internal returns (bytes32) {
        return push(_sp(tr), e, s);
    }

    /// The slot at index `i` of `e`.
    function at(bool tr, bytes32 e, uint256 i) internal view returns (bytes32 s, bool ok) {
        return at(_sp(tr), e, i);
    }

    // ---- in a space `sp` (`Values`): storage, transient storage or an arena ----

    /// The slot of the cell `c` (the slot at index 0 of `c`).
    function slotOf(uint256 sp, bytes32 c) internal view returns (bytes32) {
        return Values.word(sp, c, 0);
    }

    /// `next(c)` of the cell `c`.
    function nextOf(uint256 sp, bytes32 c) internal view returns (bytes32) {
        return Values.word(sp, c, 1);
    }

    /// `jump(c)` of the cell `c`.
    function jumpOf(uint256 sp, bytes32 c) internal view returns (bytes32) {
        bytes32 w2 = Values.word(sp, c, 2);
        if (w2 == 0) return Values.word(sp, c, 1);
        if (w2 == JUMP_EMPTY) return EMPTY;
        return w2;
    }

    /// The environment `e` with the slot `s` added at the front: one new
    /// cell `c` with `next(c) = e` and `len(c) = len(e) + 1`. Let
    /// `j = jump(e)`. If `e` is a cell, `j` is a cell, and
    /// `len(e) - len(j) == len(j) - len(jump(j))`, then `jump(c) = jump(j)`;
    /// otherwise `jump(c) = e`.
    ///
    /// `jump != e` below is the one place where the evaluator compares two
    /// references, and it does not depend on whether either is a memory
    /// reference or a stored one: `jump` is either `e` itself or `jump(j)`,
    /// and `len(jump(j)) < len(j) < len(e)`, with `len` kept in both forms of
    /// a reference. So the comparison is true exactly when `jump` was set to
    /// `jump(j)`. The other comparisons here are with the constants `EMPTY`
    /// (0) and `JUMP_EMPTY` (1), which no reference equals.
    function push(uint256 sp, bytes32 e, bytes32 s) internal returns (bytes32) {
        uint256 n = len(e);
        bytes32 jump = e;
        if (e != EMPTY) {
            bytes32 j = jumpOf(sp, e);
            if (j != EMPTY) {
                bytes32 jj = jumpOf(sp, j);
                // Unchecked: `len(jump(c)) < len(c)` for every cell `c`
                // (`MACHINE.md` section 4.4). Every cell is made here, from
                // the empty environment (length 0) up: the new cell has
                // `len(e) + 1` and its `jump` is `e` or `jump(j)`, and
                // `len(jump(j)) < len(j) < len(e)` by the same property of
                // the older cells `e` and `j`. No other code makes a node of
                // kind `Values.CELL`, and a reference names its node's
                // content (`Values`). Here `e` and `j` are cells, so
                // `len(j) < n` and `len(jj) < len(j)`: neither difference is
                // below zero.
                bool same;
                unchecked {
                    same = n - len(j) == len(j) - len(jj);
                }
                if (same) jump = jj;
            }
        }
        bytes32 w2;
        if (jump != e) w2 = jump == EMPTY ? JUMP_EMPTY : jump;
        // Checked: a length above the range of a u32 reverts and is never
        // written into the reference's other bits.
        uint32 n1 = uint32(n) + 1;
        return Values.put(sp, Values.meta(Values.CELL, 0, n1), s, e, w2);
    }

    /// The slot at index `i` of `e`. `ok` is false, and `s` is 0, when `e`
    /// has `i` or fewer slots. The lookup visits a number of cells that grows
    /// as the logarithm of `len(e)`.
    function at(uint256 sp, bytes32 e, uint256 i) internal view returns (bytes32 s, bool ok) {
        uint256 n = len(e);
        if (i >= n) return (0, false);
        uint256 t;
        unchecked {
            t = n - i; // `i < n`: the line above returns otherwise
        }
        bytes32 x = e;
        while (len(x) > t) {
            bytes32 jx = jumpOf(sp, x);
            if (len(jx) >= t) x = jx;
            else x = nextOf(sp, x);
        }
        return (slotOf(sp, x), true);
    }
}
