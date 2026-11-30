// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.38;

import {TestBase} from "../utils/TestBase.sol";
import {Group} from "../../src/eval/Group.sol";

/// The tag sets of `Group` (bit masks) give, for every byte, the answer of
/// the comparisons that they replace.
contract TagSetsTest is TestBase {
    function same(bool a, bool b, string memory what) internal pure {
        check(a == b, what);
    }

    function test_every_set_equals_its_comparisons() public pure {
        for (uint256 i = 0; i < 256; i++) {
            uint8 t = uint8(i);
            same(Group.inSet(t, Group.SET_INDEX), t == Group.VAR || t == Group.REF_POS || t == Group.ENU, "index");
            same(
                Group.inSet(t, Group.SET_Q_TWO),
                t == Group.LET || t == Group.ALL || t == Group.APP || t == Group.SIG || t == Group.TUP,
                "q two"
            );
            same(Group.inSet(t, Group.SET_ONE), t == Group.TYP || t == Group.PRJ, "one");
            same(Group.inSet(t, Group.SET_TWO), t == Group.ANN || t == Group.MIN, "two");
            same(Group.inSet(t, Group.SET_THREE), t == Group.EQL || t == Group.RWT, "three");
            same(Group.isCaseTree(t), t == Group.LAM || t == Group.PRJ || t == Group.MAT || t == Group.EFQ, "case tree");
            same(
                Group.inSet(t, Group.SET_CLOSURE),
                t == Group.LAM || t == Group.PRJ || t == Group.MAT || t == Group.EFQ || t == Group.TYP || t == Group.ALL
                    || t == Group.SIG || t == Group.ENU || t == Group.EQL,
                "closure"
            );
        }
    }
}
