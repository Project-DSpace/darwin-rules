// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.38;

/// One word of transient storage, to tell whether two calls of a test run
/// in one transaction (the word is still set) or in two (`forge test
/// --isolate`, the word is cleared).
contract TransientFlag {
    function set() external {
        assembly {
            tstore(0, 1)
        }
    }

    function get() external view returns (uint256 v) {
        assembly {
            v := tload(0)
        }
    }
}

/// Whether two top-level calls of the running test share one transaction.
/// forge runs each top-level call of a test in a transaction of its own
/// when its setting `isolate` is on; a test that requires one transaction
/// sets `isolate = false` in its inline configuration and checks this.
function callsShareATransaction() returns (bool) {
    TransientFlag f = new TransientFlag();
    f.set();
    return f.get() == 1;
}
