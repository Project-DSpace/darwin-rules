// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.38;

import {TestBase} from "./TestBase.sol";
import {Build} from "./Build.sol";
import {Groups, FixedStore} from "./Groups.sol";
import {IFormEvaluator, IFormPartSource} from "../../src/IFormEvaluator.sol";
import {FormEvaluator} from "../../src/FormEvaluator.sol";

/// A base for tests that run the machine. The test contract is the owner of
/// its runs, so it is also their part source: part `i` has the label hashes
/// `keccak256(abi.encode(partSalt, i, k))` for `k` 0, 1 and 2, and a run is
/// sealed with `partCount` parts. `evaluate` gets the same parts inline.
abstract contract MachineBase is TestBase, IFormPartSource {
    using Build for Build.G;

    uint256 internal constant RUNNING = 2;
    uint256 internal constant VALUE = 3;
    uint256 internal constant STUCK = 4;

    /// How `partLabels` answers.
    uint8 internal constant ANSWER = 0;
    uint8 internal constant REVERT = 1;
    uint8 internal constant SHORT = 2;

    FixedStore internal store;
    FormEvaluator internal ev;

    uint256 internal partCount;
    bytes32 internal partSalt;
    uint8 internal partMode;

    uint256 private nextCode = 0x20000;
    uint256 private nextRun = 1;

    function setUp() public virtual {
        store = new FixedStore();
        ev = new FormEvaluator(store);
    }

    /// Puts the code of `group` at a new address, and makes the store give
    /// that address and position 0 for the returned key.
    function keep(bytes memory group) internal returns (bytes32 key) {
        address code = address(uint160(nextCode));
        nextCode += 1;
        vm.etch(code, Groups.code(group));
        key = keccak256(abi.encode("test group", code));
        store.set(key, code, 0);
    }

    /// A walk to the first label of part 0, which is the result:
    /// `λx0 => λ{(,): λ{.Con: λ{(,): λp => λ{(,): λrest => λ{(): fsel p; λ{}}}}; λ{}}}`,
    /// where `fsel = λ{(,): λ{.Rec: λ{(,): λk => λrest => k}; λ{}}}`.
    /// With one part or more it takes 21 steps: W5, R3, W1, W5, R3, W2, W3,
    /// W2, W1, W2, W1, W3, W6, W2, W3, W2, W1, W1, W7, E1, R0. With no part,
    /// `Mat Con` misses and `λ{}` with a spine is row W4, at step 8.
    function firstPartWalk() internal returns (bytes32) {
        return keep(firstPartWalkGroup());
    }

    /// The group of `firstPartWalk`.
    function firstPartWalkGroup() internal pure returns (bytes memory) {
        Build.G memory g = Build.start();
        uint256 unitArm = firstPartLeaf(g, firstPartSelector(g));
        uint256 lRest = g.lam(1, unitArm);
        uint256 pRest = g.prj(lRest);
        uint256 lP = g.lam(1, pRest);
        uint256 h = g.prj(lP);
        uint256 e5 = g.efq();
        uint256 conArm = g.mat("Con", h, e5);
        uint256 p0 = g.prj(conArm);
        return g.group(g.lam(1, p0));
    }

    /// `fsel = λ{(,): λ{.Rec: λ{(,): λk => λrest => k}; λ{}}}`, the first
    /// nodes of the walk.
    function firstPartSelector(Build.G memory g) private pure returns (uint256) {
        uint256 v1 = g.var_(1);
        uint256 l2 = g.lam(1, v1);
        uint256 l1 = g.lam(1, l2);
        uint256 p3 = g.prj(l1);
        uint256 e3 = g.efq();
        uint256 recArm = g.mat("Rec", p3, e3);
        return g.prj(recArm);
    }

    /// `λ{(): fsel p; λ{}}`, with the leaf `fsel p`: a match node on the
    /// record.
    function firstPartLeaf(Build.G memory g, uint256 fsel) private pure returns (uint256) {
        uint256 x = g.var_(1);
        uint256 leaf = g.app(1, fsel, x);
        uint256 e4 = g.efq();
        return g.mat("()", leaf, e4);
    }

    function runLabels() internal pure returns (IFormEvaluator.RunLabels memory l) {
        l.cell = keccak256("Con");
        l.end = keccak256("Nil");
        l.record = keccak256("Rec");
        l.zero = keccak256("Zero");
        l.succ = keccak256("Succ");
    }

    function part(uint256 i) internal view returns (bytes32[3] memory p) {
        p[0] = keccak256(abi.encode(partSalt, i, uint256(0)));
        p[1] = keccak256(abi.encode(partSalt, i, uint256(1)));
        p[2] = keccak256(abi.encode(partSalt, i, uint256(2)));
    }

    function parts() internal view returns (bytes32[3][] memory ps) {
        ps = new bytes32[3][](partCount);
        for (uint256 i = 0; i < partCount; i++) {
            ps[i] = part(i);
        }
    }

    /// The part source of this contract's runs.
    function partLabels(uint256 index) external view returns (bytes32, bytes32, bytes32) {
        if (partMode == REVERT) revert("no part");
        if (partMode == SHORT) {
            assembly ("memory-safe") {
                mstore(0, 1)
                mstore(0x20, 2)
                return(0, 0x40)
            }
        }
        bytes32[3] memory p = part(index);
        return (p[0], p[1], p[2]);
    }

    /// Begins and seals a run of `key` on `arg` with `partCount` parts.
    function newRun(bytes32 key, uint256 arg) internal returns (uint256 id) {
        id = nextRun;
        nextRun += 1;
        ev.begin(id, key, arg, runLabels());
        ev.seal(id, partCount);
    }

    /// The run of `key` on `arg` with `evaluate`.
    function preview(bytes32 key, uint256 arg) internal returns (uint256 status, bytes32 result, uint256 steps) {
        IFormEvaluator.RunStatus s;
        (s, result, steps) = ev.evaluate(key, arg, runLabels(), parts());
        status = uint256(s);
    }

    /// The run of `key` on `arg` with `begin`, `seal` and one `run` call for
    /// each step, to its end.
    function stepByStep(bytes32 key, uint256 arg) internal returns (uint256 status, bytes32 result, uint256 steps) {
        uint256 id = newRun(key, arg);
        IFormEvaluator.RunStatus s = IFormEvaluator.RunStatus.Running;
        while (s == IFormEvaluator.RunStatus.Running) {
            uint256 done;
            (s, result, done) = ev.run(id, 1);
            eq(done, 1, "one step in each call");
            steps += done;
        }
        status = uint256(s);
        IFormEvaluator.RunState memory st = ev.stateOf(address(this), id);
        eq(uint256(st.status), status, "the run's status");
        eq(st.steps, steps, "the run's step count");
        eq(st.result, result, "the run's result");
    }

    /// Both ways, which must agree on the status, the result and the steps.
    function both(bytes32 key, uint256 arg) internal returns (uint256 status, bytes32 result, uint256 steps) {
        (status, result, steps) = preview(key, arg);
        (uint256 s2, bytes32 r2, uint256 n2) = stepByStep(key, arg);
        eq(status, s2, "evaluate and run give one status");
        eq(result, r2, "evaluate and run give one result");
        eq(steps, n2, "evaluate and run give one step count");
    }

    /// Both ways, with the status, result and step count that `MACHINE.md`
    /// gives.
    function expect(bytes32 key, uint256 arg, uint256 status, bytes32 result, uint256 steps) internal {
        (uint256 s, bytes32 r, uint256 n) = both(key, arg);
        eq(s, status, "status");
        eq(r, result, "result");
        eq(n, steps, "steps");
    }
}
