// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.38;

import {TestBase} from "./utils/TestBase.sol";
import {IFormEvaluator, IFormPartSource} from "../src/IFormEvaluator.sol";
import {FormEvaluator} from "../src/FormEvaluator.sol";
import {FormStore} from "../src/FormStore.sol";

/// The cheat codes of forge that read files and the environment. forge
/// allows the reads under the paths that `fs_permissions` of `foundry.toml`
/// names.
interface VmFiles {
    function readFile(string calldata path) external view returns (string memory);
    function readFileBinary(string calldata path) external view returns (bytes memory);
    function envOr(string calldata name, string calldata defaultValue) external view returns (string memory);
    function envOr(string calldata name, uint256 defaultValue) external view returns (uint256);
    function parseUint(string calldata text) external pure returns (uint256);
}

/// A differential check of the evaluator against the reference machine of
/// `crates/eval`, on the cases that the program `crates/eval/examples/evaldiff.rs`
/// writes (see that file for the format of a case).
///
/// For each case, the test stores the case's groups through a `FormStore`,
/// in their order, and runs the entry on a `FormEvaluator` of that store in
/// three ways:
///
/// 1. `evaluate`, in one call;
/// 2. `begin`, `seal`, and one `run` call with no step limit;
/// 3. `begin`, `seal`, and `run` calls of a fixed size, from the sizes 1, 2,
///    3, 7 and one more than the case's steps, chosen by the case number.
///
/// Each way must give the status, the result and the step count that the
/// reference machine gave (`MACHINE.md`, sections 8 and 10). The test
/// contract owns the runs, so it is their part source.
///
/// The folder of the cases is the variable `EVALDIFF_DIR`, by default
/// `cache/evaldiff` under `contracts`. The test runs the cases from
/// `EVALDIFF_FROM` (default 0) to the one before `EVALDIFF_TO` (default:
/// the number of cases), so that a script can run a long list in parts:
/// the state of one test grows with every case it runs. The test prints
/// one line, `EVALDIFF <d> disagreements of <n> cases`, after the
/// first disagreements, and fails when `d` is not 0.
contract EvalDiffTest is TestBase, IFormPartSource {
    VmFiles internal constant files = VmFiles(address(uint160(uint256(keccak256("hevm cheat code")))));

    /// The address at which forge prints the calls it gets.
    address internal constant CONSOLE = 0x000000000000000000636F6e736F6c652e6c6f67;

    /// How many disagreements the test prints.
    uint256 internal constant SHOWN = 20;

    /// The gas that each way of a case gets: a base and an amount for each
    /// step of the reference. A way that needs more reverts, and the
    /// revert is a disagreement.
    uint256 internal constant GAS_BASE = 5_000_000;
    uint256 internal constant GAS_PER_STEP = 1_000_000;

    struct Case {
        bytes32[5] labels;
        bytes32 entry;
        uint256 argument;
        uint256 status;
        bytes32 result;
        uint256 steps;
        bytes32[3][] parts;
        bytes[] groups;
    }

    /// One answer of the evaluator.
    struct Answer {
        uint256 status;
        bytes32 result;
        uint256 steps;
    }

    FormStore internal fs;
    FormEvaluator internal ev;

    /// The parts of the case that runs now, for `partLabels`.
    bytes32[3][] internal current;
    uint256 internal nextRun = 1;

    function setUp() public {
        fs = new FormStore();
        ev = new FormEvaluator(fs);
    }

    /// The part source of this contract's runs: the parts of the current
    /// case.
    function partLabels(uint256 index) external view returns (bytes32, bytes32, bytes32) {
        bytes32[3] storage p = current[index];
        return (p[0], p[1], p[2]);
    }

    function test_evaldiff() public {
        string memory dir = files.envOr("EVALDIFF_DIR", "cache/evaldiff");
        uint256 count = files.parseUint(files.readFile(string.concat(dir, "/count")));
        uint256 from = files.envOr("EVALDIFF_FROM", uint256(0));
        uint256 to = files.envOr("EVALDIFF_TO", count);
        if (to > count) to = count;
        if (from > to) from = to;
        uint256 n = to - from;
        uint256 d = 0;
        for (uint256 i = from; i < to; ++i) {
            string memory why;
            try this.runCase(dir, i) returns (string memory w) {
                why = w;
            } catch (bytes memory err) {
                why = string.concat("case ", _dec(i), ": the test reverted, ", _bytesHex(err));
            }
            if (bytes(why).length != 0) {
                d += 1;
                if (d <= SHOWN) _log(why);
            }
        }
        _log(
            string.concat(
                "EVALDIFF ", _dec(d), " disagreements of ", _dec(n), " cases (cases ", _dec(from), " to ", _dec(to), ")"
            )
        );
        if (d != 0) revert(string.concat(_dec(d), " disagreements"));
    }

    /// Runs case `i` the three ways. Returns an empty text when every way
    /// agrees with the reference, and otherwise what differs.
    function runCase(string calldata dir, uint256 i) external returns (string memory why) {
        if (msg.sender != address(this)) revert("only the test");
        bytes memory data = files.readFileBinary(string.concat(dir, "/case-", _dec(i), ".bin"));
        Case memory c = abi.decode(data, (Case));
        string memory name = string.concat("case ", _dec(i));
        for (uint256 g = 0; g < c.groups.length; ++g) {
            try fs.store(c.groups[g]) {}
            catch (bytes memory err) {
                return string.concat(name, ": the store refused group ", _dec(g), ", ", _bytesHex(err));
            }
        }
        delete current;
        for (uint256 p = 0; p < c.parts.length; ++p) {
            current.push(c.parts[p]);
        }
        Answer memory expected = Answer(c.status, c.result, c.steps);
        uint256 gas = GAS_BASE + GAS_PER_STEP * c.steps;

        why = _compare(name, "evaluate", _evaluate(c, gas), expected);
        why = string.concat(why, _compare(name, "run in one call", _runWhole(c, gas), expected));
        uint256[5] memory sizes = [uint256(1), 2, 3, 7, c.steps + 1];
        uint256 size = sizes[i % 5];
        why = string.concat(
            why, _compare(name, string.concat("run in calls of ", _dec(size)), _runInCalls(c, size, gas), expected)
        );
    }

    function _labels(Case memory c) internal pure returns (IFormEvaluator.RunLabels memory l) {
        l.cell = c.labels[0];
        l.end = c.labels[1];
        l.record = c.labels[2];
        l.zero = c.labels[3];
        l.succ = c.labels[4];
    }

    /// Way 1. A revert gives the status 255.
    function _evaluate(Case memory c, uint256 gas) internal returns (Answer memory a) {
        try ev.evaluate{gas: gas}(c.entry, c.argument, _labels(c), c.parts) returns (
            IFormEvaluator.RunStatus s, bytes32 r, uint256 n
        ) {
            a = Answer(uint256(s), r, n);
        } catch {
            a.status = 255;
        }
    }

    function _begin(Case memory c) internal returns (uint256 id) {
        id = nextRun;
        nextRun += 1;
        ev.begin(id, c.entry, c.argument, _labels(c));
        ev.seal(id, c.parts.length);
    }

    /// Way 2. A revert gives the status 255.
    function _runWhole(Case memory c, uint256 gas) internal returns (Answer memory a) {
        uint256 id = _begin(c);
        try ev.run{gas: gas}(id, type(uint256).max) returns (IFormEvaluator.RunStatus s, bytes32 r, uint256 done) {
            a = Answer(uint256(s), r, done);
            IFormEvaluator.RunState memory st = ev.stateOf(address(this), id);
            if (st.steps != done || uint256(st.status) != a.status || st.result != r) a.status = 254;
        } catch {
            a.status = 255;
        }
    }

    /// Way 3: calls of `size` steps until the run ends. A call that does
    /// fewer steps than its size and does not end the run, or a run that
    /// goes past the reference's steps, gives the status 253; a revert
    /// gives 255.
    function _runInCalls(Case memory c, uint256 size, uint256 gas) internal returns (Answer memory a) {
        uint256 id = _begin(c);
        IFormEvaluator.RunStatus s = IFormEvaluator.RunStatus.Running;
        bytes32 r;
        uint256 total = 0;
        while (s == IFormEvaluator.RunStatus.Running) {
            uint256 done;
            try ev.run{gas: gas}(id, size) returns (IFormEvaluator.RunStatus s2, bytes32 r2, uint256 d2) {
                (s, r, done) = (s2, r2, d2);
            } catch {
                a.status = 255;
                a.steps = total;
                return a;
            }
            total += done;
            if (s == IFormEvaluator.RunStatus.Running && done != size) {
                a.status = 253;
                a.steps = total;
                return a;
            }
            if (s == IFormEvaluator.RunStatus.Running && total > c.steps) {
                a.status = 253;
                a.steps = total;
                return a;
            }
        }
        a = Answer(uint256(s), r, total);
        (,, uint256 none) = ev.run(id, size);
        if (none != 0) a.status = 252;
    }

    function _compare(string memory name, string memory way, Answer memory got, Answer memory want)
        internal
        pure
        returns (string memory)
    {
        if (got.status == want.status && got.result == want.result && got.steps == want.steps) return "";
        return string.concat(
            name,
            ", ",
            way,
            ": status ",
            _dec(got.status),
            " result ",
            _hex(got.result),
            " steps ",
            _dec(got.steps),
            "; reference: status ",
            _dec(want.status),
            " result ",
            _hex(want.result),
            " steps ",
            _dec(want.steps),
            ". "
        );
    }

    function _bytesHex(bytes memory b) internal pure returns (string memory) {
        bytes16 digits = "0123456789abcdef";
        uint256 n = b.length < 100 ? b.length : 100;
        bytes memory s = new bytes(2 + 2 * n);
        s[0] = "0";
        s[1] = "x";
        for (uint256 i = 0; i < n; ++i) {
            uint8 v = uint8(b[i]);
            s[2 + 2 * i] = digits[v >> 4];
            s[3 + 2 * i] = digits[v & 15];
        }
        return string(s);
    }

    function _log(string memory s) internal view {
        (bool sent,) = CONSOLE.staticcall(abi.encodeWithSignature("log(string)", s));
        if (!sent) return;
    }
}
