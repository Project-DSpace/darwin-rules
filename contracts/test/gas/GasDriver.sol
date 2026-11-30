// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.38;

import {IFormEvaluator, IFormPartSource} from "../../src/IFormEvaluator.sol";

/// The owner of runs for the gas and state checks of `test/gas-harness`: it
/// calls the evaluator as an owner of runs does (begin, seal, run), and it
/// is the part source of its runs. The parts are kept in storage, three
/// words each.
contract GasDriver is IFormPartSource {
    IFormEvaluator public immutable EV;
    bytes32[3][] internal _parts;

    constructor(IFormEvaluator ev) {
        EV = ev;
    }

    function addParts(bytes32[3][] calldata ps) external {
        for (uint256 i = 0; i < ps.length; ++i) {
            _parts.push(ps[i]);
        }
    }

    function partCount() external view returns (uint256) {
        return _parts.length;
    }

    function partLabels(uint256 index) external view returns (bytes32, bytes32, bytes32) {
        bytes32[3] storage p = _parts[index];
        return (p[0], p[1], p[2]);
    }

    function begin(uint256 runId, bytes32 entryKey, uint256 argument, IFormEvaluator.RunLabels calldata labels)
        external
    {
        EV.begin(runId, entryKey, argument, labels);
    }

    function seal(uint256 runId, uint256 count) external {
        EV.seal(runId, count);
    }

    function beginSeal(
        uint256 runId,
        bytes32 entryKey,
        uint256 argument,
        IFormEvaluator.RunLabels calldata labels,
        uint256 count
    ) external {
        EV.begin(runId, entryKey, argument, labels);
        EV.seal(runId, count);
    }

    function run(uint256 runId, uint256 maxSteps)
        external
        returns (IFormEvaluator.RunStatus status, bytes32 result, uint256 done)
    {
        return EV.run(runId, maxSteps);
    }

    /// The run of `evaluate`, in one call, on the parts kept here.
    function evaluate(bytes32 entryKey, uint256 argument, IFormEvaluator.RunLabels calldata labels)
        external
        returns (IFormEvaluator.RunStatus status, bytes32 result, uint256 steps)
    {
        return EV.evaluate(entryKey, argument, labels, _parts);
    }
}
