// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.38;

/// @title Where the form evaluator keeps its state
/// @notice The evaluator keeps all of a run's state at slots that this
/// library computes. A run of `run` uses the contract's storage. A run of
/// `evaluate` uses the same slots in transient storage (EIP-1153), so that
/// nothing outlives the call. Every read and write takes a flag `tr`: false
/// for storage, true for transient storage.
///
/// Inside a call of `run`, the nodes and frames that the steps make are
/// first kept in the call's memory (`Arena`), and storage receives them only
/// through the flush, at the end of the call or in its middle, which writes
/// those that the saved state reaches at exactly the slots below, with the
/// references that `Values.make` gives them. A node made in a call and not
/// reached by the state when the flush runs is never written. So after each
/// `run` call the layout below holds for every word that the saved run
/// reaches, and the next call, in any transaction, starts from it alone.
///
/// The layout. All slot numbers are 256-bit words; `+ i` is integer addition.
///
/// 1. A run. Its base slot is
///    `B = keccak256(abi.encode(owner, runId, RUNS))`, where `owner` is the
///    address that called `begin` and `RUNS = keccak256("FormEvaluator.runs")`.
///    The words of a run are at `B + 0` to `B + 12` (the field offsets are
///    the constants `HEAD` to `LABELS` of the library `Runs`):
///
///    | Slot     | Content                                                   |
///    | -------- | --------------------------------------------------------- |
///    | `B + 0`  | the head: bits 0 to 7 the status (the codes of             |
///    |          | `IFormEvaluator.RunStatus`), bits 8 to 15 the mode         |
///    |          | (`Runs.EVAL`, `RETURN`, `WALK` or `DONE`), bits 16 to 207   |
///    |          | the stored node of the mode `Eval(t, e)` or `Walk(t, e, j)` |
///    |          | (a node pointer of the library `Group`), 0 for the others  |
///    | `B + 1`  | the reference of the mode: the environment `e` of `Eval`   |
///    |          | and `Walk`, the value `v` of `Return(v)`, the result of    |
///    |          | `Done(status, result)`                                     |
///    | `B + 2`  | `j`, the length of the spine in the mode `Walk`            |
///    | `B + 3`  | the depth of the stack: the number of frames on it         |
///    | `B + 4`  | the steps done so far                                      |
///    | `B + 5`  | the number of parts, as given to `seal`                    |
///    | `B + 6`  | the entry key, as given to `begin`                         |
///    | `B + 7`  | the argument, as given to `begin`                          |
///    | `B + 8`  | to `B + 12`: the run labels `cell`, `end`, `record`,       |
///    |          | `zero` and `succ`, as given to `begin`                     |
///
///    The run of `evaluate` is kept in transient storage at the base slot
///    `B = uint256(EVALUATE)`, with `EVALUATE = keccak256("FormEvaluator.evaluate")`,
///    in the same layout. `Runs.start` writes every one of its words at the
///    start of each call, so a second call in the same transaction never
///    reads a word of the run that the first call left.
///
/// 2. The stack of a run. Frame `i` (0 is the bottom frame) is the two words
///    at `F + 2i` and `F + 2i + 1`, where `F = keccak256(abi.encode(B))`.
///    The library `Frames` gives the encoding of a frame. Frames above the
///    depth are never read, so a pop does not clear them. A flush of a `run`
///    call writes frames `low` to `depth - 1`, where `low` is the lowest
///    depth the stack had since the call's start or its last flush, and
///    leaves the frames below `low` as they were (`Arena.flush`). A run that
///    has finished writes no frame.
///
/// 3. The node graph. Each value, dead term and environment cell is a node
///    with a 32-byte reference (the library `Values` gives its encoding).
///    The words of the node with reference `ref` are at `N + 0` to `N + 2`,
///    where `N = keccak256(abi.encode(ref, NODES))` and
///    `NODES = keccak256("FormEvaluator.nodes")`. A reference is computed
///    from the content of its node, so equal nodes have one reference and
///    are kept once (hash-consing), and a node is never changed after it is
///    written. All runs share the node graph: a node that one run wrote has
///    the same content for every run that computes its reference.
library Slots {
    /// The seed of the base slot of each run.
    bytes32 internal constant RUNS = keccak256("FormEvaluator.runs");
    /// The seed of the slots of each node.
    bytes32 internal constant NODES = keccak256("FormEvaluator.nodes");
    /// The base slot, in transient storage, of the run of `evaluate`.
    bytes32 internal constant EVALUATE = keccak256("FormEvaluator.evaluate");

    /// The base slot `B` of the run `runId` of `owner`.
    function runBase(address owner, uint256 runId) internal pure returns (uint256) {
        return uint256(keccak256(abi.encode(owner, runId, RUNS)));
    }

    /// The slot `F` of frame 0 of the run whose base slot is `base`.
    function frameBase(uint256 base) internal pure returns (uint256) {
        return uint256(keccak256(abi.encode(base)));
    }

    /// The slot `N` of word 0 of the node `ref`.
    function nodeBase(bytes32 ref) internal pure returns (uint256) {
        return uint256(keccak256(abi.encode(ref, NODES)));
    }

    /// Reads one word: from storage when `tr` is false, from transient
    /// storage when `tr` is true.
    function load(bool tr, uint256 slot) internal view returns (bytes32 w) {
        assembly ("memory-safe") {
            switch tr
            case 0 { w := sload(slot) }
            default { w := tload(slot) }
        }
    }

    /// Writes one word: to storage when `tr` is false, to transient storage
    /// when `tr` is true.
    function save(bool tr, uint256 slot, bytes32 w) internal {
        assembly ("memory-safe") {
            switch tr
            case 0 { sstore(slot, w) }
            default { tstore(slot, w) }
        }
    }
}
