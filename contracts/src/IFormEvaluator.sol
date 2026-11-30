// SPDX-License-Identifier: Apache-2.0
pragma solidity >=0.8.30 <0.9.0;

import {IFormStore} from "./IFormStore.sol";

/// @title The source of a run's parts: the contract that owns the run
/// @notice A contract that begins a run on an `IFormEvaluator` gives the
/// run's input list through this view. The evaluator calls it on the run's
/// owner (the address that called `begin`) when the machine opens the list
/// at index `index`. The evaluator keeps no copy of the parts.
interface IFormPartSource {
    /// The three label hashes of part `index` of the owner's run.
    ///
    /// - Who calls: the evaluator, with a static call, during `run`, for each
    ///   `index` below the run's `count` that the machine opens, in any
    ///   order and possibly more than once.
    /// - Returns: `kind`, `qualifier` and `verdict`, each the keccak256 of a
    ///   label's bytes as `FORMAT.md` stores labels. The machine builds the
    ///   part's record from them (see `RunLabels.record`). The answer for one
    ///   `index` must be the same at every call once the run is sealed; the
    ///   evaluator does not check this.
    /// - Reverts: a revert, or an answer shorter than three words, makes the
    ///   evaluator's `run` revert as a whole; it is never read as an answer.
    function partLabels(uint256 index) external view returns (bytes32 kind, bytes32 qualifier, bytes32 verdict);
}

/// @title A shared evaluator that runs a stored BendTT definition on an input, in steps
/// @notice Terms used in this file (see `IFormStore` for definition, group
/// and key):
///
/// - The **machine** is the environment machine that `MACHINE.md`
///   specifies. It follows the call-by-value evaluation relation `Eval` of
///   BendTT (the inductive `Eval` of `bendtt.lean`, the kernel of Bend
///   2.0.39), with the data check at every binder of quantity 2. It runs
///   over the definitions in a `IFormStore`, found by key through `codeOf`
///   and read from their code;
///   the evaluator does not check a definition again, since the store
///   checked it before it kept it.
/// - A **step** is one transition of the machine as `MACHINE.md` defines it.
///   The work of one step (the nodes of stored groups it reads, the runtime
///   nodes it makes, its hashes, its lookups and its calls) does not depend
///   on the argument, on the number or the labels of the parts, or on the
///   number of steps done. It has an upper bound that the stored groups the
///   run reads set (`MACHINE.md`, section 9). The chain's cap on the size of
///   contract code limits the size of a stored group (`FORMAT.md` section
///   12.3), and so this bound.
///   In `run`, the gas of a step and of a call also depends on how the call
///   batches storage writes through an in-memory arena:
///   (1) Nodes and frames made during a `run` call stay in the arena in
///   memory rather than being written to storage (and nodes hashed) on each
///   step, so reading an arena-resident node or frame reads memory while
///   reading an earlier call's or already-flushed node or frame reads
///   storage. Memory expansion grows with the highest address the call
///   touches.
///   (2) A flush runs after any step that leaves the arena at or above its
///   size cap (`Arena.LIMIT`, 524,288 bytes) while steps remain and the run
///   has not ended, and again at the end of any call that did at least one
///   step. Unless the run has ended (`Done`), the flush writes to storage
///   only the arena-resident nodes and frames reachable from the run's state
///   at that point: it hashes each reachable arena node and writes its
///   non-zero words that differ from storage, and writes both words of each
///   arena frame (`low` to `depth - 1`) to its stack slots, then resets the
///   arena for reuse without shrinking EVM memory; during a flush, EVM
///   memory also holds the 128-byte hash buffer and walk stack above the
///   arena. A call that does zero steps skips the flush, and the final flush
///   of a call that ends the run writes no arena nodes or frames (so a call
///   that ends the run without a mid-call flush writes none, while any
///   earlier mid-call flush in that call still wrote what was reachable
///   then). Because nodes and frames no longer reachable at a flush are
///   never written, `run` gas is not monotone in `maxSteps`, and a flush of
///   a large live arena state can exceed a single transaction's gas limit
///   while a smaller `maxSteps` avoids it. None of this changes a step, a
///   step count, or a result.
///   `evaluate` keeps its run in transient storage with no arena, so it
///   adds no arena accumulation or flush (aside from normal EVM memory
///   high-water mark and EIP-2929 access warming within the call).
/// - A **label hash** is the keccak256 of a label's bytes as `FORMAT.md`
///   stores labels. Labels are compared by their hashes.
/// - A **run** is one evaluation, kept in this contract's storage under the
///   pair (owner, run id). The owner is the address that called `begin`.
///   Only the owner can seal or move its runs: every call reads and writes
///   the runs of `msg.sender` only. A run id is chosen by its owner and is
///   used once.
/// - The **input** of a run is a number, `argument`, and a list of parts.
///   The run starts from the term
///   `App Q1 (App Q1 (Ref entryKey) (LazyNat argument)) (LazyList 0)`.
///   `LazyNat n` is a lazy number node: it stands for the BendTT natural
///   number n and expands, when the machine matches on it, to the zero
///   constructor (n = 0) or to the successor constructor applied to
///   `LazyNat (n - 1)`. `LazyList i` is a lazy list node: it stands for the
///   list of parts from index i and expands to the end constructor
///   (i = count) or to a list cell of part i's record and `LazyList (i + 1)`.
///   The data check takes either node as data in one step, without
///   expanding it. `MACHINE.md` gives the exact terms each node expands to.
///   Neither node kind can be stored: they exist only inside a run.
/// - The **result**: a run ends with the status Value or Stuck. It is Value,
///   with result `keccak256(k)`, exactly when its final value (a lazy node
///   first expanded) is `Tup Q1 (Lab k) (Lab "()")`, where `k` is the bytes
///   of the label. Any other final value, or a term the machine cannot move
///   (no rule of `Eval` applies), is Stuck, with result 0.
///
/// The evaluator emits no events: the owner records what it needs. It never
/// reads `gasleft()`, the time, the block or the caller other than to find
/// the owner's runs, so a step's result is a pure function of the stored
/// run, the stored definitions and the owner's `partLabels` answers.
/// Running out of gas only prevents a call from completing; a call that
/// runs out of gas reverts and changes nothing. It has no owner, setter, pause, upgrade,
/// proxy or delegatecall, holds no tokens, and sets no limit on steps,
/// parts or terms: only the chain's gas limits bound one call, and a run
/// carries on over as many calls as it needs.
interface IFormEvaluator {
    /// The label hashes of the constructors the machine builds for a run's
    /// input. They come from the types of the stored definitions that the
    /// entry reads (the list, the part record and the natural numbers), and
    /// whoever begins the run gives them; the evaluator does not check them
    /// against the definitions. A wrong label gives a run that is Stuck, or
    /// one whose result is not what the definitions would give on the
    /// intended input.
    struct RunLabels {
        bytes32 cell; // the label of a list cell (a head and a tail)
        bytes32 end; // the label of the end of a list
        bytes32 record; // the label of a part's record (its kind, qualifier and verdict)
        bytes32 zero; // the label of the natural number zero
        bytes32 succ; // the label of the successor of a natural number
    }

    /// The status of a run. These are the only codes of a status:
    /// `MACHINE.md` section 8 uses the same numbers for Running, Value and
    /// Stuck. None and Begun are states of a run before its first step.
    enum RunStatus {
        None, // 0: no run of this owner has this id
        Begun, // 1: begun, not sealed; `run` is refused
        Running, // 2: sealed and not ended; `run` moves it
        Value, // 3: ended with a value of the result's shape; `result` is its label hash
        Stuck // 4: ended with any other value, or with a term that cannot move
    }

    /// Everything the evaluator keeps of a run that a reader needs. The
    /// machine state itself (terms, environments, continuations) is not
    /// part of this view.
    struct RunState {
        RunStatus status;
        bytes32 entryKey; // as given to `begin`; 0 while None
        uint256 argument; // as given to `begin`; 0 while None
        RunLabels labels; // as given to `begin`; all 0 while None
        uint256 count; // the number of parts, as given to `seal`; 0 while None or Begun
        uint256 steps; // the steps done so far, over every `run` call
        bytes32 result; // the result's label hash while Value; 0 otherwise
    }

    /// `begin` or `evaluate` was given a key that the store does not hold.
    error UnknownKey(bytes32 key);
    /// `begin` was given a run id that this owner has used already.
    error AlreadyBegun(uint256 runId);
    /// `seal` or `run` was given a run id that this owner has not begun.
    error NotBegun(uint256 runId);
    /// `seal` was given a run that is sealed already.
    error AlreadySealed(uint256 runId);
    /// `run` was given a run that is begun and not yet sealed.
    error NotSealed(uint256 runId);

    /// Begins a run of the definition `entryKey` on `argument`, under the
    /// pair (`msg.sender`, `runId`).
    ///
    /// - Who may call: anyone; the caller becomes the run's owner.
    /// - Checks: `formStore().stored(entryKey)`; the caller has no run of
    ///   this id.
    /// - Changes: writes the run with the status Begun and the start term
    ///   `App Q1 (App Q1 (Ref entryKey) (LazyNat argument)) (LazyList 0)`,
    ///   with `labels` for the constructors the machine builds. No step is
    ///   done. `argument` is any 256-bit number; it enters the run as one
    ///   lazy number node, so its size does not change the cost of a step.
    /// - Reverts: `UnknownKey(entryKey)` when the key is not stored;
    ///   `AlreadyBegun(runId)` when the caller has used this id.
    function begin(uint256 runId, bytes32 entryKey, uint256 argument, RunLabels calldata labels) external;

    /// Fixes the number of parts of the caller's run `runId`: the lazy list
    /// ends after part `count - 1` (with no part when `count` is 0).
    ///
    /// - Who may call: the run's owner (a call addresses the caller's own
    ///   runs only).
    /// - Checks: the run exists and is Begun.
    /// - Changes: writes `count` and the status Running. No step is done and
    ///   `partLabels` is not called.
    /// - Reverts: `NotBegun(runId)` when the caller has no run of this id;
    ///   `AlreadySealed(runId)` when the run is Running, Value or Stuck.
    function seal(uint256 runId, uint256 count) external;

    /// Does the next steps of the caller's run `runId`.
    ///
    /// - Who may call: the run's owner.
    /// - Checks: the run exists and is sealed.
    /// - Changes: does exactly `min(maxSteps, steps left)` steps, where the
    ///   steps left are those until the run ends, and saves the machine
    ///   state. It calls `partLabels(i)` on the owner, with a static call,
    ///   when the machine opens the list at index i. When the run ends in
    ///   this call, writes the status Value (with its result) or Stuck. On a
    ///   run that has ended it does nothing and returns its final status and
    ///   result with `done` 0; `maxSteps` 0 also does nothing.
    /// - Returns: `status` after the call (Running, Value or Stuck); `result`,
    ///   the result's label hash when Value and 0 otherwise; `done`, the
    ///   steps this call did (the run's total is `stateOf(...).steps`).
    /// - Reverts: `NotBegun(runId)`; `NotSealed(runId)` while the run is
    ///   Begun; a failed `partLabels` call, or one that returns less than
    ///   three words, reverts the whole call. Running out of gas reverts the
    ///   whole call, and the run is as it was before it.
    function run(uint256 runId, uint256 maxSteps) external returns (RunStatus status, bytes32 result, uint256 done);

    /// Runs the same machine to its end in one call, with the parts given
    /// inline, for previews by `eth_call`.
    ///
    /// - Who may call: anyone.
    /// - Checks: `formStore().stored(entryKey)`.
    /// - Changes: nothing that outlives the call; two calls to `evaluate` in
    ///   the same transaction must not affect each other (if an
    ///   implementation uses transient storage, EIP-1153, it must isolate or
    ///   clear it per call). It starts from the same
    ///   term as `begin`, with `parts.length` as the count, and
    ///   `parts[i] = [kind, qualifier, verdict]` in place of `partLabels(i)`.
    ///   It is not declared `view`, so that an implementation may keep the
    ///   machine in transient storage (EIP-1153); every view of this
    ///   contract reads the same before and after the call.
    /// - Returns: `status`, Value or Stuck; `result`, as `run` gives it;
    ///   `steps`, the number of steps the run took, equal to the total a
    ///   run begun, sealed and moved with `run` takes on the same input.
    /// - Reverts: `UnknownKey(entryKey)`. A run whose steps do not fit in the
    ///   call's gas runs out of gas; the evaluator does not stop it early.
    function evaluate(bytes32 entryKey, uint256 argument, RunLabels calldata labels, bytes32[3][] calldata parts)
        external
        returns (RunStatus status, bytes32 result, uint256 steps);

    /// The state of the run `runId` of `owner`.
    ///
    /// - Who may call: anyone; a view.
    /// - Returns: the run's `RunState`; for a pair with no run, status None
    ///   and every other field 0. It never reverts.
    function stateOf(address owner, uint256 runId) external view returns (RunState memory);

    /// The store whose definitions every run reads. Fixed at construction
    /// (an immutable), so the evaluator's code hash also commits to the
    /// store's address.
    function formStore() external view returns (IFormStore);
}
