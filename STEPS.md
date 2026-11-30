# Stepped settlement: the calls, views and events that the step sender uses

This document describes how a stored definition settles an instance of `BundleJudgeV3` on its stepped route across as many transactions as the run requires. It lists every contract call, view and event that the step sender (the binary `rules`, crate `crates/sender`) uses, and the rules that a tool must obey to calculate the same values as the contracts.

`FORMAT.md` defines stored groups, keys and labels. `MACHINE.md` defines a run of the evaluator machine: its inputs, its steps and its statuses. This document uses the terms of both.

This document lists the names that the contracts expose on the chain. It does not include their source code. A name in `code` style is the name of a contract, a call, an event, an error or a field.

## 1. Words used in this document

- The **form store** is a contract with the interface `IFormStore` (`contracts/src/IFormStore.sol`). It stores groups (`FORMAT.md`, section 12).
- The **form evaluator** is a contract with the interface `IFormEvaluator` (`contracts/src/IFormEvaluator.sol`). It runs the machine of `MACHINE.md`, one call at a time, and stores the state of each run between calls.
- An **instance** is a `BundleJudgeV3` contract deployed by a `BundleJudgeV3Factory` factory. The instance holds one **configuration**, a value of the struct `ConfigV3`, fixed at deployment.
- A **route** is the value of the configuration field `route`: `Package` (0), `Evaluator` (1) or `Stepped` (2). This document covers the route `Stepped`. The step sender sends no call of the other two routes.
- A **Pools contract** is a contract with the calls and events of section 10. It holds pools. A **pool** has an id, a `judge` (the only address permitted to call `rule` on it), a `content` (a 32-byte value), a time `lock`, a time `ruleBy`, and an `outcome`: `None` (0), `Yes` (1), `No` (2) or `Void` (3).
- A **part** is a value of the struct `Part`: `pools` (the address of a Pools contract, or 0), `id` (a pool id on that contract), `claim` (a 32-byte value that must equal the pool's `content`), `kind` (a 32-byte word) and `qualifier` (a 32-byte word, 0 when none is set).
- The **parts list** of an instance is a list of parts, `part_0` to `part_(n-1)`. The instance does not hold the list. The configuration holds only the list's **parts head** (section 4).
- A **parent pool** of an instance is a pool on a Pools contract whose `judge` is the instance and whose `content` equals the configuration's `content`. When the instance reaches `Final`, `forward` writes an outcome on each parent pool (section 8).
- A **label hash** is the keccak256 of the bytes of a label (`FORMAT.md`, section 3). The **short name** of a label is the bytes after its last dot (`FORMAT.md`, section 3).
- A **sender** is any address that sends a transaction to an instance. The contracts expose the same calls to every sender.

## 2. The form store

The step sender uses these calls, event and errors of `IFormStore`:

| Name | What it does |
| --- | --- |
| `store(bytes group) returns (bytes32[] keys)` | Runs the checks of `FORMAT.md` section 12.1 on `group`. When every check passes, it stores the group and returns the key of each member. Storing an already-stored group returns the same keys and changes nothing. |
| `stored(bytes32 key) returns (bool)` | Returns whether `key` is the key of a member of a stored group. |
| `codeOf(bytes32 key) returns (address code, uint32 position)` | Returns the address of the contract code that holds the member's group, and the member's position. `code` is 0 when the key is not stored. The group bytes start at byte 1 of that code (`FORMAT.md`, section 12.4). |
| event `Stored(bytes32 indexed key, address indexed code, uint32 position)` | Emitted once per member when `store` stores a group. |
| error `Refused(uint8 code, uint256 at)` | A check refused the group. `code` and `at` are the refusal code and position of `FORMAT.md` section 12.1. |
| error `NotCreated()` | Every check passed, but the code of the group was not created, for example because it exceeds the chain's cap on code (`FORMAT.md`, section 12.3). |

A group can name only keys that are already stored. A tool therefore stores the groups of a form in the order of the form (`FORMAT.md`, section 10), and sends each group's transaction only after every group that it names is stored.

`rules store` runs the checks of `FORMAT.md` on each group before sending anything, using both the keys held in the store and the keys of earlier groups in the form. Running the checks off the chain produces the same refusal code and position as the store.

## 3. The configuration

### 3.1 The fields

The struct `ConfigV3` has these fields, in this order. The ABI type follows each name.

| Field | ABI type | Used by the stepped route |
| --- | --- | --- |
| `content` | `bytes32` | yes: every parent pool's `content` |
| `logic` | `bytes32` | no: a value that the tools pass through |
| `parts` | `Part[]` | no: it must be empty on the stepped route |
| `outcomeOf` | `uint8[]` | yes: the outcome of each verdict index |
| `route` | `uint8` | yes: 2 |
| `rule` | `bytes32` | no |
| `submitter` | `address` | no |
| `submitBond` | `uint128` | no |
| `challengeBond` | `uint128` | no |
| `challengeWindow` | `uint32` | no |
| `fallbackJudge` | `address` | no |
| `fallbackWindow` | `uint32` | no |
| `fallbackFee` | `uint128` | no |
| `evaluator` | `address` | no |
| `evaluatorCodeHash` | `bytes32` | no |
| `evaluatorGas` | `uint64` | no |
| `entryKey` | `bytes32` | yes: the key of the stored definition that the run starts with |
| `formEvaluator` | `address` | yes: the form evaluator |
| `formEvaluatorCodeHash` | `bytes32` | yes: the code hash that the instance requires of the form evaluator |
| `partsHead` | `bytes32` | yes: the parts head (section 4) |
| `argument` | `uint256` | yes: the argument of the run (`MACHINE.md`, section 2) |
| `runLabels` | `RunLabels` | yes: the five run labels, `cell`, `end`, `record`, `zero` and `succ`, each a `bytes32` label hash |
| `kindWords` | `bytes32[]` | yes: the label maps (section 5) |
| `kindLabels` | `bytes32[]` | yes |
| `qualifierWords` | `bytes32[]` | yes |
| `qualifierLabels` | `bytes32[]` | yes |
| `unruledLabel` | `bytes32` | yes |
| `verdictLabels` | `bytes32[]` | yes |
| `ratePerPartRead` | `uint256` | yes: the step fund (section 9) |
| `ratePerEvalStep` | `uint256` | yes |
| `ratePerForward` | `uint256` | yes: the forward funds (section 9) |

The fields of the other two routes enter the configuration and its hash, so a tool must supply them exactly. The tools encode them and do not read them.

The view `config()` returns the configuration, and `configHash()` returns `keccak256(abi.encode(c))`. A tool that reads `config()` verifies that the hash of the returned configuration equals `configHash()`.

### 3.2 The configuration file

The step sender reads a configuration from a JSON file containing one object. Each field of section 3.1 is a member of the object with the field's name. Every field must be present. The step sender refuses the file when the object has a member that is not a field of section 3.1. It ignores other members in `runLabels` and in the objects of `parts`. The member values are:

- `bytes32` and `address`: a string starting with `0x` followed by 64 or 40 hex digits.
- An unsigned number: a string of decimal digits, a string of `0x` followed by hex digits, or a JSON number from 0 to 2^64 − 1.
- `outcomeOf`: a list of numbers 0 to 3, or of the names `None`, `Yes`, `No` and `Void`.
- `route`: a number 0 to 2, or one of the names `Package`, `Evaluator` and `Stepped`.
- `parts`: a list of objects with the members `pools`, `id`, `claim`, `kind` and `qualifier`.
- `runLabels`: an object with the members `cell`, `end`, `record`, `zero` and `succ`.
- A list of `bytes32`: a list of strings.

### 3.3 The address of an instance

A factory deploys the instance of a configuration with CREATE2 and salt 0. The constructor parameters are `(token, c, feePpm, feeRecipient)`. The factory fixes `token`, `feePpm` and `feeRecipient` at deployment. The address of the instance of configuration `c` is the last 20 bytes of

```
keccak256(0xff ‖ factory ‖ bytes32(0) ‖ keccak256(creationCode ‖ abi.encode(token, c, feePpm, feeRecipient)))
```

where `creationCode` is the creation code of `BundleJudgeV3`. The factory view `addressOf(c)` returns the same address. This repository does not include the creation code of `BundleJudgeV3`. `rules address` computes the address from a creation-code file that the caller supplies, or calls the factory's `addressOf(c)`, or does both and stops with an error when the two addresses are not equal.

## 4. The parts list and its hash chain

The hash chain of a parts list of `n` parts is:

```
h_n = 0
h_i = keccak256(abi.encode(part_i, h_(i+1)))      for i from n − 1 down to 0
```

`abi.encode(part_i, h_(i+1))` is 192 bytes: the five fields of the part, each in one 32-byte word (the address left-padded with zeros), followed by `h_(i+1)`. The **parts head** is `h_0`. The parts head of an empty list is 0.

A **chunk** consists of the parts `part_c` to `part_(d-1)`, sent together with the **tail** `h_d`. The instance folds the chunk from its last part back to its first, starting from the tail, and requires the result to equal the cursor's hash `h_c`. The cursor then moves to `d`, and the cursor's hash becomes the tail. A chunk of any size is verified as it arrives. A tail of 0 indicates that the chunk ends the list. An empty chunk whose tail equals the cursor's hash moves nothing; on an empty list this is `readParts([], 0)`.

The instance maintains two cursors, one per call:

- The **publish cursor**: `publishParts` moves it. Its hash is the value that the next published chunk must fold to. It equals 0 when every part is published.
- The **read cursor**: `readParts` moves it.

Neither call requires the other.

### 4.1 Where a tool finds the parts

The chain holds only the parts head, and a hash does not reveal the parts. The first copy of the parts on the chain therefore comes from a sender who holds the list. That sender calls `publishParts`, and the instance emits one `PartPublished` event per published part.

- A tool with a copy of the list (a **parts file**) first verifies that the copy's hash chain equals the configuration's `partsHead`. If it does not, the tool refuses the file. With a matching file, the tool can publish and read.
- A tool without a parts file reads parts only from `PartPublished` events. It cannot publish. While the publish cursor's hash is not 0, the parts from index `progress().published` onward are not on the chain yet. The tool reports the instance as **waiting to be published** and sends no call that requires those parts.

A tool verifies the published parts against the parts head by folding `part_0` to `part_(p-1)` back from the publish cursor's hash `h_p` and requiring the result to equal `partsHead`.

### 4.2 The parts file

The step sender reads and writes a parts file as a JSON object with the member `parts`, containing a list of objects with the members `pools`, `id`, `claim`, `kind` and `qualifier` (encoded as in section 3.2). When every part of the list is published, `rules parts` also writes the member `partsHead`, which is the parts head of the list in the file. When not every part is published, the file has no member `partsHead`. When a parts file has the member `partsHead`, the step sender refuses the file if `partsHead` does not equal the parts head of its parts.

## 5. The label maps and the short-name rule

The stored definitions use labels, while a part holds 32-byte words. The configuration's **label maps** map each word to a label hash. When the instance reads a part:

- **Kind.** The label hash is `kindLabels[j]` at the lowest `j` below `min(kindWords.length, kindLabels.length)` where `kindWords[j]` equals the part's `kind`. When no such `j` exists, the word is unknown.
- **Qualifier.** A qualifier of 0 maps to `qualifierLabels[0]`, and is unknown when `qualifierLabels` is empty. Any other qualifier maps to `qualifierLabels[j]` at the lowest `j` below `min(qualifierWords.length, qualifierLabels.length)` where `qualifierWords[j]` equals it. When no such `j` exists, the word is unknown.
- **Outcome.** Let `nv = min(verdictLabels.length, outcomeOf.length)`. A settled part with outcome `None` maps to `unruledLabel`. A settled part with outcome `Yes`, `No` or `Void` maps to `verdictLabels[j]` at the unique `j < nv` where `outcomeOf[j]` equals the outcome and `verdictLabels[j]` does not equal `unruledLabel`. When no such `j` exists, or more than one exists, the outcome has no reading.

The instance does not check the label hashes against the stored definitions.

The **short-name rule** is how the step sender builds label maps from words. A word `w` maps to the label `L` of the stored definitions whose short name equals `w`. The word entry in the map is `keccak256(w)` and the label hash is `keccak256(L)`. For example, when the stored definitions contain the labels `Color.Red` and `Color.Green`, the word `Red` maps to `Color.Red`. When zero labels or more than one label have the short name `w`, the rule produces no label and the tool refuses the word.

## 6. The run

The instance has one run on the form evaluator: run id 0, under the instance's address. The instance calls `IFormEvaluator` as follows:

- The first `readParts` calls `begin(0, entryKey, argument, runLabels)`. The form evaluator reverts with `UnknownKey(entryKey)` when the form store does not hold `entryKey`.
- The `readParts` call that reads the last part (the chunk with tail 0) calls `seal(0, n)`. On an empty list, the first `readParts([], 0)` calls `begin` and then `seal(0, 0)`.
- `step(maxSteps)` calls `run(0, maxSteps)`. The form evaluator executes exactly the smaller of `maxSteps` and the steps remaining (`MACHINE.md`, section 10). It reads part `i` through the instance's view `partLabels(i)`.

Before each of these calls, the instance verifies that the form evaluator's code hash equals `formEvaluatorCodeHash` (else `WrongEvaluatorCode`) and that its code is not delegated (else `EvaluatorDelegated`). A failed call to the form evaluator reverts the instance's call with `EvaluatorFailed(data)`, where `data` is the first 260 bytes of the form evaluator's revert data. The step sender decodes the form evaluator's errors from `data`: `UnknownKey(bytes32 key)`, `AlreadyBegun(uint256 runId)`, `NotBegun(uint256 runId)`, `AlreadySealed(uint256 runId)` and `NotSealed(uint256 runId)`.

The view `stateOf(address owner, uint256 runId)` of the form evaluator returns the struct `RunState` (`status`, `entryKey`, `argument`, `labels`, `count`, `steps`, `result`). The view `formStore()` returns the address of the form store.

`RunStatus` is `None` (0), `Begun` (1), `Running` (2), `Value` (3) or `Stuck` (4).

### 6.1 The end of the run

When `run` returns:

- `Value` with result `r`: if `r` equals `unruledLabel`, the instance ends in phase `Undecided` with cause `Unruled`. Otherwise, the verdict index is the lowest `j < nv` where `verdictLabels[j]` equals `r`. When no such `j` exists, or when `outcomeOf[j]` equals `None`, the instance ends in phase `Undecided` with cause `Unmapped`. Otherwise, the instance ends in phase `Final` with `verdict()` equal to `j`, `reasons()` equal to `entryKey`, and `feeTo()` equal to the sender of that `step`.
- `Stuck`: the instance ends in phase `Undecided` with cause `Stuck`.
- `Running`: the phase stays `None`.

## 7. The calls of the stepped route

The phase of an instance (`phase()`) is `None` (0), `Submitted` (1), `Challenged` (2), `Final` (3) or `Undecided` (4). On the stepped route, it remains `None` until the instance ends in `Final` or `Undecided`.

### 7.1 `publishParts(Part[] chunk, bytes32 tail)`

Anyone can call this in any phase. It checks the chunk against the publish cursor (section 4), emits `PartPublished(uint256 indexed index, Part part)` per part, and advances the publish cursor. It pays nothing and reads no pool. It reverts with `WrongRoute()` on another route, and with `ChunkMismatch(uint256 cursor)` when the chunk does not fold to the cursor's hash.

### 7.2 `readParts(Part[] chunk, bytes32 tail)`

Anyone can call this in phase `None` until the run is sealed. It checks the chunk against the read cursor, then reads each part of the chunk in order from its pool by calling `pool(id)` and `stage(id)` on the part's Pools contract. A part is **settled** when its pool's outcome is written, or when the block timestamp is at or after its `ruleBy`. On each part:

1. A part whose `pools` is 0 is never settled, and the call reverts with `NotDecided()`.
2. A part whose pool does not exist (its `judge`, as returned by `pool(id)`, is 0) causes the call to revert with `NotDecided()` until the pool is opened.
3. A part whose pool's `judge` is the instance ends the run with cause `SelfPart`. A part whose pool's `content` does not equal the part's `claim` ends the run with cause `NotThisClaim`.
4. A part that is not settled causes the call to revert with `NotDecided()`. A later call reads it again.
5. A part whose outcome has no reading (section 5) ends the run with cause `NoReading`.
6. A part whose kind or qualifier is unknown (section 5) ends the run with cause `UnknownWord`.
7. Otherwise, the part is **recorded**: the instance stores it, extends the snapshot hash (section 7.6) and emits `PartRead(uint256 indexed index, uint8 stage, uint8 outcome, bool settled, uint64 lock, uint64 ruleBy)`.

A part that ends the run is not recorded. The parts before it in the chunk are recorded. The run ends in phase `Undecided`, and the call does not revert.

A part can name a pool id that is not opened yet. `readParts` then reverts with `NotDecided()` (item 2) until that id is opened, when `pool(id)` returns its `judge` and `content` and its `PoolOpened` event records them. Until then, nothing shows which `judge` will decide that part. A tool that builds a parts list therefore names only existing pools whose `content` equals the part's `claim`, and a tool that displays a parts list prints the `judge` of each part's pool.

The first `readParts` call begins the run, and the chunk with tail 0 seals it (section 6). The call then pays its sender from the step fund per part that it read (section 9).

`readParts` reverts with `WrongRoute()`, `WrongPhase(uint8 now_)`, `AllRead()` (the run is sealed: `progress().run` is `Running`, `Value` or `Stuck`), `ChunkMismatch(uint256 cursor)`, `NotDecided()`, `WrongEvaluatorCode()`, `EvaluatorDelegated()` or `EvaluatorFailed(bytes data)`. A call that reverts records nothing.

### 7.3 `step(uint256 maxSteps)`

Anyone can call this in phase `None` once the run is sealed. It calls `run(0, maxSteps)` on the form evaluator and emits `Stepped(address indexed sender, uint256 steps, uint8 status)`. When the run ends, the instance ends as section 6.1 describes and emits `Ended(uint8 phase, uint8 cause, uint256 index, bytes32 result)`. The call then pays its sender from the step fund per evaluator step that it ran (section 9). Calling with `maxSteps` 0 runs nothing and pays nothing.

`step` reverts with `WrongRoute()`, `WrongPhase(uint8 now_)`, `NotAllRead()` (the run is not sealed: `progress().run` is `None` or `Begun`), `WrongEvaluatorCode()`, `EvaluatorDelegated()` or `EvaluatorFailed(bytes data)`. When the call runs out of gas, it reverts and the run remains unchanged.

The result of a step does not depend on its sender, on `maxSteps` or on gas: `maxSteps` and the available gas determine only where a call stops. Any sequence of calls by any senders produces the same `phase()`, `verdict()`, `reasons()` and `snapshotHash()`. Only `feeTo()` and the payments from the funds depend on the senders.

### 7.4 `partLabels(uint256 index) returns (bytes32 kind, bytes32 qualifier, bytes32 verdict)`

A view that returns the three label hashes of recorded part `index`, mapped through the label maps (section 5). The form evaluator reads parts through this view. It reverts with `NoSuchPart(uint256 index)` when the part at `index` is not recorded.

### 7.5 `progress() returns (Progress)`

A view that returns the struct `Progress` with these fields:

| Field | ABI type | Value |
| --- | --- | --- |
| `published` | `uint256` | the publish cursor: the number of parts published |
| `publishCursor` | `bytes32` | the publish cursor's hash; 0 when every part is published |
| `read` | `uint256` | the read cursor: the number of parts recorded |
| `readCursor` | `bytes32` | the read cursor's hash, a value to display |
| `run` | `uint8` | the `RunStatus` of the run |
| `steps` | `uint256` | the evaluator steps run, across every `step` call |
| `cause` | `uint8` | the `EndCause` when the phase is `Undecided`, else `None` |
| `causeIndex` | `uint256` | the index of the part that ended the run when `cause` is 1 to 4, else 0 |

`EndCause` is `None` (0), `SelfPart` (1), `NotThisClaim` (2), `NoReading` (3), `UnknownWord` (4), `Stuck` (5), `Unruled` (6) or `Unmapped` (7).

Whether every part has been read is determined by `run`, not by a cursor: the run is sealed when `run` is `Running`, `Value` or `Stuck`.

### 7.6 The snapshot hash

The view `snapshotHash()` returns a rolling hash of the recorded parts:

```
s_0 = 0
s_(i+1) = keccak256(abi.encode(s_i, view_i))
```

where `view_i` is the struct `PartView` of recorded part `i` as read (`stage`, `outcome`, `settled`, `lock`, `ruleBy`), which are the fields of its `PartRead` event. Anyone can recompute it from the `PartRead` events, and it is identical regardless of chunk sizes.

## 8. Ruling the parent pools: `forward(address pools, uint256 id)`

Anyone can call this once the instance is `Final`. The instance verifies that the pool's `judge` equals the instance (else `NotThisJudge()`) and that its `content` equals the configuration's `content` (else `NotThisClaim()`). It then calls `rule(id, outcomeOf[verdict], reasons)` on the Pools contract and emits `Forwarded(address indexed pools, uint256 indexed id, uint8 outcome, bytes32 reasons, uint256 fee)`. Any judge fee paid by the Pools contract to the instance goes to `feeTo()`. The call then pays its sender from that pool's forward fund (section 9).

The Pools contract accepts `rule` at most once per pool, and only when its outcome is `None` and the block timestamp is at or after the pool's `lock` and before its `ruleBy`. This interval is the pool's **forward window**. Outside it, `rule` reverts with `TooEarly(uint64 from)`, `TooLate(uint64 until)` or `AlreadyRuled()`, and `forward` reverts with the same error.

A tool finds an instance's parent pools in the `PoolOpened` events of a Pools contract: those whose `judge` equals the instance and whose `content` equals the configuration's `content`.

## 9. The step fund and the forward funds

The configuration fixes three rates in the smallest unit of the instance's `token()`. They never change, and any value is valid, 0 included.

- `ratePerPartRead`: `readParts` pays its sender this rate per part that it read (each part that it recorded, plus any part that ended the run).
- `ratePerEvalStep`: `step` pays its sender this rate per evaluator step that it ran.
- `ratePerForward`: `forward(pools, id)` pays its sender this rate once.

`publishParts` is unpaid.

The **step fund** pays `readParts` and `step`. Each **forward fund** applies to one pool `(pools, id)` and pays only `forward(pools, id)`. A pool with no forward fund is forwarded unpaid.

**The amount.** A payment is `rate × units`. When that product exceeds the fund's balance, or does not fit in 256 bits, the payment is the fund's entire balance. A payment of 0 executes no transfer and emits no event. A call on an empty fund still executes, unpaid.

**The calls.** Anyone can call any of these at any time, in any phase:

| Call | What it does |
| --- | --- |
| `fund(uint256 amount)` | Adds `amount` to the step fund. The token transfer requires an allowance of at least `amount` from the sender to the instance (`approve`). |
| `withdraw() returns (uint256 amount)` | Returns the sender's unspent share of the step fund. |
| `fundForward(address pools, uint256 id, uint256 amount)` | Adds `amount` to the forward fund of pool `(pools, id)`. The same allowance applies. |
| `withdrawForward(address pools, uint256 id) returns (uint256 amount)` | Returns the sender's unspent share of that forward fund. |
| `fundOf(address funder)` | A view: the amount that `withdraw()` returns to `funder` now. |
| `fundBalance()` | A view: all tokens in the step fund. The instance pays senders from all of them. |
| `forwardFundOf(address pools, uint256 id, address funder)` | A view: the amount that `withdrawForward(pools, id)` returns to `funder` now. |
| `forwardBalance(address pools, uint256 id)` | A view: all tokens in that forward fund. The instance pays a `forward` from all of them. |

**The events.** Each event identifies its fund by a 32-byte **fund id**: 0 on the step fund, and `keccak256(abi.encode(pools, id))` on the forward fund of `(pools, id)`.

- `Funded(bytes32 indexed fund, address indexed funder, uint256 amount)`: an amount deposited.
- `StepPaid(bytes32 indexed fund, address indexed to, uint8 what, uint256 units, uint256 amount)`: a payment from a fund. `what` is `PartsRead` (0), `EvalSteps` (1) or `Forward` (2).
- `Withdrawn(bytes32 indexed fund, address indexed funder, uint256 amount)`: an unspent share returned.

**Shares and epochs.** A deposit receives shares of the fund's **active epoch**. When the active epoch has no shares, the deposit goes into the active epoch. When the active epoch's balance is 0 and it has shares, or when its share total does not equal its balance and the share arithmetic of a deposit would exceed 2^256 − 1, the deposit opens a new epoch and closes the active epoch. The share total and the balance of an epoch stay equal until the instance pays a sender from that epoch. A closed epoch accepts no more deposits, but the instance still pays senders from its balance. A payment draws from the closed epoch that still holds a balance first, and any remainder draws from the active epoch. Thus the instance pays from the oldest balance first, and within each epoch payments draw from that epoch's funders' shares in proportion. A withdrawal pays the funder's share of what remains in the epoch that holds the funder's deposit, active or closed. When a funder deposits again and the funder's earlier shares are in an epoch other than the epoch of the new deposit (a closed epoch, or the epoch that this deposit closes), the deposit removes those shares from their epoch, as a withdrawal does. It adds their value to the epoch of the new deposit together with `amount`, at one share per unit. The instance transfers no tokens to the funder's wallet and emits no `Withdrawn` event. The total balance of the fund therefore increases by exactly `amount`. Payments to senders then draw from that moved value as part of the epoch of the new deposit, after the other funders of the closed epoch. To withdraw the earlier share to the funder's wallet, call `withdraw()` or `withdrawForward(pools, id)` before the deposit. A deposit into the active epoch that would receive 0 shares reverts with `NoShares()`.

## 10. The Pools calls and events that the step sender uses

| Name | What it does |
| --- | --- |
| `pool(uint256 id) returns (Pool)` | Returns the struct `Pool`: `judge`, `lock`, `outcome`, `yesOnly`, `ruleBy`, `noOnly`, `yes`, `no`, `judgeFee`, `stakeMin`, `remaining`, `basis`, `space`, `rules`, `content`. A pool that does not exist has `judge` 0. |
| `stage(uint256 id) returns (uint8)` | Returns `Open` (0), `Locked` (1), `Unopposed` (2), `Ruled` (3) or `TimedOut` (4). Reverts with `NoSuchProposition(uint256 id)` when the pool does not exist. |
| `claimable(uint256 id, address staker) returns (uint256)` | Returns the amount that `claim(id, staker)` pays now, or 0 when `claim` would revert. |
| `claim(uint256 id, address staker) returns (uint256 paid)` | Anyone can call it. Pays to `staker` the amount that `claimable(id, staker)` returns. Reverts with `TooEarly(uint64 from)` before the pool can pay, `AlreadyPaid()`, or `NothingOwed()`. |
| `rule(uint256 id, uint8 outcome, bytes32 reasons)` | Called by the instance inside `forward`; the step sender does not call it directly. Reverts with `NotJudge()`, `BadRuling()`, `AlreadyRuled()`, `TooEarly(uint64 from)` or `TooLate(uint64 until)`. |
| event `PoolOpened(uint256 indexed id, bytes32 indexed space, address indexed opener, bytes32 rules, bytes32 content, address judge, uint64 lock, uint64 ruleBy, uint128 judgeFee, uint128 stakeMin, address yesOnly, address noOnly, bytes32 termsHash)` | Emitted once per pool when it opens. |

## 11. What `rules step` sends

`rules step` reads the instance and sends the next step that is due. It sends at most one transaction per invocation, except after a `step` that runs out of gas (described below), and only when `--send` and `--key-file` are given. Without `--send`, it simulates the transaction and stops.

1. When the phase is `Undecided`, nothing is due. The command prints the cause.
2. When the phase is `Final`, the command prints the verdict, the outcome and `feeTo()`. With `--pools <address>`, it also prints each parent pool of the instance on that Pools contract from the `PoolOpened` events in the block range, whether its forward window is open or closed, and the payment of a `forward` on that pool. `rules forward` sends `forward` on one pool.
3. When the phase is `None`, a parts file is given, and the publish cursor's hash is not 0, `publishParts` is due from the publish cursor to the end of the list.
4. When the run is `None` or `Begun`, `readParts` is due from the read cursor to the last part that the tool has. Without a parts file, the tool has only the published parts. When the read cursor is at the last published part and not every part is published, the instance is waiting to be published.
5. When the run is `Running`, `step` is due. `maxSteps` is a step count whose transaction estimate fits under the gas cap, found by the search described below. Because `FormEvaluator.run` writes to storage only what the saved state reaches at a flush (and writes no arena nodes or frames in the final flush when the run ends), the gas of `step` is not monotone in `maxSteps`, so a larger step count can also fit; the size chosen always fits under the gas cap. The reference evaluator (`crates/eval`) then runs the same machine on the same stored definitions and parts from the start up to the instance's step count plus `maxSteps` steps. The command then reports whether this step ends the run and with which result, without running the reference further than the chain can advance in this step.

The command reads the instance's state at one block: the latest block when the command starts. It reads logs from `--from-block` (0 when not given) to `--to-block` (that block when not given). It ignores the log of a part whose index is at or after the publish cursor of that state, because that part was published after that block. Before the command simulates or sends `step`, it reads a new latest block and reads `progress()` at that block. When the run moved, it reads the instance's state again at that block and calculates the gas cap again at that block (described below).

The reference evaluator reads the stored definitions from the form store of the instance's form evaluator, at the block of the state. It runs the store checks (`FORMAT.md`, section 12.1) on each group that it reads, in storing order. When the checks refuse a group, the command stops with an error.

Each time the command reads the instance, it checks what it read before continuing: code exists at the instance's address, and the hash of `config()` equals `configHash()` (section 3.1). On the route `Stepped`, code exists at the form evaluator and the keccak256 of that code equals `formEvaluatorCodeHash`. With `--form-evaluator <address>`, an instance on the route `Stepped` must name that form evaluator. With `--factory <address>`, the factory's `addressOf(config())` must equal the instance (section 3.3). When any check fails, the command stops with an error and runs and sends nothing. `rules parts`, `rules status`, `rules eval --instance`, `rules forward` and `rules fund` read the instance with the same checks.

The command sizes each transaction using `eth_estimateGas` under a **gas cap**. The gas cap is the most gas of one transaction at the latest block: the gas limit in its header, or, on an Arbitrum chain, the least of that limit and the values that the chain's gas information contract at address `0x6c` gives with `getMaxTxGasLimit()` and as the third value of `getGasAccountingParams()`, each read at that block and used only when the chain gives it and it is not 0. With `--gas-headroom <h>`, the gas cap is that gas minus `h`. With `--gas-limit <l>`, the gas cap is `l`, or that gas when it is less. The command requests each estimate at the block of the state that it read. A size fits when the node returns an estimate of a transaction of that size, and that estimate is at most the gas cap. A size does not fit when the estimate exceeds the gas cap, when the node returns a call failure, or when the node returns another error. When the node returns the error "no such method" (code -32601), or when the request receives no JSON-RPC answer (for example, a connection error, a time limit or an HTTP error status), the search stops and the command stops with an error. The command determines the transaction size with this search:

1. On `publishParts` and `readParts`, the command starts with every part that is due. When the size does not fit, the command halves the chunk size, rounded up, and requests an estimate again, down to one part. It uses the first size that fits.
2. On `step`, the command starts at one step and doubles `maxSteps` while the estimate fits. It then halves the gap between the largest tried `maxSteps` that fits and the smallest that does not until they are adjacent. Because `step(n)` with `n` above the remaining steps executes only the remaining steps, when a doubled `maxSteps` returns the same estimate as the previous one, the command checks with the reference evaluator whether the smaller value completes the run. If it does, the search stops; if the run is still `Running`, the search promotes the doubled size and continues doubling from there. Because the gas of `step` is not monotone in `maxSteps`, a larger step count can also fit beyond the one found.

On some chains, the gas limit in the block header is much larger than the gas that one transaction can use. On such a chain the gas cap does not stop an oversized transaction. The node returns an error for the estimate of that transaction instead. That size does not fit, and the search continues with a smaller size.

When the node returns an error for the estimate of a size and a smaller size fits, the command writes one line to standard error. That line contains the smallest size that the node refused and the node's message. When the node returns an error for the estimate of the smallest size (one part or one step), the command stops with an error that includes the node's message. When the node returns an error for the estimate of a larger size, and the smallest size does not fit because the call fails or the estimate exceeds the gas cap, the error also includes the smallest size that the node refused and the node's message. This case occurs only for `publishParts` and `readParts`, because the search for `step` starts at one step and stops when one step does not fit. These messages do not include the full URL of the node.

On `readParts` and `step`, the command prints the payment that the transaction receives from the step fund, calculated from the rate, the units and the fund's balance. On `readParts`, the payment is smaller when a part in the chunk ends the run.

Immediately before the command simulates or sends `step`, it reads a new latest block and reads `progress()` at that block. The command does this with or without `--send`. When the step count or the run status differs from before, another sender's transaction moved the run. The command then reads the instance again at that block with the checks above, calculates the gas cap again at that block, and re-sizes and re-estimates the step from the new state. When the phase is no longer `None` or the run is no longer `Running`, the command sends nothing.

The gas limit of the transaction is the estimate. With `--gas-headroom <h>`, it is the estimate plus `h`. With `--gas-limit <l>`, it is `l`.

Another sender's step can be mined before the transaction. The same `maxSteps` then executes later steps of the run, which can cost more gas than the estimate (and the difference can be large when the new stopping step flushes a larger reachable state), so the transaction can consume its entire gas limit and revert. A reverted transaction changes nothing on the instance or its run (section 7.3), so sending the step again is safe. On a mined revert, the command prints whether the transaction used all of its gas limit. When the transaction did not use all of its gas limit, the command also prints the result of a new simulation of the call.

With `--send`, when the transaction of `step(n)` is mined and uses all of its gas limit, and `n` is more than 1, the command reads a new latest block, reads the instance again at that block with the checks above, calculates the gas cap again, sizes the step again with the search of item 2 but with no size above `n` halved and rounded up, and sends it. This repeats down to one step. When `step(1)` runs out of gas, or a transaction reverts with gas left, the command stops with the error described above. When the instance read again is no longer in phase `None` with the run `Running`, the command sends nothing more.

`rules store` simulates `store(group)` before sending it, and compares the keys returned by the simulation with the keys computed locally (`FORMAT.md`, section 9). When they differ, or when the return data does not decode as a list of keys, it sends nothing.

## 12. ERC-20 calls

The step sender uses `approve(address spender, uint256 amount)`, `allowance(address owner, address spender)` and `balanceOf(address owner)` on the instance's token when running `fund` and `fundForward`.
