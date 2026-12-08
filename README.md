# darwin-rules

`darwin-rules` contains tools to encode BendTT definitions into a binary form and store them on a chain, to run them with the evaluator machine, to check stored definitions and deployed contracts against source files, and to run and settle a `BundleJudgeV3` instance in steps. The repository provides an encoder with a key calculator, a type check, a reference evaluator, a step sender (the binary `rules`), a WebAssembly build with a JavaScript module, and the `FormStore` and `FormEvaluator` Solidity contracts.

## Contents

- `FORMAT.md`: the binary encoding of BendTT definitions, groups and keys, and the checks that a store runs.
- `MACHINE.md`, `docs/lazy-inputs.md`, `docs/live-order.md`: the evaluator machine, and why a run on stored definitions finishes.
- `STEPS.md`: the calls, views and events of stepped settlement, and the rules that a tool must obey to calculate the same values as the contracts.
- `contracts/src/`: the form store `FormStore` and the form evaluator `FormEvaluator`, with their interfaces `IFormStore` and `IFormEvaluator`, the libraries `FormCodec` (decoding and checks of a group) and `LiveCheck` (check 7 of `FORMAT.md`, section 12.1), and in `contracts/src/eval/` the libraries of the evaluator machine. Contract tests are in `contracts/test/`.
- `crates/bendtt-check`: a Rust port of the checker of Bend 2.0.39's kernel, `bend2/bendtt.lean`.
- `crates/form`: the encoder, the decoder, key calculation, the store checks, a text view and Bend's type check on stored definitions, as `FORMAT.md` defines them.
- `crates/eval`: the reference evaluator implementing the machine of `MACHINE.md`, together with a naive reading of the relation `Eval` and a comparison with the kernel's evaluator `Term.wnf`.
- `crates/tally`: the formats and calculations of the tally judge (`FORMAT.md`, sections 16 to 18, and `STEPS.md`, section 13).
- `crates/sender`: the step sender, a library and the binary `rules`.
- `crates/wasm`: a WebAssembly build of the encoder, key calculation, the store checks, the type check, the text view and the evaluator, used from JavaScript and TypeScript.
- `Cargo.lock`: the versions of the Rust dependencies. Each `cargo build`, `cargo test`, `cargo clippy` and `cargo run` command in the scripts includes `--locked`, so that each build uses these versions.
- `rust-toolchain.toml`: Rust version 1.99.1, the components `clippy` and `rustfmt`, and the target `wasm32-unknown-unknown`. `rustup` reads this file.
- `rustfmt.toml`: the layout settings that `cargo fmt` applies to the Rust code.
- `js/darwin-rules.mjs`: a JavaScript module that loads the WebAssembly build.
- `js/darwin-rules.wasm.sha256`: the SHA-256 of the WebAssembly file that this repository builds, in the format that `sha256sum -c` reads. The file names `darwin-rules.wasm`, so `sha256sum -c darwin-rules.wasm.sha256` checks the WebAssembly file only when run in the directory `js`.
- `fixtures/`: generic BendTT books and cases used to test the evaluator and the type check.
- `scripts/test.sh`: the repository test suite (refer to **Build**; `scripts/gas-harness.sh` runs separately).
- `scripts/wasm.sh`: builds the WebAssembly file two times from clean directories, compares the SHA-256 values of the two outputs, and compares the matching SHA-256 with the value in `js/darwin-rules.wasm.sha256`.
- `scripts/vectors.sh`: writes `vectors/keys.json` (the keys of the fixtures' groups) and `vectors/tally.json` (the test vectors of the tally judge, including `vectors/tally-generic.json` when present).
- `scripts/checks.sh`: writes `vectors/checks.json`. With `--check`, it compares the generated output with `vectors/checks.json` and prints `CHECKS unchanged` when they are equal.
- `vectors/checks.json`: groups paired with the output of the store checks, covering each pair of checks whose order changes the refusal and covering the live check. Both the Rust tests and the store contract tests read this file.
- `scripts/creation.sh`: writes the creation code of `FormStore` and `FormEvaluator` to `contracts/creation/` and writes their sizes and hashes to `vectors/creation.json`.
- `scripts/storediff.sh`: the differential check of the store. It writes test cases with the store checks of `crates/form`, sends each case to a new `FormStore` in a `forge` test, and compares the results.
- `scripts/evaldiff.sh`: the differential check of the evaluator. It runs random books with the reference evaluator of `crates/eval` and with `FormEvaluator` in a `forge` test, and compares the results.
- `scripts/gas-harness.sh`: runs the gas and state harness of `contracts/test/gas-harness` on a local anvil node. It sends the calls of each case in real transactions, cut in several ways, checks after every transaction that the saved state of the run reads back from storage, compares each result with the reference evaluator and with `evaluate`, and prints the gas of the calls.
- `gas/step-gas.json`: the gas table of stepped settlement, measured in tests. It gives the gas of one part that `readParts` reads (`gasPerPartRead`), of one evaluator step that `step` runs (`gasPerEvalStep`) and of one `forward` call (`gasPerForward`). `gasPerEvalStep` is an average: the gas of every `step` call of one run of 687 steps, in calls of up to 1,000 steps, divided by the steps. `run` writes to storage at the end of a call, and in the middle of a call when its arena reaches `Arena.LIMIT`, so shorter calls spend more gas per step and longer calls spend less. A tool can use these values to divide a fee between the three calls for calls near the measured size. No tool in this repository reads the file.

## Build

The Rust crates use Rust edition 2024. Build the binary `rules` with:

```
cargo build --locked --release -p sender --bin rules
```

The built binary is `target/release/rules`. Run the Rust test suite with `cargo test --locked --release --workspace`.

Run the repository test suite with `bash scripts/test.sh <store seed> <store count> <evaluator seed> <evaluator books>`. The script runs these stages in order and stops at the first stage that fails: `cargo fmt --all --check`, the Rust build, the Rust tests, `clippy`, `scripts/wasm.sh`, the contract build, the contract layout check, the contract tests, `scripts/storediff.sh` with the store seed and the store count, `scripts/evaldiff.sh` with the evaluator seed and the evaluator books, and `scripts/vectors.sh`, `scripts/checks.sh` and `scripts/creation.sh` with `--check`. The script has no default values for its four arguments. Test runs of this repository use `bash scripts/test.sh 41 4000 23 2000`. Run the anvil transaction harness separately with `bash scripts/gas-harness.sh`.

Build the WebAssembly file with `bash scripts/wasm.sh`. The script adds the target `wasm32-unknown-unknown` with `rustup`, builds the file two times from clean directories, and prints `WASM identical` and the SHA-256 of the file when both builds match. Then the script compares the SHA-256 of the file with the SHA-256 in `js/darwin-rules.wasm.sha256`. When they differ, the script prints both values and exits with code 1. With `--update`, the script writes the SHA-256 of the file to `js/darwin-rules.wasm.sha256` and does not compare the two values. Finally, the script copies the file to `js/darwin-rules.wasm`. When the script exits with code 1, it does not copy the file.

## How to use darwin-rules

### 1. Encode a BendTT definition and store its form on a chain

1. Encode an entry definition and all definitions that it names into a form file (`FORMAT.md`, section 10):
   `rules encode <books> --entry <name> --out <form-file>`
2. Run the store checks locally and inspect the member keys:
   `rules check <form-file> [--code-cap <bytes>]`
   `rules key <form-file> [--store <address>]`
3. Simulate storing the groups, then send the transactions in group order with `--send` and `--key-file`:
   `rules store <form-file> --rpc <url> --store <address> [--code-cap <bytes>] --send --key-file <key-file>`

### 2. Check a stored form and deployed contracts against source

1. Read stored definitions from a `FormStore` contract with `--rpc <url> --store <address> --key <key>` and inspect them with `rules show`, `rules typecheck`, or `rules eval`.
2. Compute the keys of local BendTT source files with `rules key <books> --entry <name> [--store <address>]` and compare them with the stored key.
3. Compare deployed `FormStore` and `FormEvaluator` contracts with this build using `bash scripts/creation.sh --check` and the steps in **Compare the code at an address with this build** below.

### 3. Send settlement steps of a `BundleJudgeV3` instance and collect payment

1. Read the instance's phase, progress, payment rates, step fund balance and part pools with `rules status --rpc <url> --instance <address>`. Add `--forward <pools>:<id>` to read the balance of a forward fund, and optionally add `--form-evaluator <address>` and `--factory <address>`.
2. Export published parts from chain logs with `rules parts --rpc <url> --instance <address> [--out <file>]`.
3. Find, simulate and send the next due step (`publishParts`, `readParts` or `step`) with `rules step --rpc <url> --instance <address> [--parts <parts-file>] [--pools <address>] --send --key-file <key-file>`. `readParts` and `step` pay the sender from the step fund (`STEPS.md`, section 9).
4. Once the instance reaches phase `Final`, send `forward` on a parent pool with `rules forward --rpc <url> --instance <address> --pools <address> --pool <id> --send --key-file <key-file>` (paid from that pool's forward fund), and pay a staker with `rules claim`.
5. Deposit into or withdraw unspent shares from a step fund or a forward fund with `rules fund` and `rules withdraw`.

## The binary `rules`

### Commands that read files only

These commands use no network. A `<form>` input is either one or more BendTT files (`.bendtt`, read as one book in the order given) with `--entry <name>`, or one JSON form file written by `rules encode`.

| Command | What it does |
| --- | --- |
| `rules encode <books> --entry <name> [--out <file>]` | Encodes the definition `<name>` and every definition that it names into groups (`FORMAT.md`, section 10). Writes the form file containing each group's bytes, group hash, keys and member names. |
| `rules key <form> [--entry <name>]... [--store <address>] [--json]` | Prints the key of each member of each group, the hash of each group's creation code, and, with `--store`, the code address of each group at a store deployed at that address. With BendTT files, pass `--entry` once per entry. |
| `rules check <form> [--code-cap <bytes>]` | Runs the store checks on each group in order, and treats the earlier groups of the form that pass the checks as stored. Prints the refusal code and position of any refused group. With `--code-cap`, prints a warning when a group's code exceeds the cap (`FORMAT.md`, section 12.3). |
| `rules typecheck <form>` | Runs Bend's type check on each group in order. |
| `rules show <form>` | Prints each group in BendTT syntax. |
| `rules eval <form> --argument <n> --cell <label> --end <label> --record <label> --zero <label> --succ <label> [--parts <file>] [--steps <n> \| --steps all]` | Runs the reference evaluator on the entry and prints the status, the result label hash and the step count. With `--steps <n>`, stops after that number of steps, and the status is `Running` when the run is not finished. With `--steps all`, runs to the end. `--parts` accepts a text file with one part per line: three labels separated by white space (for example, spaces or tabs), in the order kind, qualifier, verdict. The command ignores white space at the start and at the end of a line. A label is either `0x` followed by 64 hex digits (a label hash), or the text of the label. To pass a label that contains white space, use its label hash. The command ignores empty lines and lines that start with `#`. This file is not the JSON parts file of `rules parts`. |

### Commands that use a chain

Each command in this table requires `--rpc <url>`, except `rules address`, which uses a node only when `--rpc` is given. There is no default node. The binary never prints the full URL, because a URL can contain an access key.

| Command | What it does |
| --- | --- |
| `rules store <form> --store <address> [--code-cap <bytes>]` | Runs the store checks, then stores each group that the store does not hold, in order. With `--code-cap`, prints a warning when a group's code exceeds the cap, as `rules check` does. |
| `rules check <form> --store <address>` | Runs the store checks, and treats as stored the keys that the store holds and the earlier groups of the form that pass the checks. |
| `rules typecheck`, `rules show`, `rules eval` with `--store <address> --key <key>` | Reads the stored definitions of `<key>` from the store instead of from local files. |
| `rules eval --instance <address> --steps <n>` | Runs the reference evaluator on an instance's inputs: its entry key, argument, run labels and recorded parts. Runs at most the instance's current step count plus `<n>` steps, or runs to the end with `--steps all`. Because a run can have a very large number of steps, `--steps` is required. |
| `rules parts --instance <address> [--out <file>] [--no-pools]` | Reads published parts from `PartPublished` events and writes a parts file. Requests the whole block range first and halves the range whenever the node refuses it. `--window <blocks>` sets the initial request range, and `--from-block` and `--to-block` set the range bounds. For a copy of the tally judge (`--tally-factory`), the command reads the `PartsPublished` events of the copy, and each part of the file also has `kindPlace` and `qualifierPlace`, the places of the packed part; its `kind` or `qualifier` is `null` where no word gives the place (`STEPS.md`, section 13.12). `rules step --parts` packs such a part with its two places. |
| `rules eval --instance`, `rules status`, `rules step`, `rules fund`, `rules withdraw`, and `rules settle` and `rules forward` with a copy, with `--from-block <n>`, `--to-block <n>`, `--window <blocks>` | Sets the block range and initial request window of the logs that the command reads, as in `rules parts`. |
| `rules step`, `rules status`, `rules forward`, `rules fund`, `rules withdraw`, `rules parts` and `rules eval --instance` with `--tally-factory <address>`; `rules settle`, which requires it | When the address of `--instance` is a copy of that tally factory (the CREATE2 address of its argument bytes, or a `Created` event of the factory in the block range), the command reads it as a copy of the tally judge, with the checks of `STEPS.md` section 13.11, and does for the copy what it does for a `BundleJudgeV3` (`STEPS.md`, section 13.12). `rules withdraw` makes checks 1 to 4 only. Before a send of `settle` or `step`, the command also checks that the code of the evaluator is not an EIP-7702 delegation designator. `rules step`, `rules status`, `rules forward`, `rules fund`, `rules parts`, `rules eval` and `rules settle` compute the address of the copy's rule set from the rule set's code, and state the number of bytes of that code against the cap that `--code-cap <bytes>` gives, or only the number of bytes without `--code-cap`; they read no cap from the chain, and the statement is not a refusal (`STEPS.md`, section 13.3). `rules parts` states it on the standard error, so that its standard output holds only the parts file. `rules withdraw` reads no rule set, and it states nothing with `--code-cap`. In the phase `None` before `begin` has run, `rules status`, `rules fund` (into the step fund) and `rules step` also state `w_max` and `F_1` of the first step call from the copy's gas table, with the line that `F_1` is not a bound because the command has no figures measured on the rule set, and a line when `F_1` is more than the gas cap; they refuse nothing because of `F_1` (`STEPS.md`, section 13.11). When `begin` has not run and a step of one step does not fit under the gas cap, `rules step` estimates `step(0)` and sends it as the first step call when it fits, or stops with the lines of `STEPS.md` section 13.12 and sends nothing. Before it sends `step` or `settle` on a copy, `rules step` (and `rules settle` before it sends `settle`) prints the estimate of the call's gas, the units of the call, the gas those units pay at the copy's gas table, the payment from the step fund (and, on `settle`, from the forward fund of each named parent pool, or that the balance of that forward fund is not read), and each cause that applies when those units pay for less gas than the estimate (`STEPS.md`, section 13.12); no payment line stops the send. Without the flag, or when the address is not a copy of that factory, the command reads the address as a `BundleJudgeV3`. The flag has no default. |
| `rules status --instance <address> [--funder <address>] [--forward <pools>:<id>]... [--parts <file>] [--no-pools]` | Reads every value at one block. Prints the instance's phase, its progress, the three payment rates and the step fund balance: all tokens in the step fund, from which the instance pays senders. With `--forward <pools>:<id>`, also prints the balance of that forward fund; pass `--forward` once per pool. With `--funder`, also prints the amount that `withdraw` returns to that funder now from the step fund and from each forward fund listed with `--forward`. That amount can decrease while the funder sends no transaction, because payments to senders draw from the oldest balance first (`STEPS.md`, section 9). |
| `rules parts`, `rules status` | At the block that the command reads, reads the pool named by each known part, with one `pool(id)` call per distinct pool. On each part, prints whether the pool is opened (its `judge` is not the zero address), its `judge`, and whether its `content` equals the part's `claim` (`STEPS.md`, section 7.2). When a part's pool is not opened, has the instance as its `judge`, or has a `content` that does not equal the part's `claim`, that part's line also prints the outcome of `readParts` at that part. When one or more lines print such an outcome, one additional line follows the part lines. It states that only the `judge` of a pool can call `rule` on that pool, and that when an unopened pool id is opened, `pool(id)` returns its `judge` and `content` and its `PoolOpened` event records them. It also states that until then, nothing shows which `judge` will decide that part. The command only prints these lines, and does not stop because of them. `rules parts` writes them to standard error so that standard output holds only the parts file. `rules status` prints them on a `Stepped` instance, using the published parts in the block range or the complete list from `--parts`. With `--no-pools`, neither command reads parts or pools to print these lines. |
| `rules step --instance <address> [--parts <file>]` | Finds the next step that is due (`publishParts`, `readParts` or `step`) and simulates it. On `readParts` and `step`, it also prints the payment from the step fund (`STEPS.md`, section 11). With `--pools <address>`, on a `Final` instance, it also prints each parent pool of the instance on that Pools contract in the block range, whether its forward window is open or closed, and the payment of a `forward` on that pool. |
| `rules parts`, `rules status`, `rules step`, `rules eval --instance`, `rules forward`, `rules fund` | Reads the instance at one block and verifies it before continuing: code exists at its address, and its `configHash` equals the hash of `config()`. On a `Stepped` instance, code also exists at its form evaluator and the `keccak256` of that code equals `formEvaluatorCodeHash`. When any check fails, the command stops with an error and runs and sends nothing. |
| The same commands with `--form-evaluator <address>` | Also checks that a `Stepped` instance names `<address>` as its form evaluator. When they differ, the command stops with an error and runs and sends nothing. |
| The same commands with `--factory <address>` | Also calls the factory's `addressOf(config())`. When the returned address differs from the instance, the command stops with an error and runs and sends nothing. Without `--factory`, the command does not verify the instance against a factory, and `rules status` prints a line noting this. |
| `rules forward --instance <address> --pools <address> --pool <id>` | Sends `forward` on one parent pool. |
| `rules claim --pools <address> --pool <id> --staker <address>` | Sends `claim`, which pays the staker the amount that `claimable` returns given that pool and staker. |
| `rules fund --instance <address> --amount <n> [--pools <address> --pool <id>]` | Deposits into the step fund, or with `--pools` and `--pool` into the forward fund of that pool. Sends `approve` first when the token allowance is less than `--amount`. Without `--send`, when `approve` is due, the command simulates only `approve`, and does not simulate the deposit. Payments to senders draw from the oldest balance first (`STEPS.md`, section 9). When the funder's earlier share is in a closed epoch, or in the epoch that the deposit closes, the deposit moves that share into the epoch of the deposit. The instance transfers no tokens to the funder's wallet and emits no `Withdrawn` event, and the balance of the fund increases by exactly `--amount`. When the funder already has a share, the command prints that share before the deposit. To withdraw the earlier share to the funder's wallet, run `rules withdraw` before the deposit. |
| `rules withdraw --instance <address> [--pools <address> --pool <id>]` | Returns the sender's unspent share of the step fund, or with `--pools` and `--pool` of a forward fund. Without `--tally-factory`, or when the address is not a copy of that factory, the command does not run the instance checks that `rules fund` runs; for a copy, it makes checks 1 to 4 of `STEPS.md` section 13.11. The share can decrease while the funder sends no transaction, because payments to senders draw from the oldest balance first (`STEPS.md`, section 9). |
| `rules address <config> --factory <address> [--creation-code <file> --token <address> --fee-ppm <n> --fee-recipient <address>] [--rpc <url>]` | Computes the address of the instance of a configuration (`STEPS.md`, section 3.3). The command requires `--creation-code` with its three options, or `--rpc`, or both. With `--creation-code`, `--token`, `--fee-ppm` and `--fee-recipient`, it computes the address from the creation code. With `--rpc`, it calls the factory's `addressOf` and prints whether code exists at that address. With both, it prints both addresses, and stops with an error when they are not equal. |

### Sending transactions

Every command that sends a transaction simulates it first and prints the result. It sends the transaction only when both `--send` and `--key-file <file>` are given. The key file contains one private key as 64 hex digits, with or without `0x`. The binary reads the key once and never prints it. Without `--key-file`, `--from <address>` sets the sender address used in the simulation. `rules fund` and `rules withdraw` require `--key-file`, or `--from` when simulating.

The binary signs an EIP-1559 transaction using the chain id returned by the node. The maximum fee per gas is the node's gas price unless `--max-fee-per-gas` sets another value. Without `--gas-limit` and `--gas-headroom`, the gas limit is the node's estimate. With `--gas-headroom <h>`, the gas limit is the estimate plus `h`. With `--gas-limit <l>`, the gas limit is `l`. Neither option has a default value, and a command accepts at most one of them. The wallet balance must be at least the gas limit times the maximum fee per gas.

`rules step` sizes each transaction (`publishParts`, `readParts` or `step`) to an estimate of at most the latest block's gas limit, as read from the chain. With `--gas-headroom <h>`, the cap is that block gas limit minus `h`. With `--gas-limit <l>`, the cap is `l` when `l` is less than the block gas limit. When the estimate of a size exceeds the cap, when the node returns a call failure, or when the node returns another error, `rules step` requests an estimate of a smaller size, down to one part or one step (`STEPS.md`, section 11). When the node returns the error "no such method", or when the request receives no JSON-RPC answer, the command stops with an error. When the node returns an error for the estimate of a size and a smaller size fits, the command writes the smallest size that the node refused and the node's message to standard error. When the node returns an error for the estimate of the smallest size, the command stops with an error that includes the node's message. When the node returns an error for the estimate of a larger size, and the smallest size does not fit because the call fails or the estimate exceeds the cap, the error also includes the smallest size that the node refused and the node's message. This case occurs only for `publishParts` and `readParts`, because the search for `step` starts at one step and stops when one step does not fit. Immediately before `rules step` simulates or sends `step`, it reads a new latest block and reads `progress()` at that block, with or without `--send`. When another sender's transaction moved the run, `rules step` reads the instance again at that block, calculates the cap again from the gas limit of that block, and re-sizes and re-estimates the step from the new state. When the phase is no longer `None` or the run is no longer `Running`, it sends nothing. A step mined after another sender's step executes later steps of the run, which can cost more gas than the estimate; the transaction can then consume its entire gas limit and revert. A reverted transaction changes nothing on the chain, so sending the step again is safe. On a mined revert, the binary prints whether the transaction used all of its gas limit. When the transaction did not use all of its gas limit, the binary also prints the result of a new simulation of the call.

`rules store` compares the keys returned by the simulation of `store` with the keys computed locally before sending each transaction. When they differ, it sends nothing. When the simulation of `store` reverts with no revert data, `rules store` prints three byte lengths: the group, its stored code (group plus 1 byte), and its creation code (group plus 15 bytes, `FORMAT.md`, section 12.4). A chain's cap on runtime code or on creation code, or insufficient gas, can cause this revert (`FORMAT.md`, section 12.3). With `--code-cap <bytes>`, the error also states whether the stored code exceeds that cap.

## Compare the code at an address with this build

`bash scripts/creation.sh --check` builds the contracts in `contracts/` with `forge` and compares the output with `contracts/creation/FormStore.hex`, `contracts/creation/FormEvaluator.hex` and `vectors/creation.json`. When all three files match, it prints `CREATION unchanged`. The build produces identical bytes in any directory. It uses the compiler version and settings in `contracts/foundry.toml`, which `vectors/creation.json` also records.

To compare a contract on a chain with these files:

1. Find the transaction that deployed the contract, and read its input data from a node, for example with `cast tx <transaction hash> input --rpc-url <node URL>`.
2. On `FormStore`, the input data equals the hex text in `contracts/creation/FormStore.hex`.
3. On `FormEvaluator`, the input data equals the hex text in `contracts/creation/FormEvaluator.hex`, followed by one 32-byte word holding the address of the form store, left-padded with zeros.

When a factory deployed the contract with CREATE2, the transaction input data is the call to the factory. In that case, compute the contract address from the creation code: the address is the last 20 bytes of `keccak256(0xff ‖ factory address ‖ salt ‖ keccak256(creation code ‖ constructor arguments))`. `FormStore` has no constructor argument, so `keccak256(creation code)` equals its `keccak256` value in `vectors/creation.json`.

The code at the address (`cast code <address> --rpc-url <node URL>`) is the runtime code. On `FormStore`, it equals `forge inspect FormStore deployedBytecode`. The runtime code of `FormEvaluator` holds the address of the form store at the positions of an immutable value, so compare `FormEvaluator` by its creation code as described above.

## The JavaScript module

`js/darwin-rules.mjs` loads `js/darwin-rules.wasm` and exposes the functions `encode`, `key`, `check`, `typecheck`, `show` and `evaluate`, and the tally functions `tallyPack`, `tallyHead`, `tallyDecode`, `tallyPresent`, `tallyEncode`, `tallyMemoKey`, `tallyPlan`, `tallyWordsMax` and `tallyFirstStepGas` (below). It runs in Node and in a browser:

```js
import { load } from "./darwin-rules.mjs";
const rules = await load(wasmBytes);
const form = rules.encode(bookText, "Main");
```

`rules.evaluate` accepts an object as its first argument, with these members:

- `entryKey`: the entry key, as a `Uint8Array` or a hex string.
- `argument`: a number from `0` to `2^256 - 1`, as a `BigInt`, a `Number` that is an integer, or a string that `BigInt` accepts.
- `labels`: an object with the members `cell`, `end`, `record`, `zero` and `succ`, each a label.
- `parts`: optional, and empty when not given. It is a list of parts, each a list of three labels in the order kind, qualifier, verdict.
- `groups`: the groups of the form, as `Uint8Array` values or hex strings. The module stores them with the store checks, in the order given.

A label is a string: `0x` followed by 64 hex digits is a label hash, and any other string is the text of the label.

`rules.evaluate` accepts an optional second argument, `maxSteps`: the maximum number of steps to run. It has no default value. Without `maxSteps`, the machine runs until the run finishes and returns `{ status, result, steps }`. `maxSteps` accepts a `BigInt`, a string of decimal digits, or a `Number` that is a safe integer, from `0` to `2^64 - 1`. With `0`, the machine executes no step. With `maxSteps`, the machine executes at most that number of steps and the returned object also includes `stepsDecimal`: the step count as a string of decimal digits, which stays exact above `2^53`. When the run does not finish within `maxSteps` steps, `status` is `"Running"`, `result` is `null` and `steps` is the number of steps executed. In the binary input to the WebAssembly function, `maxSteps` is encoded as an empty field followed by 8 big-endian bytes after the groups.

The tally functions call the exports `rules_tally_*` of the WebAssembly build, backed by the crate `tally`. Bytes are `Uint8Array` values or hex strings. Each function returns the parsed JSON of its export, and throws the export's message when the export refuses its input:

- `tallyPack(parts, idWidth, kindWidth, qualifierWidth)` packs the parts of a copy (`STEPS.md`, section 13.6) and returns `{ packed, partLen }`. Each part is `{ pools, id, claim, k, q }`: the Pools contract (20 bytes), the pool id (a number from `0` to `2^256 - 1`, or a `Uint8Array` of 32 bytes), the claim word (32 bytes), and the kind place and the qualifier place (each from `0` to `2^32 - 1`). Each width is a number from `0` to `255`; the export accepts an id width from 1 to 32 and a place width from 1 to 4.
- `tallyHead(packed, partLen)` returns `{ partsHead, chain }`: the head of the hash chain of the packed parts and each hash of the chain.
- `tallyDecode(group, key)` decodes the group of a declaration (`FORMAT.md`, section 16) under its 32-byte key. It returns the fields of the declaration with `accepted` true, or `accepted` false with the refusal `code`.
- `tallyPresent(ruleSetCode, argument, counts)` returns `{ places, labels }`, the presented list of `FORMAT.md` section 17, from the code of a rule set, the argument (a number from `0` to `2^256 - 1`) and the counters (each a number from `0` to `2^64 - 1`).
- `tallyEncode(ruleSetCode, argument, counts)` returns `{ places, labels }`, the binary-count encoding of `FORMAT.md` section 18, from the same inputs.
- `tallyMemoKey({ evaluator, codeHash, entryKey, argument, labels, entries })` returns `{ key }`, the memo key of a run (`STEPS.md`, section 13.4). `evaluator` is 20 bytes; `codeHash`, `entryKey` and each member `cell`, `end`, `record`, `zero` and `succ` of `labels` are 32-byte hashes; each entry is a list of three 32-byte label hashes in the order kind, qualifier, verdict.
- `tallyPlan(n, classWords, gasTable, gasLimit, measured)` returns the call plan of a copy (`STEPS.md`, section 13.10, "The thresholds that a tool sets"): `{ readCalls, partsPerCall, readCallMinParts, stepsPerCallMax, stepCallMinSteps }`, each a string of decimal digits. It refuses no figure and no gas limit. `n`, `classWords` and `gasLimit` are numbers from `0` to `2^64 - 1`, and `gasTable` is the 136 bytes of the gas table in the argument bytes of a copy. `measured` is optional: `{ readParts, steps }`. `readParts` is the number of parts of the largest read call that fitted under the gas limit of a transaction at the measurement of the rule set (`STEPS.md`, section 13.12). `steps` is the number of steps of the largest step call that fitted at every measured place of a run of the rule set (`STEPS.md`, section 13.10). Each is a number from `0` to `2^64 - 1`, or left out.
- `tallyWordsMax(ruleSetCode, argument, parts)` returns `{ readingClasses, wMax }`, `C_r` and `w_max` of `STEPS.md` section 13.11, each a string of decimal digits. Without `argument`, `wMax` is the rule set's `w_max`. With `argument` (a number from `0` to `2^256 - 1`), it is the `w_max` of a copy with that argument, and `parts` (a number from `0` to `2^64 - 1`) is the number of the copy's parts when the caller has the parts.
- `tallyFirstStepGas(gasTable, w, checkedEntries)` returns `{ f1 }`, `F_1` of `STEPS.md` section 13.10 as a string of decimal digits, from the 136 bytes of the gas table, `w` (a number from `0` to `2^128 - 1`) and `m'` (`checkedEntries`, a number from `0` to `2^64 - 1`).

A place, a width, a counter, `partLen`, `n`, `classWords`, `gasLimit`, `parts`, `w` and `checkedEntries` accept a `BigInt`, a string of decimal digits, or a `Number` that is a safe integer. An argument and a pool id accept what the `argument` of `rules.evaluate` accepts. A value outside its range stops the function with an error before the export runs.

`js/darwin-rules.test.mjs` compares each tally function with its export on the vectors of the tests of `crates/wasm`. Run it with `node --test js/` after `scripts/wasm.sh` copies `darwin-rules.wasm` to `js/`.

## Licence

Apache-2.0. Refer to `LICENSE` and `NOTICE`.
