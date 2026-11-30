# Gas and state harness of the evaluator

This folder holds a harness that runs the form evaluator (`src/FormEvaluator.sol`) on a local anvil node with real transactions. Each call of `run` is a transaction of its own, so a run that is cut into calls reads its saved state back from storage in each transaction, as on a chain. The harness measures the gas of each transaction and checks the saved state after each transaction.

## How to run it

```
scripts/gas-harness.sh <out dir>
scripts/gas-harness.sh <out dir> <cases dir> -- [harness options]
```

With no cases folder, the script builds the `rules` program of `crates/sender` and writes one case file for each line of `fixtures/eval/cases.txt` to `<out dir>/cases`. With a cases folder, it uses the case files in that folder. Cargo, forge, anvil, curl and python3 must be on the PATH.

`cases.py` writes case files. Its command `fixtures` reads a file in the form of `fixtures/eval/cases.txt` and the books it names. Its commands `pick` and `prefix` read a JSON file that holds many cases of one form, and write the cases of the sizes that you give. Each case file holds the groups of a form, the entry key, the argument, the run labels and the parts, and the status, result and step count that the reference evaluator (`rules eval`) gives for the run.

## What it starts

`run.sh` builds `FormStore`, `FormEvaluator` and `test/gas/GasDriver.sol` with forge. For each case file it starts a new anvil node (Cancun, a block gas limit of 4,000,000,000 and a runtime code limit of 98,304 bytes), runs `harness.py` on the case, and stops the node.

## What it sends

`harness.py` deploys the store, the evaluator and the driver. The driver is the owner of the runs and the part source of the runs. For each case, the harness stores the groups, adds the parts to the driver and takes a snapshot of the node. Each mode starts from that snapshot. A mode begins and seals a run, then sends `run` in transactions until the run ends:

- `single`: one step in each transaction.
- `chunk10`, `chunk100`, `chunk1000` (or `chunk` and any number): that number of steps in each transaction.
- `one`: all the steps in one transaction.
- `flushcut`: a cut right after a mid-call flush. The harness first traces calls of the run (with `debug_traceCall`) and counts the nodes and frames that each step adds to the call's memory arena. From these counts it finds the step `k` after which a call that starts at step 0 holds `Arena.LIMIT` bytes. Then it sends a call of `k + 1` steps (the call flushes in the middle after step `k`, does one more step and flushes at its end), a call of one step, and then calls of 1,000 steps.
- `rows`: as `single`, and each transaction is traced to give its gas by cause and the row of `MACHINE.md` section 5.3 that each step does.
- `zero`, `repeat` and `evaluate`: a call of no step; a second run of the same case after the first; and `evaluate` on the same inputs.

## What it compares

After each transaction, the harness walks the saved state of the run with `eth_getStorageAt`: the head words of the run, each frame below the depth, and each node that the mode's reference and the frames reach. For a finished run, the walk reads only the head words, because the reference of a finished run is its result and its frames are not read again. Each node that the walk reaches must read back: its three words must hash to its reference, and no reference in storage can have the memory tag (bit 247). A node that a walk read back is not read again in the next walks of the run. In its place, the harness reads the storage that each transaction changed (`debug_traceTransaction` with the prestate tracer in diff mode), and a change to a word of a node that was read back is an error.

At the end of each mode, the harness walks the saved state again from nothing. The status, the result and the step count of the run must be equal to those of the reference evaluator in the case file, and `evaluate` must give the same answer. A difference stops the harness with an error and a nonzero exit code.

## What it prints

The harness prints a line that starts with `CHECK` for each comparison that passes, and lines that start with `GAS` with the gas of each mode: the number of transactions, the steps, the gas used in total and for each step, and the largest transaction with its steps. The gas is the `gasUsed` of the receipts, and the transactions of `begin` and `seal` are not included. It writes one JSON file of results for each case to `<out dir>/results`. `report.py` prints tables from these files, with the slope for each part between cases of one form at different numbers of parts. `compare.py` compares the one-step transactions of the `rows` mode in two folders of results.
