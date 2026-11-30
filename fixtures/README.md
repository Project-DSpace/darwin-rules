# Fixtures

Generic BendTT books and cases for the tests of the tools. They hold no definition of any real use: only small types (natural numbers, lists of items, colors, booleans) and functions on them.

## `eval/`

The books and cases of the reference evaluator (`crates/eval`).

- `lib.bendtt`: types and helper definitions. `Nat.arms`, `Nat` and `Nat.double` are the definitions of `FORMAT.md`, sections 13 and 14. Every definition in this file is meant to pass Bend's type check.
- `typed.bendtt`: entries of runs that are meant to pass Bend's type check. Each entry takes the argument `n` and the list of parts `l`, as a run gives them. `Const`, `Empty` and `Arg` are the examples of `MACHINE.md`, section 11.
- `untyped/`: one entry in each file, each meant to fail Bend's type check. Each is accepted by a store, since a store does not run the type check. Two of them, `Loop.self` and `Loop.let`, never end under the kernel's evaluator `Term.wnf`, and the machine's data check stops them with the status Stuck. `Unused` gets another answer from `Term.wnf` than from the machine, as `MACHINE.md` section 12.5 says can occur on a form that does not pass the type check.
- `cases.txt`: the runs, with their inputs, the expected status, result and step count, and the expected answer of `Term.wnf`. The file starts with a description of its fields.

The step counts in `cases.txt` were found by hand, row by row, from `MACHINE.md`. The runs of `Keep`, `IsZero`, `Arg`, `Const` and `Head` with the arguments 2^255 and 2^256 − 1 show that the number of steps does not depend on the size of the argument: a binder of quantity 2 reads one data flag, and a match opens the number one level at a time. The runs of `Empty` and `Head` with 1 and 1,000 parts show the same for the number of parts.
