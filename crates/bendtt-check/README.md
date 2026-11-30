# bendtt-check

A plain Rust port of the checker of BendTT, the core type theory of Bend 2.

## What it follows

- Bend 2.0.39: commit `a3efe8a3801f423827424227172eed9802c5e6cb` (tag `v2.0.39`).
- `bend2/bendtt.lean` as committed in that tag, with LF line endings: SHA-256 `d7268ff461de974bd4cd875d9766c71c62ee6b2e6411b9bab84839870db68a80`. The port follows lines 67 to 1483 of that file, with one Rust function for each Lean definition. `src/lib.rs` tells how the port follows the Lean text.
- The parser's byte rules come from Lean 4.34.0. `FACTS.md` records each rule with its source and the run that confirms it. The scripts in `facts/` record them again.

## What it does

`bendtt-rs <file.bendtt>` has the command line of the Bend kernel binary and prints the same standard output with the same exit code: `ALL PROOFS CHECK` (0), `SOME PROOFS FAIL` and the kernel's message (1), or the usage line (2). The library gives the same through `run_main`, `parse_book` and `check_book`.

The port has no limit of its own on depth or memory. It refuses a book only where the Lean kernel refuses it. Bend's step budget, `FUEL` (400,000,000, bendtt.lean:157), bounds each evaluation, conversion and check, as in the kernel. The recursive functions use the native stack, as the Lean binary does, so `bendtt-rs` runs the checker on a thread with the Lean binary's stack size, 4 GiB (`LEAN_STACK_SIZE_KB=4194304`, bendtt.lean:155-156). A program that calls the library on very deep terms does the same.

Every function that can recurse or allocate takes a `Meter`. The meter counts the depth of recursion and the allocations of a run. These counts are measurements only.

## Tests

`cargo test -p bendtt-check` runs the unit tests. The texts in `tests/texts/` are generic. Beside each text are the kernel binary's standard output (`.lean-out`) and exit code (`.lean-exit`), recorded by `facts/lean-texts.sh`; the tests compare the port with them.

Every text file has LF line endings, and `.bendtt` files are kept byte-exact (see `.gitattributes` at the repository's root).

## Features

The feature `std` (on by default) gives the binary and the native runner. Without it the crate is `no_std` with `alloc`.
