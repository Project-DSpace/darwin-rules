# Facts scripts

These scripts record the facts of `../FACTS.md` and the Lean kernel's answers that the tests compare with. They read two programs from environment variables:

- `LEAN`: the folder of Lean 4.34.0, with `bin/lean` and the sources in `src/lean`.
- `BENDTT`: the kernel binary that Bend 2.0.39 builds from `bend2/bendtt.lean` (in Bend's cache folder, `~/.bend/bendtt/<hash>/bendtt`). Its generated C, `bendtt.c`, is in the same folder.

| Script | What it records | Run it from |
| --- | --- | --- |
| `facts.sh <output folder>` | facts 1 to 5: the character tests, UTF-8 and the kernel's answers on small texts (with `probe.lean`) | any folder |
| `tailcalls.sh` | fact 6: the jumps of the evaluator and equality in `bendtt.c` | any folder |
| `tailcalls-check.sh` | fact 7: the jumps of the checker and the live check in `bendtt.c` | any folder |
| `lean-texts.sh` | the kernel's standard output and exit code on each text of `../tests/texts/` | the repository's root folder |

Each script prints its results on standard output. The kernel binary runs with `LEAN_STACK_SIZE_KB=4194304`, as Bend runs it.
