# Facts the port rests on

Established on a Linux x86_64 machine, from Lean 4.34.0's sources and by running Lean and the Bend 2.0.39 kernel binary on small texts. The probe is `facts/facts.sh` with `facts/probe.lean`; `facts/README.md` tells how to run it.

- Lean: `Lean (version 4.34.0, x86_64-unknown-linux-gnu, commit 293d5d0c0c3f3dded4688b3ccd6a33939ac5102b, Release)`.
- Kernel: the binary that Bend 2.0.39 builds from the committed `bendtt.lean` (SHA-256 `d7268ff4...0a80`) in its cache folder (`~/.bend/bendtt/<hash>/bendtt`), run with `LEAN_STACK_SIZE_KB=4194304`.

## 1. `Char.isWhitespace` is exactly space, tab, carriage return and line feed

Source, `src/lean/Init/Data/Char/Basic.lean:97-98`:

```lean
@[inline, implicit_reducible] def isWhitespace (c : Char) : Bool :=
  c = ' ' || c = '\t' || c = '\r' || c = '\n'
```

Run: `probe.lean` tested `(Char.ofUInt8 b).isWhitespace` for every byte b and printed `isWhitespace bytes: #[9, 10, 13, 32]`. The kernel binary on `A :` + byte + `*1 = *1` for every byte from 0 to 127 printed `ALL PROOFS CHECK` for exactly `9 10 13 32`. With U+00A0, U+0085, U+2028, U+3000 or U+2000 in that place it printed `parse error: expected a name at '<that character>*1 = *1` and a line feed, then `'`.

So the port's `char_is_whitespace` is the four bytes 9, 10, 13 and 32. Rust's `char::is_whitespace` (which also accepts U+000B, U+000C, U+0085 and U+00A0) and `u8::is_ascii_whitespace` (which accepts form feed) would both be wrong.

## 2. `Char.isAlphanum` is ASCII letters and digits only

Source, `src/lean/Init/Data/Char/Basic.lean`:

- 146-147: `def isAlphanum (c : Char) : Bool := c.isAlpha || c.isDigit`
- 121-122: `def isAlpha (c : Char) : Bool := c.isUpper || c.isLower`
- 105-106: `def isUpper (c : Char) : Bool := c.val ≥ 'A'.val ∧ c.val ≤ 'Z'.val`
- 113-114: `def isLower (c : Char) : Bool := c.val ≥ 'a'.val && c.val ≤ 'z'.val`
- 129-130: `def isDigit (c : Char) : Bool := c.val ≥ '0'.val && c.val ≤ '9'.val`

Run: `probe.lean` printed `isAlphanum bytes:` with 48 to 57, 65 to 90 and 97 to 122, and nothing else. The kernel binary on `A` + byte + `B : *1 = *1` for every byte from 0 to 127 accepted exactly 46 (`.`), 48 to 57, 65 to 90, 95 (`_`) and 97 to 122: the bytes of `Char.is_name` (bendtt.lean:637-638). With `é`, `λ` or `ª` in that place it printed `parse error: expected ':' at '<that character>B : *1 = *1` and a line feed, then `'`.

So a byte of 128 or more is never part of a name.

## 3. `Char.ofUInt8` gives the code point equal to the byte

Source, `src/lean/Init/Data/Char/Basic.lean:88`: `def ofUInt8 (n : UInt8) : Char := ⟨n.toUInt32, ...⟩`. Run: `probe.lean` printed `ofUInt8 is identity on code points: true` for all 256 bytes. So the port reads each byte as the character with that code point (Rust's `char::from(u8)`).

## 4. `IO.FS.readFile` refuses a file that is not valid UTF-8; the kernel then prints nothing on its standard output and exits with 1

Source, `src/lean/Init/System/IO.lean:1229-1233`:

```lean
def readFile (fname : FilePath) : IO String := do
  let data ← readBinFile fname
  match String.fromUTF8? data with
  | some s => return s
  | none => throw <| .userError s!"Tried to read file '{fname}' containing non UTF-8 data."
```

Run: the kernel binary on `# ` + bytes + line feed + `A : *1 = *1` + line feed, for the bytes `FF`, `80`, `C0 80`, `ED A0 80`, `F4 90 80 80`, `E2 88` and `C2`: each time the exit code was 1, the standard output was empty, and the standard error was one line, `uncaught exception: Tried to read file '<path>' containing non UTF-8 data.` The message names the path, so the tests do not compare it; they compare the exit code and the empty standard output.

`String.fromUTF8?` accepted and refused exactly as Rust's `core::str::from_utf8` on every case `probe.lean` tried: the empty text, ASCII, NUL; lone `80`, `FF`, `C2`; `C2 A0`; the overlong forms `C0 80`, `C1 BF`, `E0 80 80`, `E0 9F BF`, `F0 80 80 80`, `F0 8F BF BF`; the surrogates `ED A0 80`, `ED BF BF`; the boundaries `E0 A0 80`, `ED 9F BF`, `EE 80 80`, `F0 90 80 80`, `F4 8F BF BF`; above U+10FFFF `F4 90 80 80`, `F5 80 80 80`, `F8 88 80 80 80`; the truncated `E2 88` and `F0 9F 98`; `∀` (`E2 88 80`); the byte order mark `EF BB BF`; and `C2 41`. The test `utf8_validity_agrees_with_lean_from_utf8` holds the same table. Lean's sources define `String.fromUTF8?` outside the files the probe searched; the run is the evidence here.

The byte order mark is not skipped: on a file that starts with it, the kernel printed `parse error: expected a name at '<BOM>A : *1 = *1` and a line feed, then `'` (the mark's first byte, read as U+00EF, is not a name byte).

## 5. Other answers of the kernel binary, used as test expectations

- `A : *1 = *1`: `ALL PROOFS CHECK`, exit 0.
- The empty file: `ALL PROOFS CHECK`, exit 0.
- `A : *1 = *1 # a final comment with no line feed` (no final line feed): `ALL PROOFS CHECK`, exit 0.
- `A : *1 = ` (truncated): `SOME PROOFS FAIL`, then `parse error: expected a name at ''`, exit 1.
- `opaque : *1 = *1`: `ALL PROOFS CHECK`, exit 0 (a def may be named `opaque`).
- `A : *1 = x3`: `SOME PROOFS FAIL`, then `In A:`, then `unknown def: x3`, exit 1 (a free `x3` is a reference to a def).
- No argument, or two: `usage: bendtt <file.bendtt>`, exit 2.
- A path that does not exist: empty standard output, standard error `uncaught exception: no such file or directory (error code: 2)` and a line `  file: <path>`, exit 1.

Every line of standard output ends with a line feed (`IO.println`).

## 6. In the kernel binary, a self tail call of the evaluator and equality is a jump, and takes no stack

Established by `facts/tailcalls.sh`.

Lean 4.34.0's C emitter writes a call that a function makes to itself in tail position as a jump: `isTailCall` accepts a `let` of a full application of the current function followed by returning that value, and `emitTailCall` assigns the parameters and emits `goto _start;` (`src/lean/Lean/Compiler/LCNF/EmitC.lean`, line 747 for the `goto`).

The kernel binary's generated C is `bendtt.c` beside it (SHA-256 `83c98a7bc1c46a66d920d2905fb4062f9b654499a314df805477198232053d76`). In it:

- `l_Term_wnf` has eight jumps (the self tail calls of the Ann, Let, App, Rwt-on-`Rfl`, Ref and fired-step arms; the C repeats some paths) and calls `l_Term_wnf` only for the Rwt proof and the two sides of a Min, and `l_Term_val`, `l_Term_run` and `l_Term_fire` as ordinary calls.
- `l_Term_run` has three jumps (the App-on-a-variable arm and a fired step) and calls `l_Term_fire` as an ordinary call.
- `l_Term_fire` and `l_Term_val` have no jumps.
- `l_Term_conv` has none; its `List.foldl` is the function `l_List_foldl___at___00Term_conv_spec__0`, which loops by jumps and calls `l_Term_conv` for each pair.
- `l_Term_qge` has four jumps (the second side of a meet, on the left and on the right) and calls itself for the first side.
- `l_Term_fits` has two jumps (the codomains of two ∀s) and calls itself for the domains.

So the Lean binary runs a chain of these steps, up to FUEL long, in one stack frame. The port writes each of these self tail calls as the next round of a loop, so that such a chain takes one stack frame in the port too and does not count as depth (the `eval` and `equal` modules). Every other call between these functions is an ordinary call, in Lean and in the port, and the port's meter counts it.

## 7. In the kernel binary, the checker's and the live check's self tail calls are jumps too, and `&&` and `||` skip their right side

Established by `facts/tailcalls-check.sh` (the probe of fact 6, over the functions of bendtt.lean:1031-1483).

In the generated C (`bendtt.c`, the same file as fact 6):

- `l_Term_check` has eight jumps: the last call of the Let, λ, Σ, pair, pair-match (`Prj`), label-match (`Mat`, its second side), rewrite and elimination rules. Every other call of `l_Term_check` and every call of `l_Term_infer` is an ordinary call. `l_Term_infer` has no jump.
- `l_Term_uses` has three jumps (the `Ann`, `Lam` and `Prj` arms).
- `l_Term_live` jumps for `Ann` and `Prj`, and for the last part of `Lam`, `Tup`, `Mat`, `Rwt` and `Min`, after a test of the earlier part that returns false at once when it fails. Its `App` and `Let` arms compute all their parts with ordinary calls, then combine them.
- `l_Term_tree` jumps for `Lam` (after its use count holds), `Prj`, the second side of `Mat` (after the first holds) and the case-tree `App`.
- `l_Pat_visit` has one jump (the right side of its `||`); `l_Pat_cmp`, `l_Pat_fields` and `l_Pat_ins` have none. `l_Arg_descend` and `l_Book_check__from` loop by jumps.
- `l_Ctx_fit` calls `l_Ctx_zeta` twice, then `l_Term_fits`, then `l_Term_show`, then `l_Ctx_need`: the printed expectation is made whether or not the fit holds. The `Rfl` rule calls `l_Term_conv`, then `l_Term_show`, then `l_Ctx_need`, and the label rules call `l_Term_show` before `l_Res_need`, in the same way.

So the port writes each of these jumps as the next round of a loop (`typing`, `live`), skips the right side of a `&&` or `||` where the binary does, and makes the printed expectations eagerly. These functions are pure, so none of this changes an answer; it fixes which work the port does, and so its depth and allocation counts.
