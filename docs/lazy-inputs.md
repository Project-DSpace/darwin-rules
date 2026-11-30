# Lazy inputs: why the two input values can be used as data

This document gives the argument for the lazy number and the lazy list of `MACHINE.md`. It shows two things:

1. Each lazy value behaves in the machine as the term it stands for. So the theorem `halts` covers a run that uses lazy values.
2. A quantity-2 binder may accept a lazy value as data without opening it, because the term it stands for is `Data`.

The terms are those of BendTT, the kernel of Bend 2.0.39, in the file `bend2/bendtt.lean` of the Bend repository. Line numbers refer to that file. Section 7 lists the parts of the argument that the Lean file does not prove.

## 1. Words used in this document

- A **lazy value** is a lazy number or a lazy list (`MACHINE.md`, section 4.2). A lazy number holds one unsigned 256-bit number `m`. A lazy list holds one index `i`, from 0 to the number of parts `n`.
- The **expansion** of a lazy value is the pair value of `MACHINE.md`, section 7. It holds labels, pairs and at most one other lazy value.
- `z`, `s`, `c`, `d` and `r` are the run labels `zero`, `succ`, `cell`, `end` and `record`. `()` is the label whose label hash is U. For part `j`, `x_j`, `y_j` and `w_j` are its three labels.
- `Data` is the predicate of lines 1624 to 1627:

  ```
  inductive Data : Term → Prop
    | lab : Data (Lab k)
    | rfl : Data Rfl
    | tup : (q.live = true → Data a) → Data b → Data (Tup q a b)
  ```

## 2. The term that a lazy value stands for

Write `T(v)` for the term that a lazy value `v` stands for. It is defined by these equations, which follow the expansions of `MACHINE.md`, section 7:

```
T(number 0)        = Tup Q1 (Lab z) (Lab ())
T(number m+1)      = Tup Q1 (Lab s) (Tup Q1 T(number m) (Lab ()))
T(list n)          = Tup Q1 (Lab d) (Lab ())
T(list j), j < n   = Tup Q1 (Lab c) (Tup Q1 P_j (Tup Q1 T(list j+1) (Lab ())))

P_j  = Tup Q1 (Lab r) (Tup Q1 F(x_j) (Tup Q1 F(y_j) (Tup Q1 F(w_j) (Lab ()))))
F(x) = Tup Q1 (Lab x) (Lab ())
```

The equations for a number go down from `m` to 0, and the equations for a list go up from `j` to `n`. So each `T(v)` is a finite term. It has only `Tup` nodes at quantity `Q1` and `Lab` nodes.

These are the terms that Bend writes for its natural numbers and lists. Bend's `Nat` is `Σx0 : <Zero, Succ> -> (Nat.arms x0)`, whose arms are `<()>` for `Zero` and `Σx0 : Nat -> <()>` for `Succ`. So the number `m + 1` is `(.Succ, (m, ()))`. Bend's `List` has the arms `<()>` for `Nil` and `Σhead -> Σtail -> <()>` for `Con`, so a list cell is `(.Con, (head, (tail, ())))`. BendTT text writes a pair `(a, b)` as `Tup Q1 a b` and `()` as `Lab "()"` (lines 667 to 672, 776 to 784 and 795 to 805).

## 3. Each term is closed, live, a value and `Data`

Let `v` be a lazy value. Then:

- **`T(v)` is closed.** It has no `Var` node, so `Term.sub σ (T(v)) = T(v)` for every substitution `σ` (lines 310 to 362). This is `Term.Closed` (lines 1502 to 1503).
- **`T(v)` passes the live check.** `Term.live` gives true on a `Lab` node, and on a `Tup` node when it gives true on its two fields (lines 1399 to 1402 and 1416). `T(v)` has only these nodes and no reference, so `Term.live g true (T(v)) = true` for every guard `g`.
- **`T(v)` is a `Value`.** By the rules `Value.lab` and `Value.tup` (lines 1657 and 1664), by induction on the equations of section 2.
- **`T(v)` is `Data`.** By the rules `Data.lab` and `Data.tup` (lines 1625 and 1627), by induction on the equations of section 2. Each `Tup` is at `Q1`, which is live, so `Data.tup` requires `Data` of both fields. The fields are labels, the pairs `F(x)` and `P_j`, or `T` of a smaller lazy value.

## 4. Each lazy value behaves as its term

The machine stores a lazy value in place of the term it stands for. This section shows that each row of `MACHINE.md` that reads a lazy value does what it would do on a pair value whose term is `T(v)`. So a run with lazy values does the same steps, and gives the same status and result, as the same run with the full terms made as pair values.

The expansion of `v` is a pair value whose term is `T(v)`: compare `MACHINE.md`, section 7, with section 2 of this document. A row can read a value in one of these ways:

| Where the row reads the value | What it does with a lazy value | What it would do with the full pair value |
| --- | --- | --- |
| Reading the data flag (rows W1, A1, R5 and R6) | It reads the data flag, which is true. | It reads the data flag, which is true, since `T(v)` is `Data` (section 3) and the data flag of a pair is `Data` of its term (`MACHINE.md`, section 4.3). |
| A pair match (rows W2 and A2) | It uses the expansion. The quantity is `Q1`. The first field is a label value. The second field is `label(U)` or a pair value. The term of each field is the corresponding field of `T(v)`. | It uses the same quantity and fields. |
| A label match (rows W3 and A3) | Stuck, since a lazy value is not a label. | Stuck, since a pair is not a label. |
| The function of an application (case A5) | Stuck. | Stuck. |
| The value of a `Rwt` (row R7) | Stuck, since it is not a proof. | Stuck. |
| A part of a `Min` (row R9) | Stuck, since it is not a label. | Stuck. |
| The end of a run (row R0) | It uses the expansion. | It uses the same pair. |
| A slot of an environment, a frame, or a dead pair field (row R5 at `Q0`) | It keeps the value. No row reads its parts. | It keeps the value. |

The steps are equal row by row, because a row that opens a lazy value does it in the same step, and makes no extra step. The second field of an expansion is `label(U)` or a pair value. That pair value holds the next lazy value: for a lazy number, as its first field; for a lazy list, as the first field of its second field. A later row that reads that lazy value does what the table above describes.

So the term of each state with lazy values (`MACHINE.md`, section 12.1) is the term of the state with full pair values. The argument of `MACHINE.md`, section 12, which is about these terms, holds for a run with lazy values.

## 5. Why `halts` covers a run with lazy values

`Claim.halts` (lines 1732 to 1734) requires three facts about the term `t` where a run starts:

```
∀ bk t, Book.Live bk → Term.Closed t → Term.Live bk t →
  Acc (fun u t => Eval bk t u) t
```

The term of the initial state of a run is

```
t = App Q1 (App Q1 (Ref entry) T(number argument)) T(list 0)
```

- `Book.Live bk`, for the book of the stored definitions, is the argument of `docs/live-order.md`.
- `Term.Closed t`: `Ref entry` has no variable, and the two terms `T(...)` are closed (section 3).
- `Term.Live bk t` is `Term.live ⟨bk, bk.length, [], [], []⟩ true t` (lines 1617 to 1618). For the outer `App`, `Term.called` reads the head `Ref entry` and its index `j` in the book; `j < bk.length` since the entry is in the book (lines 1373 to 1379 and 1383 to 1387). The inner `App` and `Ref entry` are not at the top, so `Term.live` gives true on them (lines 1384 and 1388). The two arguments are at `Q1`, so `Term.live` reads them, and it gives true on them (section 3).

The size of `T(number argument)` grows with the argument, and the size of `T(list 0)` grows with `n`. `halts` holds for terms of every size, so this does not change the argument. The machine never makes these terms. It keeps one lazy value in place of each, and section 4 shows that the steps are the same.

## 6. Why a quantity-2 binder may accept a lazy value as data

`Eval` requires `Data` at a quantity-2 binder: `(p = Q2 → Data x)` in `Walk.lam` (line 1634) and in `beta` (line 1683), and `(q = Q2 → Data v)` in `unlet` (line 1693). The machine accepts a lazy value there in one step, without opening it. This is sound because `T(v)` is `Data` (section 3). So the premise of each of these rules holds for the term that the machine stands for.

The proof of `halts` uses this premise in two places:

- In `tp` (lines 3825 to 3886), the lemma about the walk of a definition's case tree, in its case for `Walk.lam` (the use is at line 3840). This is where a binder of a stored definition's case tree receives an argument. A run starts with the walk of the entry's body, with the two lazy values as its arguments (`MACHINE.md`, section 5.4), so this is the place where the lazy inputs reach the binders of the entry's case tree.
- In `inst_ok` (lines 3896 to 3909, the use is at line 3907), for the rules `beta` and `unlet`.

In both places, a quantity-2 binder can use its variable more than once (`allows_two`, line 3780), and `data_labels` (lines 3755 to 3756) shows that a `Data` value has no labels in the measure. So the copies of the argument add no label, and the measure still goes down. The paper says the same: "When a quantity-2 lambda fires, its argument is a #Da value, which holds no labels" (paper `bend2/docs/BendTT/main.typ`, lines 910 to 911). A lazy value stands for a `Data` term, so its copies add no label either.

A quantity-2 binder that receives a lazy number therefore costs the same one step for the number 2 and for the number 2^255. The machine opens a lazy number only when a pair match reads it, and then one level at a time.

## 7. What this argument does not prove

- No Lean proof covers lazy values. The Lean file defines only the 19 kinds of `Term`. The argument above links lazy values to terms of those kinds by the equations of section 2.
- Section 3 is argued by induction on the equations of section 2. The facts are simple, but they are not stated as lemmas in the Lean file.
- Section 4 is argued row by row from `MACHINE.md`. It is as complete as the list of rows. A new row that reads a value must be added to the table of section 4.
- The argument uses the machine's link to `Eval` (`MACHINE.md`, section 12). That link is also argued in words and not proved in Lean (`MACHINE.md`, section 12.6).
- The labels of the parts come from the caller as label hashes. The argument treats two labels as equal when their label hashes are equal. It assumes that no two different labels in a run have the same keccak256.
- The argument assumes that `partLabels(i)` returns the same three label hashes every time it is called for the same index `i` during a run. The machine does not keep expansions and the evaluator does not check that a part source stays constant; a changing part source breaks the link to one fixed term `T(list 0)`.
