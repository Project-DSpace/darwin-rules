# Live order: why the stored definitions make a live book

This document gives the argument that the definitions a store accepts make a live book, in the sense of `Book.Live`, and that the term where a run starts meets the other two conditions of the theorem `halts`. A store checks each group once, when it stores it. It uses the order of storing between groups, and the canonical order of `FORMAT.md` inside a group. This document shows why that check gives what `halts` requires.

The terms are those of BendTT, the kernel of Bend 2.0.39, in the file `bend2/bendtt.lean` of the Bend repository. Line numbers refer to that file. Section 9 lists the parts of the argument that the Lean file does not prove.

## 1. What `halts` requires

`halts` (line 3986) proves `Claim.halts` (lines 1732 to 1734):

```
∀ bk t, Book.Live bk → Term.Closed t → Term.Live bk t →
  Acc (fun u t => Eval bk t u) t
```

`Acc` here means that every sequence of `Eval` steps from `t` is finite. The three conditions are:

- `Book.Live bk` (lines 1612 to 1614): the book is closed (`Book.Closed`, lines 1506 to 1507: the body of each definition is closed), and for each definition `d` of the book with index `i`, `Term.tree ⟨bk, i, [], [], []⟩ [] d.v = true`.
- `Term.Closed t` (lines 1502 to 1503): `Term.sub σ t = t` for every substitution `σ`.
- `Term.Live bk t` (lines 1617 to 1618): `Term.live ⟨bk, bk.length, [], [], []⟩ true t = true`. The term may call any definition of the book.

A **book** (lines 114 to 117) is a list of definitions with a table from names to indexes. `Book.index bk k` is the index of the first definition named `k` (`index_find`, line 2454), and `Book.get bk k` is that definition (`get_find`, line 2451).

## 2. The book of a store

A store holds groups. Each group was stored after every group that it names, since the store refuses a key that is not stored (`FORMAT.md`, section 12.1, check 3). Number the stored groups `G_1`, `G_2`, ... in the order in which they were stored. A group that is stored again is not stored a second time, so each group has one number.

The **book of the store** is the book with these definitions, in this order: the members of `G_1` in position order, then the members of `G_2` in position order, and so on. For each member:

- Its name is a string that stands for its key, one string for each key. The text of the string does not matter, only that different keys have different strings.
- Its type and body are the terms that its nodes encode (`FORMAT.md`, section 4). A tag `0x01` reference is `Ref` of the name of its key. A tag `0x13` reference with position `q` is `Ref` of the name of the key of member `q` of the same group.
- Each label is a string that stands for its label hash, one string for each label hash. The label hashes of `Q0`, `Q1`, `Q2` and `()` stand for the strings `"Q0"`, `"Q1"`, `"Q2"` and `"()"`.
- Its opaque flag is false. The store refuses opaque definitions (`FORMAT.md`, section 12.1, check 2).

The book is `Book.of` this list (lines 476 to 477).

Why strings for labels and names are enough: the rules of `Eval`, `Walk`, `Value` and `Data` (lines 1624 to 1702) and the live check (lines 1256 to 1442) compare labels and names only for equality. The one exception is the rule `meet` with `Term.qmin` (lines 193 to 197 and 1702), which also reads the labels `"Q0"`, `"Q1"` and `"Q2"`. A run reads finitely many labels. So there is a map from the label hashes of a run to strings that keeps equality and sends the four fixed label hashes to their own strings. Any such map gives the same `Eval` steps.

Let `B` be the book of the store at some time, and let `base(G)` be the index in `B` of member 0 of the group `G`. Member `p` of `G` has the index `base(G) + p`. Each name occurs once, so `Book.index B` gives exactly these indexes (`index_find`, line 2454).

## 3. The book is closed

The store refuses a group that has a member whose body has a free variable (`FORMAT.md`, section 12.1, check 4). That check is the kernel's check `Term.ren Nat.succ d.v == d.v` of `Def.check` (line 1452):

- `Term.ren` (lines 219 to 271) goes under one binder at the `f` of `Let`, the `B` of `All`, the `f` of `Lam` and the `B` of `Sig`, and under two binders at the `P` of `Rwt`. Under `d` binders, `Ren.up` applied `d` times to `Nat.succ` keeps each index below `d` and adds 1 to each other index (lines 208 to 210). So `Term.ren Nat.succ v = v` if and only if each `Var i` under `d` binders has `i < d`. This is the check of `FORMAT.md`, section 12.1, check 4.
- `closed_iff` (lines 3192 to 3193) proves `Term.Closed t ↔ Term.ren Nat.succ t = t`.

So the body of each member of `B` is closed, and `Book.Closed B` holds.

## 4. The live check of the store is `Term.tree` in `B`

The store checks each member `p` of a group `G` with `Term.tree ⟨book, p, [], [], []⟩ []` on its body, where `Term.called` finds the index of a callee as follows (`FORMAT.md`, section 12.1, check 7): a tag `0x01` reference has an index less than every member, and a tag `0x13` reference has the index of its position.

In the live check, the guard's book is read in one place only: `Book.index g.book k` in `Term.called` (line 1376). The guard's own index is read in the same place only (line 1377). `Term.uses`, `Term.live`, `Term.tree`, `Guard.next`, `Guard.bind`, `Guard.pat`, `Guard.at`, `Pat.cmp`, `Pat.fields`, `Pat.visit`, `Arg.cmp` and `Arg.descend` read the other fields of the guard and the term, and not the book (lines 496 to 506 and 1256 to 1442).

`Term.called` checks three conditions on a callee `k`, with `j = Book.index g.book k`: whether an index `j` exists, whether `j < g.self`, and whether `j = g.self`. The answers of the store's check and of `B`, with `g.self = base(G) + p`, are the same:

| Callee | Index in `B` | `j < g.self` in `B` | The store's answer | `j = g.self` in `B` | The store's answer |
| --- | --- | --- | --- | --- | --- |
| A tag `0x01` key, a member of an earlier group `G'` | `base(G') + q`, which is less than `base(G)` | true | true | false | false |
| A tag `0x13` position `q` | `base(G) + q` | true if and only if `q < p` | `q < p` | true if and only if `q = p` | `q = p` |

There is always an index: each key of a tag `0x01` node is stored, since the store refuses an unknown key (check 3), and each position of a tag `0x13` node is less than the number of members, since decoding refuses a larger one (`FORMAT.md`, section 6, step 5.4).

So `Term.tree ⟨B, base(G) + p, [], [], []⟩ [] d.v` gives the same answer as the store's check of member `p`. The store accepted the group, so the answer is true.

## 5. Later groups do not change the answer

When a group is stored later, its members go at the end of `B`. The index of each earlier name does not change (`index_find`, line 2454: the index is the position of the first definition with that name, and the new names are different). By section 4, `Term.tree` reads the book only through the indexes of the names in the body. So the answer for each earlier member stays true.

So `Book.Live B` holds for the book of the store at every time. It holds in particular for the book at the time of a run. A run reads only stored groups, and it reads them through the store, which gives for each key the same member as `Book.get B` of its name.

## 6. The term where a run starts

The term of the initial state of a run (`MACHINE.md`, section 5.4) is

```
t = App Q1 (App Q1 (Ref entry) N) L
```

where `N` and `L` are the terms of the lazy number of the argument and of the lazy list from 0 (`docs/lazy-inputs.md`, section 2). The run starts only if the entry key is stored (`MACHINE.md`, section 3), so `entry` is a name of `B`.

- `Term.Closed t`: `N` and `L` are closed (`docs/lazy-inputs.md`, section 3), and `Ref entry` has no variable.
- `Term.Live B t`: the guard is `⟨B, B.length, [], [], []⟩`. For the outer `App` at the top, `Term.called` finds the head `Ref entry` and its index `j`; `j < B.length` (`index_lt`, line 2457), so the call is allowed (lines 1373 to 1379). The inner `App` and `Ref entry` are heads, not at the top, so `Term.live` gives true on them (lines 1384 and 1388). `Term.live` gives true on `N` and `L` (`docs/lazy-inputs.md`, section 3).

So the three conditions of `halts` hold for every run.

## 7. Why the canonical order inside a group

Sections 4 and 5 require only one thing from the order of the members: the store checks member `p` with the index `p`, which is its position. Any order would give a live book, if the store checked each group in that same order. The canonical order of `FORMAT.md`, section 8, does two more things.

**It loses no untied group that passes the live check in some order.** Let a group that is not tied pass the live check in some order `O`. In the canonical order, each member comes after all its callees (`FORMAT.md`, section 8.3). Each reference to another member of the group that `Term.called` reads is a callee in the sense of `FORMAT.md`, section 7.2, because the live positions of `FORMAT.md`, section 7.1, are the positions that `Term.live` and `Term.tree` read. In `Term.called`, the order changes only the answer to `j < g.self` for a callee in the same group that is not the member itself. In the canonical order that answer is true for every callee. The live check is a conjunction of its parts (lines 1382 to 1442), so a true in place of a false cannot make it false. So each member passes in the canonical order if it passes in `O`.

There is one condition. A group whose callees form a cycle passes in no order, since a cycle of calls would require `p1 < p2 < ... < p1`. Kahn's algorithm finds no ready member for such a group (`FORMAT.md`, section 8.3), and the store refuses it.

**It gives each group one encoding.** Each list of members then has one order, so one group hash and one key for each member (`FORMAT.md`, section 9). A store that accepted any order that passes the live check would give one definition many keys.

A store also refuses a group that is "tied": at some step, two or more ready members share the smallest placeholder encoding (`FORMAT.md`, section 8.3). Such a group can be live. The refusal is a limit of the format, and not a part of this argument: it refuses some live groups, and it accepts no group that is not live.

## 8. The store's other checks

- The store does not run Bend's type check. `halts` has no typing hypothesis (paper `bend2/docs/BendTT/main.typ`, lines 887 to 892), so the argument does not require it. A definition that does not pass the type check can make a run stop with no rule that applies (status Stuck), but not run forever.
- The store refuses opaque definitions. The claims section of `bendtt.lean` ignores the opaque flag (line 1497), so `Eval` unfolds an opaque definition (line 1690), but the kernel's evaluator does not (line 889). The refusal removes this difference.
- The store checks the keys and positions in types and in dead positions too. `Book.Live` does not require this, but it makes sure that every reference in a stored group can be read.

## 9. What this argument does not prove

- Section 3: that the check of `FORMAT.md` is `Term.ren Nat.succ v == v` is argued from the code of `Term.ren` and `Ren.up`, not proved in Lean. `closed_iff` is a Lean theorem.
- Section 4: that the live check reads the book only at line 1376 is read from the code of lines 1256 to 1442. It is not a lemma of the Lean file. A change to the kernel can change it, so the argument holds for Bend 2.0.39 only.
- Section 5: that `Term.tree` gives the same answer in a longer book follows from section 4. It is not a lemma of the Lean file.
- Section 7: that the live positions of `FORMAT.md` are the positions that `Term.live` and `Term.tree` read is argued by comparing the two texts, not proved.
- Section 2: the book of the store is a construction for this argument. Nothing builds it. The terms of the members come from the bytes by `FORMAT.md`. That `FORMAT.md` and the kernel's `Term` agree is a property of the format, not a theorem.
- The argument assumes that no two different stored groups have the same group hash (keccak256 of the group), that no two different (group hash, position) pairs have the same member key, and that no two different labels in a run have the same label hash. If any two collided, two names or two labels of the book would be one string, and `Book.index` or a label match could give another answer.
- Check 7 in the store contract (`contracts/src/LiveCheck.sol`) compares two labels by their label hashes (`FormCodec.labelHashAt`), as `FORMAT.md`, section 3, defines. The kernel's `Guard.at` (line 1311) and the check of `crates/form` (`crates/form/src/live.rs`) compare the labels themselves. If two different labels of one group had the same label hash, the contract and `crates/form` could give different answers. The answer of the contract is the answer of `Term.tree` in the book of section 2, where each label is one string for its label hash, so sections 4 and 5 hold for the contract in this case too. The answer of `crates/form`, and the answer of `Term.tree` on the labels as written in the BendTT text, can differ. The argument that the two programs agree, and that check 7 agrees with the kernel's live check on the labels as written, assumes that no two different labels of a group have the same label hash.
- `FORMAT.md`, section 12.2, gives two methods that reduce the work of check 7 (one walk for `Term.uses`, and keeping `Pat.cmp` results for one evaluation of `Term.called`). That each gives the same answer as the kernel's functions is argued in words there, not proved in Lean.
- The argument is about the check that `FORMAT.md` defines. That a program which stores groups (in Rust or in Solidity) does this check exactly is a matter of testing, not of this argument.
- `halts` gives termination but no bound on the number of steps (paper, lines 1128 to 1129).
