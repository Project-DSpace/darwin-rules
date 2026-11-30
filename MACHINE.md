# The evaluator machine

This document defines the machine that runs a stored definition on an input. Two programs that follow it, for example one in Rust and one in Solidity, must do the same steps in the same order. So for the same run they must give the same status, the same result and the same number of steps.

The machine follows the evaluation relation `Eval` of BendTT, the kernel of Bend 2.0.39, and not the kernel's evaluator `Term.wnf`. The kernel is the file `bend2/bendtt.lean` in the Bend repository. Line numbers in this document refer to that file in Bend 2.0.39. "The paper" is Bend's paper on BendTT, `bend2/docs/BendTT/main.typ` in the same repository.

`FORMAT.md` defines the stored bytes: nodes, groups, members, keys and labels. This document uses its words. Two more documents give the arguments that this document relies on:

- `docs/live-order.md` tells why the definitions that a store accepts make a live book, as the theorem `halts` requires.
- `docs/lazy-inputs.md` tells why the two input values of section 4.2 can be used as data.

## 1. Words used in this document

- **`Eval`** is the inductive relation of lines 1677 to 1702. `Eval bk t u` means that the term `t` goes to the term `u` in one step of call-by-value evaluation, with the book `bk`. The paper calls it "call-by-value evaluation of live code" (paper, line 787).
- **`halts`** is the theorem of line 3986. It proves `Claim.halts` (lines 1732 to 1734): when the book is live, and the term `t` is closed and passes the live check, every sequence of `Eval` steps from `t` is finite. It has no typing hypothesis (paper, lines 887 to 892).
- A **quantity** is `Q0`, `Q1` or `Q2` (lines 70 to 72). A quantity is **live** when it is not `Q0` (`Quan.live`, lines 162 to 164).
- `fld(r, q)` is `Quan.fld` (lines 173 to 176): `fld(Q0, q) = Q0`, `fld(Q1, q) = q`, `fld(Q2, q) = Q2`.
- A **stored node** is a node of a stored group (`FORMAT.md`, section 4). The machine reads it from the group's bytes. A stored node is identified by its group and its offset. The machine never changes a stored node.
- A **label hash** is the keccak256 of the bytes of a label (`FORMAT.md`, section 3). The machine keeps every label as its label hash, and two labels are equal when their label hashes are equal.
- **U** is the label hash of the label `()`. BendTT text writes `()` for the label `()` (lines 776 to 779), so U is fixed by the syntax and is not a parameter of a run:

  ```
  U   = 861731d50c3880a2ca1994d5ec287b94b2f4bd832a67d3e41c08177bdd5674fe   keccak256("()")
  ```

- **H0**, **H1** and **H2** are the label hashes of the labels `Q0`, `Q1` and `Q2`. The kernel's rule `meet` (line 1702) uses these three labels (`QS`, line 189):

  ```
  H0  = 486ae9bb832dcd7e3f55ca8343cce851e67d0c081c5de35a1fab86f2d63dfea4   keccak256("Q0")
  H1  = b2f912b4047b734180970feaadfa8c61ac3599eda687195d1975ff444e5ccb78   keccak256("Q1")
  H2  = 077c631b4adba29ee04e53952bdf71225db5e5041eae90184f1b231cb45c6f60   keccak256("Q2")
  ```

- A **case tree node** is a stored node of kind `Lam`, `Prj`, `Mat` or `Efq`. This is `Term.takes` (lines 282 to 287).
- The **head** of a stored node `t` is `t` itself if `t` is not an `App` node. If `t` is an `App` node, the head of `t` is the head of its child `f`. This is the first part of `Term.unspine` (lines 277 to 279).
- A **match node** is an `App` node whose child `x` is a `Var` node and whose child `f` has a case tree node as its head. This is `Term.node` (lines 299 to 301) for an `App` node.

## 2. The inputs of a run

A run has these inputs. The entry key, the argument, the run labels and the number of parts do not change during the run. The store can accept more groups during the run. The argument of section 12 assumes that the store does not change or remove a stored key, and that the part labels do not change during the run (section 12.6).

- The **store**: the stored groups. For a key, the store gives the group and the position of the member (the contract call `codeOf`). The machine relies on the store's checks and does not decode or check a group again.
- The **entry key**: the key of the member that the run starts with.
- The **argument**: one unsigned 256-bit number.
- The five **run labels**, each a label hash: `cell`, `end`, `record`, `zero` and `succ`. They are the labels of the list cell, the list end, the part record, zero and successor, in the spelling of the stored definitions. They are the fields of the contract's `RunLabels`.
- The **number of parts** `n`, and for each `i` from 0 to `n − 1` the three label hashes of part `i`, in the order that the contract call `partLabels(i)` gives them. The number of parts is fixed before the first step (the contract call `seal`). The contract does not check that `partLabels(i)` gives the same label hashes at every call; the machine's link to one fixed term assumes that it does (`docs/lazy-inputs.md`, section 7).

The machine does not check that the run labels or the part labels occur in the stored definitions. If they do not, the run can stop with the status Stuck, or give a result label other than the one that the stored definitions give with the correct labels.

## 3. A run starts

To start a run, the machine looks up the entry key in the store.

- If the store does not hold the entry key, the machine makes no state and counts no step. The contract call `begin` reverts with `UnknownKey(entryKey)`. The reference program returns an error.
- Otherwise the machine makes the initial state of section 5.4, with the step count 0 and the status Running. The contract keeps the run in its state Begun until the number of parts is fixed (`seal`), and does no step before that (section 8).

## 4. Values, slots and environments

### 4.1 Values

A **value** is the result of evaluation. Values do not change after they are made. A value can be used in many places, and no step copies a value. A value has one of these kinds:

| Kind | Fields | The term it stands for |
| --- | --- | --- |
| label | a label hash `h` | `Lab k`, where `h` is the label hash of `k` |
| proof | none | `Rfl` |
| pair | a quantity `q`, a slot `a`, a value `b`, a data flag `d` | `Tup q a b` |
| closure | a stored node `t` of kind `Lam`, `Prj`, `Mat`, `Efq`, `Typ`, `All`, `Sig`, `Enu` or `Eql`, and an environment `e` | `t`, with each variable replaced by its entry in `e` |
| waiting call | a case tree node `t` and an environment `e` | a call that waits for more arguments (section 5.3, rule W5) |
| lazy number | an unsigned 256-bit number `m` | Bend's natural number `m` (section 7) |
| lazy list | an index `i` from 0 to `n` | the list of parts `i` to `n − 1` (section 7) |

In a pair, if `q` is live, the slot `a` is a value. If `q` is `Q0`, the slot `a` can be a value or a dead term.

### 4.2 Lazy values

The lazy number and the lazy list are the two **lazy values**. They are made only by the start of a run and by the expansion of section 7. No group holds them. `FORMAT.md` reserves the tags `0x14` (lazy list) and `0x15` (lazy number) for their encoding by an implementation, and a store refuses these tags.

### 4.3 The data flag

Each value has a **data flag**, which is true or false:

- A label, a proof, a lazy number and a lazy list have the data flag true.
- A pair has the data flag `d` that the step which made it computed (rule R5 and section 7). `d` is true when `b` has the data flag true, and also, if `q` is live, `a` has the data flag true.
- A closure and a waiting call have the data flag false.

The data flag of a value is true if and only if the term it stands for is `Data` (lines 1624 to 1627): labels, `Rfl` and pairs whose live parts are `Data`, with no lambda and no call. For a lazy value, `docs/lazy-inputs.md` gives the reason. So the data check of the machine reads one flag. It never walks a value.

### 4.4 Slots and environments

A **slot** is a value or a **dead term**. A dead term is a stored node and an environment. It stands for a term that evaluation must not run: an argument at quantity `Q0`, the value of a `let` at quantity `Q0`, or the first field of a pair at quantity `Q0`.

An **environment** is a list of slots. The first slot is the variable of the nearest binder. The slot of the variable with de Bruijn index `i` is the slot at index `i` of the list, from 0. This is `Env.sub` (lines 459 to 462).

An environment is kept as a chain of **cells**, with a skip pointer in each cell (a random-access stack). The empty environment has no cell. Each cell holds:

- one slot;
- `len`, the number of slots of the environment that starts at this cell (the empty environment has `len` 0);
- `next`, the rest of the environment after this slot;
- `jump`, an environment further along the same chain.

To add a slot at the front of an environment `e`, the machine makes one new cell `c` with that slot, `next(c) = e` and `len(c) = len(e) + 1`, and it copies nothing. Let `j = jump(e)`. If `e` is a cell, `j` is a cell, and `len(e) − len(j)` is equal to `len(j) − len(jump(j))`, then `jump(c) = jump(j)`. Otherwise `jump(c) = e`.

To find the slot at index `i` of `e`, where `i < len(e)`: let `t = len(e) − i`. Start at the cell `e`. While the current cell `x` has `len(x)` greater than `t`: if `len(jump(x))` is `t` or more, go to `jump(x)`; otherwise go to `next(x)`. The cell where this stops has `len` equal to `t`, and it holds the slot. The number of cells that a lookup visits grows as the logarithm of `len(e)`, and not as `i`.

The cells, `len` and `jump` are a representation. They do not change the slot that a lookup finds, so they do not change the steps (section 10). They change only the work of one step (section 9). An implementation can use another structure that finds the same slots, if the work of one lookup grows at most as the logarithm of the length of the environment.

## 5. The state and the steps

### 5.1 The state

The state of a run has a **mode**, a **stack** of frames and the **step count**. The mode is one of these:

- `Eval(t, e)`: evaluate the stored node `t` in the environment `e`.
- `Return(v)`: give the value `v` to the frame at the top of the stack.
- `Walk(t, e, j)`: walk a definition's case tree. `t` is a stored node of a member's body, `e` is the environment of the variables that the walk has bound, and `j` is the length of the **spine** `S`. The spine is a list of pairs `(q, s)` of a quantity and a slot: the arguments that the walk has not used yet. The first pair of `S` is the next argument. The machine keeps the spine on the stack: the top `j` frames of the stack are `Give(q1, s1)`, ..., `Give(qj, sj)`, from the top down, and `S` is `(q1, s1)`, ..., `(qj, sj)`. The mode holds only the count `j`. The rows and the examples write the mode as `Walk(t, e, S)`, to show the spine.
- `Done(status, result)`: the run is finished. A run in this mode does no more steps.

A **frame** says what to do with the next value. The stack is a list of frames, and the top of the stack is its first frame. The kinds of frame are:

| Frame | Made by | What it waits for |
| --- | --- | --- |
| `Arg(q, x, e)` | an `App` node | the function of an application whose argument is the stored node `x` |
| `Fun(q, f)` | rule R1 | the argument of an application whose function is the value `f` |
| `Give(q, s)` | rules A2, A3 and A4, rules W2 and W6, and the start of a run | the function of an application whose argument is the slot `s`, which is already known; in a mode `Walk`, the top `j` of these frames are the spine |
| `TupA(q, b, e)` | a `Tup` node with a live quantity | the first field of a pair whose second field is the stored node `b` |
| `TupB(q, s)` | rule R4, or a `Tup` node at `Q0` | the second field of a pair whose first field is the slot `s` |
| `LetV(q, f, e)` | a `Let` node with a live quantity | the value of a `let` whose body is the stored node `f` |
| `RwtE(f, e)` | a `Rwt` node | the value of the first child of a `Rwt` whose last child is the stored node `f` |
| `MinA(b, e)` | a `Min` node | the value of the first child of a `Min` whose second child is the stored node `b` |
| `MinB(a)` | rule R8 | the value of the second child of a `Min` whose first child has the value `a` |

In a `Give(q, s)` frame, if `q` is live, `s` is a value.

### 5.2 One step

A **step** is one row of the tables of section 5.3. A row of R1, R2 or R3 includes the case of section 5.5 that it uses. Each step reads the state, does the work of one row, writes the new state, and adds 1 to the step count. A step whose row says Stuck sets the mode to `Done(Stuck, 0)`, and that step is also counted. The step that sets the mode to `Done` is the last step of the run.

The rows of a table are tried in order, and the first row that applies is used. In the tables, "push F" means "put the frame F on the top of the stack", and "pop" means "remove the frame at the top of the stack". "Stuck" means "set the mode to `Done(Stuck, 0)`".

### 5.3 The rows

**Mode `Eval(t, e)`.** The row depends on the kind of the stored node `t`.

| Row | Kind of `t` | Work | `Eval` rule |
| --- | --- | --- | --- |
| E1 | `Var i` | Let `s` be the slot at index `i` of `e`. If `s` is a value, the mode becomes `Return(s)`. If `s` is a dead term, or `e` has `i` or fewer slots: Stuck (this cannot occur, section 12.4). | none |
| E2 | `Ref` (tag `0x01` or `0x13`) | Find the member: for tag `0x01`, read the group and position of the key from the store; for tag `0x13`, use the position in the same group. If the store does not hold the key: Stuck (this cannot occur for groups that passed check 3 of `FORMAT.md` section 12.1, section 12.4). Otherwise let `r` be the root of the member's body. The mode becomes `Walk(r, [], [])`. | none |
| E3 | `Ann x T` | The mode becomes `Eval(x, e)`. | `ann` |
| E4 | `Let q v f` | If `q` is live: push `LetV(q, f, e)`, and the mode becomes `Eval(v, e)`. If `q` is `Q0`: the mode becomes `Eval(f, e')`, where `e'` is `e` with the dead term `(v, e)` added at the front. | `unlet` when `q` is `Q0`, else none |
| E5 | `Lam`, `Prj`, `Mat`, `Efq`, `Typ`, `All`, `Sig`, `Enu` or `Eql` | The mode becomes `Return(closure(t, e))`. | none |
| E6 | `Lab k` | The mode becomes `Return(label(keccak256(k)))`. | none |
| E7 | `Rfl` | The mode becomes `Return(proof)`. | none |
| E8 | `Min a b` | Push `MinA(b, e)`. The mode becomes `Eval(a, e)`. | none |
| E9 | `App q f x` | Push `Arg(q, x, e)`. The mode becomes `Eval(f, e)`. | none |
| E10 | `Tup q a b` | If `q` is live: push `TupA(q, b, e)`, and the mode becomes `Eval(a, e)`. If `q` is `Q0`: push `TupB(q, s)`, where `s` is the dead term `(a, e)`, and the mode becomes `Eval(b, e)`. | none |
| E11 | `Rwt x P f` | Push `RwtE(f, e)`. The mode becomes `Eval(x, e)`. | none |

**Mode `Return(v)`.**

| Row | Top of the stack | Work | `Eval` rule |
| --- | --- | --- | --- |
| R0 | the stack is empty | The mode becomes `Done(status, result)`, as section 8 gives. | none |
| R1 | `Arg(q, x, e)` | Pop. If `q` is live: push `Fun(q, v)`, and the mode becomes `Eval(x, e)`. If `q` is `Q0`: apply `v` to `(q, s)`, where `s` is the dead term `(x, e)` (section 5.5). | that of section 5.5 when `q` is `Q0`, else none |
| R2 | `Fun(q, f)` | Pop. Apply `f` to `(q, v)` (section 5.5). | that of section 5.5 |
| R3 | `Give(q, s)` | Pop. Apply `v` to `(q, s)` (section 5.5). | that of section 5.5 |
| R4 | `TupA(q, b, e)` | Pop. Push `TupB(q, v)`. The mode becomes `Eval(b, e)`. | none |
| R5 | `TupB(q, s)` | Pop. The mode becomes `Return(pair(q, s, v, d))`, where `d` is the data flag of section 4.3. | none |
| R6 | `LetV(q, f, e)` | Pop. If `q` is `Q2` and the data flag of `v` is false: Stuck. Otherwise the mode becomes `Eval(f, e')`, where `e'` is `e` with `v` added at the front. | `unlet` |
| R7 | `RwtE(f, e)` | Pop. If `v` is a proof, the mode becomes `Eval(f, e)`. Otherwise: Stuck. | `cast` |
| R8 | `MinA(b, e)` | Pop. Push `MinB(v)`. The mode becomes `Eval(b, e)`. | none |
| R9 | `MinB(a)` | Pop. If `a` is `label(i)`, `v` is `label(j)`, and each of `i` and `j` is H0, H1 or H2: the mode becomes `Return(label(m))`, where `m` is the result of `Term.qmin` (lines 193 to 197): if `i` is H2, `m = j`; else if `j` is H2, `m = i`; else if `i` or `j` is H0, `m = H0`; else `m = H1`. Otherwise: Stuck. | `meet` |

**Mode `Walk(t, e, S)`.** These rows follow the relation `Walk` (lines 1633 to 1648). The spine `S` is the top `j` frames of the stack (section 5.1). So "`S` is `(q, s)` followed by `S'`" means that `j` is 1 or more and the top frame is `Give(q, s)`.

| Row | `t` and `S` | Work | `Walk` rule |
| --- | --- | --- | --- |
| W1 | `t` is `Lam p f`, and `S` is `(q, s)` followed by `S'` | If `p` is live and `q` is not, or `q` is live and `p` is not: Stuck. If `p` is `Q2` and the data flag of `s` is false: Stuck. Otherwise pop, and the mode becomes `Walk(f, e', S')`, where `e'` is `e` with `s` added at the front. | `lam` |
| W2 | `t` is `Prj h`, and `S` is `(q, s)` followed by `S'` | If `q` is `Q0`: Stuck. If `s` is a lazy value, use its expansion (section 7) in place of `s`. If `s` is now `pair(r, a, b, d)`: pop, push `Give(q, b)`, then push `Give(fld(r, q), a)`, and the mode becomes `Walk(h, e, S'')`, where `S''` is `(fld(r, q), a)`, then `(q, b)`, then `S'`. Otherwise: Stuck. | `prj` |
| W3 | `t` is `Mat k h m`, and `S` is `(q, s)` followed by `S'` | If `q` is `Q0`, or `s` is not a label: Stuck. If `s` is `label(keccak256(k))`: pop, and the mode becomes `Walk(h, e, S')`. Otherwise the mode becomes `Walk(m, e, S)`, and the stack does not change. | `hit`, `miss` |
| W4 | `t` is `Efq`, and `S` is not empty | Stuck. | none applies |
| W5 | `t` is a case tree node, and `S` is empty | The mode becomes `Return(waiting call(t, e))`. | `need` |
| W6 | `t` is a match node `App q f (Var v)` | Let `s` be the slot at index `v` of `e`. If `e` has `v` or fewer slots, or `q` is live and `s` is a dead term: Stuck (this cannot occur, section 12.4). Otherwise push `Give(q, s)`, and the mode becomes `Walk(f, e, S')`, where `S'` is `(q, s)` followed by `S`. | `app` |
| W7 | any other `t` | The mode becomes `Eval(t, e)`. The frames of `S` stay on the stack as they are, with `Give(q1, s1)` at the top, and they are now ordinary frames. This row pushes and pops no frame. | `done`, and with it the `Eval` rule `call` |

### 5.4 The initial state

The initial state of a run is:

- mode `Walk(r, [], [])`, where `r` is the root of the body of the entry member, with an empty spine (`j = 0`);
- stack `Give(Q1, lazy number(argument))` at the top, then `Give(Q1, lazy list(0))`; these two frames are not part of the spine;
- step count 0.

This state stands for the term

```
App Q1 (App Q1 (Ref entry) N) L
```

where `entry` is the entry member, `N` is the term that the lazy number of the argument stands for, and `L` is the term that the lazy list from 0 stands for (section 7). Section 12.1 defines the term of a state. The machine starts at the walk of the entry's body, with the two arguments already values.

### 5.5 Apply a value to an argument

Rules R1, R2 and R3 apply a value `f` to an argument `(q, s)`, in the same step. If `q` is live, `s` is a value. The work depends on `f`:

| Case | `f` | Work | `Eval` rule |
| --- | --- | --- | --- |
| A1 | `closure(Lam p b, e)` | If `p` is live and `q` is not, or `q` is live and `p` is not: Stuck. If `p` is `Q2` and the data flag of `s` is false: Stuck. Otherwise the mode becomes `Eval(b, e')`, where `e'` is `e` with `s` added at the front. | `beta` |
| A2 | `closure(Prj h, e)` | If `q` is `Q0`: Stuck. If `s` is a lazy value, use its expansion (section 7) in place of `s`. If `s` is now `pair(r, a, b, d)`: push `Give(q, b)`, then push `Give(fld(r, q), a)`, and the mode becomes `Eval(h, e)`. Otherwise: Stuck. | `split` |
| A3 | `closure(Mat k h m, e)` | If `q` is `Q0`, or `s` is not a label: Stuck. If `s` is `label(keccak256(k))`, the mode becomes `Eval(h, e)`. Otherwise push `Give(q, s)`, and the mode becomes `Eval(m, e)`. | `hit`, `miss` |
| A4 | `waiting call(t, e)` | Push `Give(q, s)`. The mode becomes `Walk(t, e, [(q, s)])`: the spine is that one frame. | none |
| A5 | any other value | Stuck. | none applies |

## 6. Why the rows are those of `Eval`

`Eval` evaluates the function of an application before its argument (`app_f`, `app_x`), the first field of a pair before the second (`tup_a`, `tup_b`), and the parts of `let`, `Rwt` and `Min` as rows E4, E11 and E8 give. It never enters a dead position: not the argument of an application at `Q0`, not the first field of a pair at `Q0`, not the value of a `let` at `Q0`, not the `T` of `Ann`, not the `P` of `Rwt`, and not the inside of a lambda, a match, `Typ`, `All`, `Sig`, `Enu` or `Eql`. The rows do the same.

A call to a definition unfolds only when its live arguments are values and they lead through the whole case tree of the definition to a leaf (rule `call`, line 1690, and the paper, lines 568 to 572). The walk rows W1 to W7 follow the relation `Walk`. Rule W5 stops a walk that requires more arguments, and the value it gives is a waiting call: the call `spine (Ref k) xs` of rule `Value.call` (line 1665). When the next argument comes, rule A4 goes on with the walk from the node where it stopped. Rule W7 is the leaf: the call unfolds to the leaf, applied to the rest of the spine, as rule `done` gives.

The checks of `Eval` at run time are in the rows: the quantities of a lambda and of its argument must be both live or both `Q0` (`p.live = q.live`, lines 1634 and 1682; rows W1 and A1); a quantity-2 binder must receive `Data` (lines 1634, 1683 and 1693; rows W1, A1 and R6); a match must receive a live argument (lines 1636 to 1642 and 1684 to 1689; rows W2, W3, A2 and A3).

## 7. Lazy values open

The **expansion** of a lazy value is a pair value. The machine makes it, in one step, when a row requires the parts of the pair: rows W2 and A2, and the end of a run (section 8). In this section, `F(x)` is `pair(Q1, label(x), label(U), true)`.

- The expansion of `lazy number(0)` is `pair(Q1, label(zero), label(U), true)`.
- The expansion of `lazy number(m)`, for `m` of 1 or more, is `pair(Q1, label(succ), pair(Q1, lazy number(m − 1), label(U), true), true)`.
- The expansion of `lazy list(n)` is `pair(Q1, label(end), label(U), true)`.
- The expansion of `lazy list(i)`, for `i` less than `n`, uses the three label hashes `x`, `y`, `z` of part `i`. Let `P` be
  `pair(Q1, label(record), pair(Q1, F(x), pair(Q1, F(y), pair(Q1, F(z), label(U), true), true), true), true)`.
  The expansion is `pair(Q1, label(cell), pair(Q1, P, pair(Q1, lazy list(i + 1), label(U), true), true), true)`.

In BendTT text, these are `(.Zero, ())`, `(.Succ, (m − 1, ()))`, `(.Nil, ())` and `(.Con, (P, (rest, ())))`, with the run's labels in place of `Zero`, `Succ`, `Nil` and `Con`. `P` is a record constructor with three fields, and each field is a constructor with no fields.

The term that a lazy value stands for is the term of its expansion, with each lazy value in it replaced by the term it stands for, again and again. This term is finite.

The machine does not keep an expansion. If a row requires the parts of the same lazy value again, the machine makes the expansion again. The steps are the same as if the run had started with the full terms as pair values (`docs/lazy-inputs.md`, section 4).

The data check does not expand a lazy value: a lazy value has the data flag true (section 4.3). So a quantity-2 binder that receives a lazy number costs one step, whatever the number is.

## 8. A run finishes

Rule R0 ends a run with a value `v` and an empty stack. If `v` is a lazy value, use its expansion in place of `v`. Then:

- If `v` is `pair(Q1, label(h), label(U), d)` for some label hash `h`, the status is **Value** and the result is `h`.
- Otherwise the status is **Stuck** and the result is 32 zero bytes.

So a finished run gives Value with the label hash `h` if and only if its final value is the term `Tup Q1 (Lab k) (Lab "()")`, where `h` is the label hash of `k`. In BendTT text, this value is `(.k, ())`. Any other final value, and any step whose row says Stuck, gives Stuck.

A run of the machine has one of three statuses:

| Code | Status | Result |
| --- | --- | --- |
| 2 | Running | 32 zero bytes |
| 3 | Value | the label hash `h` |
| 4 | Stuck | 32 zero bytes |

A run is Running from its start until the step that sets the mode to `Done`.

The codes are those of the contract's type `RunStatus` (`contracts/src/IFormEvaluator.sol`), and they are the only encoding of a status. The contract has two more codes: 0, None (no run has this id), and 1, Begun (the run is begun, and the number of parts is not fixed yet). These are states of the contract before the first step of a run, not states of the machine. A program that has its own type for the status maps it to these codes, so that the contract and the program can be compared on the status.

## 9. What one step costs

The work of one step has a bound that depends only on the stored groups that the run reads. It does not depend on the argument, on the number of parts, on the labels of the parts, on the number of steps done, or on the size of the state. One step does at most this work:

- It reads the mode, the frame at the top of the stack, and a fixed number of values.
- It reads at most one stored node, and finds its children by their distances (`FORMAT.md`, section 4.2). To decide between rows W6 and W7 when `t` is an `App` node whose child `x` is a `Var` node, the machine also follows the `f` children of `App` nodes to find the head; their number is at most the number of nodes of the member. These are reads of the group's bytes, not of the state.
- It computes keccak256 of at most one label of a stored node (rows E6, W3 and A3). Its length is the length of a label in the group.
- It finds at most one slot of an environment (rows E1 and W6). With the cells of section 4.4, the lookup visits a number of cells that grows as the logarithm of the length of the environment. The length of the environment of a stored node is the number of `Lam` and `Let` binders above that node in its member, so it is less than the number of nodes of the member.
- It looks up at most one key in the store (row E2).
- It reads the labels of at most one part (an expansion of a lazy list).
- It makes a fixed number of new values and environment cells. The expansion of a lazy list makes the most: 10 pairs and one lazy list, with the labels in them (section 7).
- It pops at most one frame and pushes at most two frames. The spine of a walk is already on the stack (section 5.1), so row W7 pushes no frame.

So the work of a step is bounded by the size of the largest stored group that the run reads. A chain's cap on the size of contract code limits the size of a stored group (`FORMAT.md`, section 12.3). A measurement of the gas of one step must include the largest cases that fit in one group (the deepest nest of binders above a `Var` node, the longest chain of `App` nodes before a head, and the longest label), both with an empty arena and with the arena just below its cap (`524,288` bytes, `Arena.LIMIT`), as well as the call's flushes.

In `FormEvaluator.run`, nodes and frames made during a call stay in an in-memory arena until a flush. A flush runs after any step that leaves the arena at `524,288` bytes or more with steps left and the run not finished, and again at the end of a call that did at least one step. The final flush of a call that ends the run writes no arena nodes or frames, and any other flush writes only arena nodes and frames made since the call started or since the last flush that the saved state then reaches, so a flush writes no more storage than writing each node and frame when made. Because a step adds at most `2,368` bytes (`17` nodes and `2` frames, `Arena.RESERVE`), at least `222` steps pass between mid-call flushes (`221 * 2,368 = 523,328 < 524,288`), and a call of one step flushes at most `17` nodes and `2` frames (`55` storage words) and never triggers a mid-call flush. The `524,288`-byte cap is a setting of the contract and changes no step, result, or step count.

No step reads the gas that is left, the caller, the time or any other part of the chain's state, except the store and the part labels.

## 10. Saving and resuming

The state of section 5.1, with the values, slots, environments and frames that it reaches, is the whole state of a run. Each step is a function of that state and of the inputs of section 2. So a run can stop after any step, save its state, and resume later, and the next steps are the same as if it had not stopped.

An implementation can keep the values, environment cells and frames in any form, for example as a graph of nodes in contract storage where equal nodes are kept once, or as objects in memory. The form does not change the steps. For example, `FormEvaluator.run` keeps nodes and frames made during a call in memory and writes to storage only those that the saved state reaches at a flush, so a finished run leaves fewer nodes stored than an implementation that writes every node when made. An implementation that stores equal nodes once and identifies each node by a hash of its content also requires that no two different nodes have the same identifier (section 12.6).

A call with a limit of `s` steps does exactly the smaller of `s` and the number of steps that are left before the mode is `Done`. A call to a run that is finished does no step. A run in one call, with no step limit (the contract call `evaluate`), does the same steps as a run in many calls.

The machine sets no limit on the number of steps of a run. The paper says that BendTT "gets termination, but no bound on cost, since the Ackermann function checks" (paper, lines 1128 to 1129).

## 11. Worked examples

These examples give each step. They use the labels `Done`, `Empty`, `Con`, `Nil`, `Zero` and `Succ` as the run labels and stored labels. In each example the stack starts as in section 5.4: `Give(Q1, lazy number(a))` at the top, then `Give(Q1, lazy list(0))`.

### 11.1 A constant result

The entry member has the body `λx0 => λx1 => (.Done, ())`, that is `Lam Q1 (Lam Q1 (Tup Q1 (Lab Done) (Lab "()")))`.

| Step | Row | New mode |
| --- | --- | --- |
| 1 | W5 | `Return(waiting call(λx0, []))` |
| 2 | R3, A4 | `Walk(λx0, [], [(Q1, lazy number(a))])` |
| 3 | W1 | `Walk(λx1, [lazy number(a)], [])` |
| 4 | W5 | `Return(waiting call(λx1, [lazy number(a)]))` |
| 5 | R3, A4 | `Walk(λx1, [lazy number(a)], [(Q1, lazy list(0))])` |
| 6 | W1 | `Walk(Tup, [lazy list(0), lazy number(a)], [])` |
| 7 | W7 | `Eval(Tup, ...)` |
| 8 | E10 | `Eval(Lab Done, ...)`, with `TupA` pushed |
| 9 | E6 | `Return(label(Done))` |
| 10 | R4 | `Eval(Lab "()", ...)`, with `TupB(Q1, label(Done))` pushed |
| 11 | E6 | `Return(label(U))` |
| 12 | R5 | `Return(pair(Q1, label(Done), label(U), true))` |
| 13 | R0 | `Done(Value, keccak256("Done"))` |

The run takes 13 steps for every argument and every list of parts.

### 11.2 A match on the list

The entry member has the body

```
λx0 => λ{(,): λ{.Nil: λ{(): (.Empty, ()); λ{}}; λ{.Con: B; λ{}}}}
```

where `B` is any case tree. Run it with `n = 0` parts, `end = keccak256("Nil")` and `cell = keccak256("Con")`.

| Step | Row | New mode |
| --- | --- | --- |
| 1 | W5 | `Return(waiting call(λx0, []))` |
| 2 | R3, A4 | `Walk(λx0, [], [(Q1, lazy number(a))])` |
| 3 | W1 | `Walk(Prj, [lazy number(a)], [])` |
| 4 | W5 | `Return(waiting call(Prj, [lazy number(a)]))` |
| 5 | R3, A4 | `Walk(Prj, [lazy number(a)], [(Q1, lazy list(0))])` |
| 6 | W2 | The expansion of `lazy list(0)` is `pair(Q1, label(end), label(U), true)`. `Walk(Mat Nil, ..., [(Q1, label(end)), (Q1, label(U))])` |
| 7 | W3 | `Walk(Mat (), ..., [(Q1, label(U))])` |
| 8 | W3 | `Walk(Tup, ..., [])` |
| 9 | W7 | `Eval(Tup, ...)` |
| 10 | E10 | `Eval(Lab Empty, ...)` |
| 11 | E6 | `Return(label(Empty))` |
| 12 | R4 | `Eval(Lab "()", ...)` |
| 13 | E6 | `Return(label(U))` |
| 14 | R5 | `Return(pair(Q1, label(Empty), label(U), true))` |
| 15 | R0 | `Done(Value, keccak256("Empty"))` |

### 11.3 A lazy value as the final value

The entry member has the body `λx0 => λx1 => x0`, that is `Lam Q1 (Lam Q1 (Var 1))`.

| Step | Row | New mode |
| --- | --- | --- |
| 1 to 5 | W5, R3, W1, W5, R3 | as in example 11.1 |
| 6 | W1 | `Walk(Var 1, [lazy list(0), lazy number(a)], [])` |
| 7 | W7 | `Eval(Var 1, ...)` |
| 8 | E1 | `Return(lazy number(a))` |
| 9 | R0 | see below |

At step 9, the machine expands the lazy number. If `a = 0`, the expansion is `pair(Q1, label(zero), label(U), true)`, so the run gives `Done(Value, zero)`. If `a` is 1 or more, the second field of the expansion is a pair and not `label(U)`, so the run gives `Done(Stuck, 0)`. The run takes 9 steps in both cases.

## 12. The machine and `Eval`

The Lean file does not define this machine. This section tells, in words, why a run of the machine is a sequence of `Eval` steps, and why it always finishes. It is an argument, not a proof in Lean. Section 12.6 lists what it does not prove.

### 12.1 The term of a state

Each state stands for one closed BendTT term, its **term**. The term is used only in this argument. No implementation computes it.

- The term of a label, a proof or a pair is `Lab k`, `Rfl` or `Tup q a b`, with the terms of the fields.
- The term of `closure(t, e)` and of the dead term `(t, e)` is `Term.sub (Env.sub e') t`, where `e'` is the list of the terms of the slots of `e` (lines 310 to 362 and 459 to 462).
- The term of a lazy value is given in section 7.
- The term of a waiting call is `spine (Ref k) xs` (line 273), where `k` is the called member and `xs` are the arguments that it has received. An implementation is not required to keep `k` and `xs`.
- The term of a frame is a term with one hole: `Arg(q, x, e)` is `App q [] x'`; `Fun(q, f)` and `Give(q, s)` are `App q f' []` and `App q [] s'`; `TupA` is `Tup q [] b'`; `TupB` is `Tup q s' []`; `LetV` is `Let q [] f'`; `RwtE` is `Rwt [] P' f'`; `MinA` is `Min [] b'`; `MinB` is `Min a' []`. Each of these is the place where one of the rules `app_f`, `app_x`, `tup_a`, `tup_b`, `lett`, `rwt`, `min_a` or `min_b` evaluates. The frame `RwtE(f, e)` does not keep `P` (section 5.1). In its term, `P'` is the `P` of the term of `Eval(r, e)`, where `r` is the `Rwt` node whose evaluation pushed the frame. An implementation is not required to keep `P'`.
- The term of a state is the term of its mode put in the hole of the top frame, then that term put in the hole of the next frame, and so on to the bottom of the stack. The term of `Eval(t, e)` is that of `closure(t, e)`; of `Return(v)`, that of `v`. A mode `Walk(t, e, S)` and the top `j` frames, which hold its spine, stand together for the call `spine (Ref k) xs` that the walk unfolds; the frames below the spine are put around that term as above. Here `k` is the member whose body the walk reads, and `xs` are the arguments that the call has received. An implementation is not required to keep `k` and `xs`.

### 12.2 Each step is zero or one `Eval` step

Call a step **quiet** when the term of the new state is the term of the old state. Call it **active** when the term of the old state goes to the term of the new state by exactly one `Eval` step. These two terms apply only to steps that do not set the mode to `Done`, because section 12.1 defines no term for a `Done` mode. The list below describes these steps. The paragraphs after the list describe the steps that set the mode to `Done`.

- The rows E1 to E11 and R1 to R9 whose `Eval` rule column contains "none", the rows R1 to R3 that use case A4, and the rows W1, W2, W3, W5 and W6 are quiet. For example, row E9 only moves the function of an application into the mode, and row E5 makes a closure whose term is the term of the node. The rows W1, W2, W3, W5 and W6 change only the walk, and the term of a walk is the call that it unfolds. The expansion of a lazy value does not change the term, since the term of a lazy value is the term of its expansion.
- The rows with an `Eval` rule in that column, the rows R1 to R3 that use case A1, A2 or A3, and row W7 (rule `call`) are active, with that rule, at the hole of the stack. For rule `beta` and rule `unlet`, the term of the new environment is the substituted body by the lemma `env_inst` (lines 2087 to 2090). For rule `call`, row W7 gives the leaf `spine (Term.sub (Env.sub e) t) S`, which is the output of rule `done` (line 1648).
- The hole of each frame is a place where `Eval` evaluates, so a step of the hole is a step of the whole term. Some of these rules have conditions, and the row that pushes each frame satisfies those conditions. A frame does not change after a row pushes it. Rule `app_x` requires a value as the function and a live quantity (line 1680): row R1 pushes `Fun(q, f)` only when `q` is live, and `f` is a value. Rules `lett` and `tup_a` require a live quantity (lines 1692 and 1695): rows E4 and E10 push `LetV` and `TupA` only when the quantity is live. Rule `tup_b` requires a value as the first field when the quantity is live (line 1696): row R4 pushes `TupB(q, v)` with a value `v`, and row E10 pushes a `TupB` with a dead term only at `Q0`. Rule `min_b` requires a value as the first child (line 1701): row R8 pushes `MinB(v)` with a value `v`. Rules `call` and `Value.call` require each live argument of a call to be a value (lines 1665 and 1690): a frame `Give(q, s)` with a live `q` holds a value (section 5.1). Rules `app_f`, `rwt` and `min_a` have no condition (lines 1679, 1698 and 1700). The argument for these conditions uses the property that the term of each value of the machine is a `Value` (section 12.6).

So a run is a sequence of `Eval` steps from the term of the initial state, with quiet steps between them.

At a step of a row other than R0 that sets the mode to `Done(Stuck, 0)`, the term of the state is not a value and no `Eval` rule changes it. At row R0, the state holds a value, and no `Eval` rule changes its term (`eval_value`, line 2692). If that value, after the expansion of a lazy value, is `pair(Q1, label(h), label(U), d)`, row R0 sets the mode to `Done(Value, h)`. Otherwise row R0 sets the mode to `Done(Stuck, 0)` (section 8), as in example 11.3.

### 12.3 A run always finishes

There is no infinite sequence of quiet steps. Give each state the pair `(W, w)`:

- `W` is the sum of: 3 times the number of nodes of `t` for a mode `Eval(t, e)`; 3 times the number of nodes of the stored node, plus 2, for each frame `Arg`, `TupA`, `LetV`, `RwtE` and `MinA`; and 1 for each frame `Fun`, `Give`, `TupB` and `MinB`. In a mode `Walk(t, e, S)`, the top `j` frames, which hold the spine, are not counted.
- `w` is the number of nodes of `t` for a mode `Walk(t, e, S)`, and 0 for the other modes.

Each quiet step makes `(W, w)` smaller, with `W` compared first. Rows E1, E2, E4 at a live quantity, E5 to E11, and R1 at a live quantity, R4, R5 and R8 make `W` smaller. Rows W1, W2, W3 and W6 keep `W` and go to a smaller part of the member's body, so `w` is smaller: the frames that they pop and push are frames of the spine, which `W` does not count. Row W5 keeps `W` and sets `w` to 0. A row R1, R2 or R3 that uses case A4 makes `W` smaller by the weight of the frame that it pops, since the frame that case A4 pushes is the spine, which `W` does not count. Every other row is active or ends the run.

The term of the initial state is closed. It passes the live check, and the book of the stored definitions is live. `docs/live-order.md` gives the argument for these three facts for a store that runs the checks of `FORMAT.md` section 12.1, and its section 9 lists what it does not prove. The lazy values do not change this (`docs/lazy-inputs.md`). With these three facts, the Lean theorem `halts` proves that every sequence of `Eval` steps from that term is finite. By section 12.2 and the measure above, a run is a sequence of `Eval` steps with finite sequences of quiet steps between them, so a run is finite.

### 12.4 Dead terms are never required as values

Rows E1 and W6 give Stuck when they find a dead term where a value is required. This cannot occur in a run whose definitions a store accepted:

- A slot is a dead term only when a binder at `Q0` received it: a lambda at `Q0` (rows W1 and A1 require `p` to be `Q0` when `q` is `Q0`) or a `let` at `Q0` (row E4).
- The live check of each stored body requires `Quan.allows Q0 (Term.uses f 0)`, that is, no live use of the variable, at each lambda and each `let` that the check reads (lines 1391, 1396 and 1422).
- `Term.uses` (lines 1256 to 1285) counts a variable in each position where the machine requires its slot as a value: the positions that the machine evaluates (section 6), and the `x` of a match node with a live quantity (row W6).
- The machine binds only lambdas and `let` nodes at positions that the live check reads, because it evaluates only live positions, and it walks only case trees that `Term.tree` reads.

Rows E1 and W6 also give Stuck when the environment is too short. This cannot occur for groups that passed check 4 of `FORMAT.md` section 12.1:

- Each stored body is closed (`docs/live-order.md`, section 3). Each `Var i` node has `i` less than the number of binders between it and the body root.
- The machine adds one slot to the environment when it enters the `f` of a `Lam` node (rows W1 and A1) or the `f` of a `Let` node (rows E4 and R6). No other row adds a slot.
- The machine does not enter the other binders: the `B` of `All` and of `Sig`, and the `P` of `Rwt` (section 6).

So the environment of each stored node that the machine reads has one slot for each binder between that node and the body root (section 9). Each `Var i` node that row E1 or row W6 reads has `i` less than the length of its environment.

Row E2 gives Stuck when the store does not hold the key of a tag `0x01` reference. This cannot occur for groups that passed check 3 of `FORMAT.md` section 12.1: the store accepts a group only when it holds every key that the group names, and it never removes a group. The entry key of a run is also held, because `begin` refuses a key that the store does not hold. The step of row E2 that gives Stuck is one counted step, as section 5.2 says for every row that gives Stuck. A store that does not make the checks can reach this case.

### 12.5 This machine and the kernel's evaluator

The kernel's evaluator is `Term.wnf` (lines 872 to 899). `Term.wnf` and the functions that it calls (`Term.run`, `Term.fire` and `Term.val`) occupy lines 870 to 955. `Ctx.wnf` (lines 957 to 958) calls `Term.wnf`. `Term.wnf` reduces a term only to a weak head. It puts the argument of an application on the spine with no evaluation (line 878). It binds the argument of a lambda and the value of a `let` through `Term.val` (lines 875 to 877 and 925 to 927). It does not evaluate the fields of a pair (lines 894 to 899 and 942). `Term.val` (lines 945 to 953) evaluates only when the flag `cl` is true and the quantity of the binder is `Q2`. In that case, `Term.val` evaluates the value before the binder binds it, even when the body does not use it (lines 866 to 868). `Ctx.wnf` sets `cl` to true when the context is empty (line 958). `Term.wnf` has a step budget: `Ctx.wnf` passes `FUEL` steps to it (lines 157 and 958). When the budget reaches 0, `Term.wnf` returns the current term (line 873). `Term.wnf` does not make the data check. `Term.fire` (lines 924 to 942) does not compare the quantity of a lambda with the quantity of its argument. It fires a `Prj` or a `Mat` on an argument at any quantity, and it evaluates that argument (lines 928 to 941). The theorem `halts` does not apply to `Term.wnf`.

This machine follows `Eval` and not `Term.wnf`. The two can give different results. `Term.wnf` stops when its budget reaches 0, but this machine sets no limit on the number of steps (section 10). On a form that does not pass Bend's type check, the differences include these:

- This machine evaluates each live argument, the value of each `let` at a live quantity, and the live fields of each pair. `Term.wnf` can leave these terms as they are.
- `Term.wnf` evaluates the argument of a `Prj` or a `Mat` at `Q0`. This machine gives Stuck in that case (rows W2, W3, A2 and A3).
- This machine makes the data check (rows W1, A1 and R6). It also requires the quantities of a lambda and of its argument to be both live or both `Q0` (rows W1 and A1). `Term.wnf` makes neither check.
- For a `Min`, `Term.wnf` returns `Term.qmin` of the two children (lines 883 to 886). `Term.qmin` returns the other child when one child is `Lab "Q2"`, and it returns `Lab "Q0"` when one child is `Lab "Q0"`, whatever the other child is (lines 193 to 197). Rule `meet` (line 1702) and row R9 require two labels of `QS`.

The store refuses opaque definitions (`FORMAT.md`, section 12), because `Term.wnf` never unfolds them (line 889) and `Eval` unfolds every definition (line 1690).

### 12.6 What this section does not prove

- The steps of sections 12.2 and 12.3 are argued in words. This includes the terms of section 12.1 that no implementation keeps (`k` and `xs` of a waiting call and of a walk, and `P'` of `RwtE`), and the conditions of the rules `app_x`, `tup_a`, `tup_b`, `lett`, `min_b` and `call` that the frames satisfy (section 12.2). No Lean proof links the machine to `Eval`.
- Rule A4 goes on with a walk from the node where it stopped. The argument uses two properties of `Walk` (lines 1633 to 1648). First: the walk from that node on the new arguments gives the same result as a walk from the root on all the arguments. Second: when a row W1 to W4 gives Stuck, no `Walk` derivation exists from the root on that spine, or on a longer spine that starts with that spine. These properties are argued from the rules of `Walk`: at each node and spine, at most one rule applies; the rules `lam`, `prj`, `hit` and `miss` read only the first pair of the spine and keep the rest; the rule `app` adds a pair at the front; the rule `need` applies only to an empty spine; and the rule `done` puts all of the spine in the leaf. The Lean file does not prove these two properties. It proves `walk_init` (line 2657): a walk that requires more arguments on a spine also requires more arguments on that spine without its last pair. It also proves `walk_sn` (line 2687): a walk that requires more arguments does not also give a leaf.
- Put a term that is not a value, and that no `Eval` rule changes, in the hole of a frame. Then no `Eval` rule changes the whole term, and the whole term is not a value. This is argued rule by rule from the rules of `Value`, `Values` and `Eval` (lines 1652 to 1672 and 1677 to 1702), not in Lean. When the hole holds a call whose walk gave Stuck, and the frame is `Arg` or `Give`, the whole term is a call with one more pair on its spine. That this call is not a value follows from `walk_init` and `values_snoc` (lines 2657 and 2650). That the rule `call` does not change this call uses the second property of `Walk` above, which is not proved in Lean.
- The term of each value of the machine is a `Value` (lines 1652 to 1672). This is argued kind by kind, not in Lean.
- The data flag of each value of the machine is true if and only if its term is `Data` (lines 1624 to 1627). This is argued kind by kind, and by induction for pairs, not in Lean. For a lazy value, the argument is in `docs/lazy-inputs.md`, section 3, and it is also not in Lean.
- Section 12.4 is argued from the code of the live check, not in Lean.
- Sections 12.3 and 12.4 assume that the store accepts a group only when the group passes checks 1 to 7 of `FORMAT.md` section 12.1, and that the store never changes or removes a stored key. The machine does not check a group again when it reads it (section 2).
- Sections 12.2 and 12.3 assume that `partLabels(i)` returns the same three label hashes at every call for the same index `i` during a run (`docs/lazy-inputs.md`, section 7). The contract call `run` calls `partLabels(i)` at each expansion of `lazy list(i)`, and it does not check that the returned values are the same (section 2). The contract call `evaluate` and the reference program read the part labels from a list that does not change during the run.
- Labels and keys are compared by keccak256. The argument assumes that no two different labels in a run have the same label hash, that no two different groups have the same group hash, and that no two different pairs of a group hash and a position have the same key (`FORMAT.md`, section 9). The store has one entry for each key (`contracts/src/FormStore.sol`), so if two such pairs had the same key, row E2 could read a different member. `docs/live-order.md`, section 9, lists one more assumption on the labels of a stored group, for check 7.
- An implementation that stores equal nodes once and identifies each node by a hash of its content (section 10) requires that no two different nodes have the same identifier. In the evaluator contract, the identifier that maps a node to its storage slots is a 32-byte stored reference (`contracts/src/eval/Values.sol`), consisting of the node's meta bits (its kind, its flags and its environment length) and the low 208 bits of keccak256 of those meta bits and the node's three words (with each child given by its stored reference). During a `run` call, newly made nodes carry memory references (bit 247 set and the node's memory address in the low 32 bits) until a flush computes their stored references; memory references exist only inside that call and are never written to storage. If two different nodes had the same stored reference, they would map to the same storage slots. Writing the second node — at a flush of a `run` call whose saved state reaches it, or in transient storage when `evaluate` makes it — would overwrite each slot of the first node where the second node has a different non-zero word, so a run that later reads the first node would read wrong words. Because the contract does not write a zero word, any slot where the second node has a zero word still holds the word of the first node, so a run that reads the second node can also read wrong words. Its next steps would then differ from this document, and the run could end with a different status or result. Because calls to `run` share one node graph in contract storage, the run that reads the wrong words can be a different run from the one whose call wrote the second node.
- Inside a `run` call, the same logical node can appear as a memory reference and as a stored reference, and two equal nodes made in one call have different memory references. The arena in `FormEvaluator` therefore relies on no step deciding anything by comparing two references (`contracts/src/eval/Arena.sol`, `contracts/src/eval/Env.sol`), which is argued in code comments and not proved in Lean.
- `Group._child` (`contracts/src/eval/Group.sol`) computes child offsets with unchecked subtraction `o - d`, relying on the form store having verified `d <= o` during decoding (`FORMAT.md`, section 6, step 5.5; `contracts/src/FormCodec.sol`) before keeping any group.
- Two implementations agree only if each one follows this document. Tests can show that they agree on the cases that are tested. They cannot prove it.
