# The form wire format

This document defines the bytes of a stored form and the key of each stored definition. Two programs that follow it, for example one in Rust and one in Solidity, must write the same bytes for the same definitions and must compute the same keys. A store that follows it must refuse the same inputs with the same refusal code and the same position.

The terms follow BendTT, the kernel of Bend 2.0.39. The kernel is the file `bend2/bendtt.lean` in the Bend repository. Line numbers in this document refer to that file in Bend 2.0.39.

## 1. Words used in this document

- A **term** is a value of the type `Term` of `bendtt.lean` (lines 74 to 94). A term has one of 19 kinds: `Var`, `Ref`, `Ann`, `Let`, `Typ`, `Min`, `All`, `Lam`, `App`, `Sig`, `Tup`, `Prj`, `Enu`, `Lab`, `Mat`, `Efq`, `Eql`, `Rfl`, `Rwt`.
- A **definition** has a name, a type (a term), a body (a term) and an opaque flag (`Def`, lines 100 to 105). An opaque definition never unfolds in the kernel's evaluator `Term.wnf` (line 889).
- A **book** is a list of definitions (`Book`, lines 114 to 117). BendTT text (a `.bendtt` file) is the text form of a book. The parser of `bendtt.lean` (lines 584 to 855) reads it.
- A **reference** is a term of kind `Ref`. In a book, a reference holds the name of a definition. In a stored form, a reference holds a key (section 9) or the position of a member of the same group (section 5).
- A **label** is the string that a term of kind `Lab`, `Mat` or `Enu` holds.
- A **group** is a list of one or more definitions that are stored together. Each definition in a group is a **member**. The **position** of a member is its index in the group, from 0.
- A **form** is the list of groups that holds one definition, the **entry**, and every definition that the entry reaches, in the order of section 10.
- A **node** is the encoding of one term, without the terms below it. The terms directly below a term are its **children**.
- An **offset** is the index of a byte in a group, from 0. Offset 0 is the first byte of the group.
- A **key** is a 32-byte value that identifies one member of one stored group (section 9).
- **keccak256** is the Keccak-256 hash function as the Ethereum virtual machine computes it (the original Keccak padding, not the SHA3-256 padding). The keccak256 of no bytes is `c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470`.
- `‖` means "followed by" (byte concatenation).

## 2. Numbers

- `u8` is one byte.
- `u32` is four bytes, unsigned, big-endian (the most significant byte first).
- `bytes32` is 32 bytes, in order.

A program that adds or multiplies `u32` values (for example `5 + 9 * k` in section 5) must compute the result with at least 64 bits.

This format sets no limit on the number of members, nodes or label bytes, other than the range of a `u32`. A chain can have its own limits on the size of data (section 12.3).

## 3. Labels

A label is a sequence of bytes. It is stored in the spelling that BendTT text gives it, with every prefix that Bend writes before a dot. For example, the label of the BendTT text `.Color.Red` is the 9 bytes `Color.Red`. The label of the BendTT text `()` is the 2 bytes `()` (`0x28 0x29`; refer to lines 655 to 665 and 778 to 779).

A label is written in a node as its length and then its bytes:

```
label := length:u32 ‖ bytes[length]
```

The **label hash** of a label is keccak256 of its bytes, without the length. Two labels are equal when their label hashes are equal. Some label hashes, for reference:

| Label bytes | Label hash |
| --- | --- |
| `()` | `861731d50c3880a2ca1994d5ec287b94b2f4bd832a67d3e41c08177bdd5674fe` |
| `Zero` | `3983b4460d01879651d35150379070ca757b73fbb4d27d8b95411fbe423d6c71` |
| `Succ` | `e72ba0b6e99c265e3bd152b67d9228743addf7b083f0bc95a51269b8cc0b3b4c` |

The **short name** of a label is the part of its bytes after the last dot (byte `0x2E`). If the label has no dot, its short name is the whole label. Examples: the short name of `Color.Red` is `Red`; the short name of `A.B.C` is `C`; the short name of `()` is `()`; the short name of `A.` is empty.

The format does not check the bytes of a label. It accepts an empty label, bytes outside the characters that the BendTT parser reads as a name (lines 637 to 638), and a label that is not valid UTF-8. An `Enu` node can hold the same label two times. BendTT text cannot express these cases, so a tool that shows a form as BendTT text must mark them.

## 4. Nodes

### 4.1 Tags and fields

Each node starts with one tag byte. The fields that follow the tag depend on the tag:

| Tag | Kind | BendTT text | Fields after the tag | Children, in order |
| --- | --- | --- | --- | --- |
| `0x00` | `Var` | a bound name | index:u32 | none |
| `0x01` | `Ref` by key | a definition's name | key:bytes32 | none |
| `0x02` | `Ann` | `{x : T}` | x:d ‖ T:d | x, T |
| `0x03` | `Let` | `!q k = v; f` | q:u8 ‖ v:d ‖ f:d | v, f |
| `0x04` | `Typ` | `*(q)`, `*1`, `*2` | q:d | q |
| `0x05` | `Min` | `(a <&> b)` | a:d ‖ b:d | a, b |
| `0x06` | `All` | `∀q k : A -> B` | q:u8 ‖ A:d ‖ B:d | A, B |
| `0x07` | `Lam` | `λq k => f` | q:u8 ‖ f:d | f |
| `0x08` | `App` | `(f q x)` | q:u8 ‖ f:d ‖ x:d | f, x |
| `0x09` | `Sig` | `Σq k : A -> B` | q:u8 ‖ A:d ‖ B:d | A, B |
| `0x0A` | `Tup` | `(q a, b)` | q:u8 ‖ a:d ‖ b:d | a, b |
| `0x0B` | `Prj` | `λ{(,): h}` | h:d | h |
| `0x0C` | `Enu` | `<k, ...>` | count:u32 ‖ count labels | none |
| `0x0D` | `Lab` | `.k` or `()` | one label | none |
| `0x0E` | `Mat` | `λ{.k: h; m}` | h:d ‖ m:d ‖ one label | h, m |
| `0x0F` | `Efq` | `λ{}` | none | none |
| `0x10` | `Eql` | `{a == b : T}` | a:d ‖ b:d ‖ T:d | a, b, T |
| `0x11` | `Rfl` | `{==}` | none | none |
| `0x12` | `Rwt` | `%e : x, h => P; f` | e:d ‖ P:d ‖ f:d | e, P, f |
| `0x13` | `Ref` to a member | a definition's name | position:u32 | none |

In this table:

- `q:u8` is a quantity: `0x00` for `Q0`, `0x01` for `Q1`, `0x02` for `Q2` (lines 70 to 72). No other value is valid.
- `x:d` is a **child distance**, a `u32` (section 4.2).
- `index:u32` of `Var` is the de Bruijn index of the variable, as in the kernel: 0 is the variable of the nearest binder.
- `key:bytes32` of `Ref` by key is the key of a definition in another group that is already stored.
- `position:u32` of `Ref` to a member is the position of a member of the same group. It can be the position of the member that holds the node.
- The `Typ` child is a term. Bend writes `*1` for `Typ` of the label `Q1` and `*2` for `Typ` of the label `Q2` (lines 179 to 180). They are stored as a `Typ` node with a `Lab` child.

The kernel's `Ref` kind has two encodings: tag `0x01` and tag `0x13`. Every other kind has one tag. Tags `0x14` and `0x15` are reserved for two nodes that are never stored (section 11). All other tag values are not valid.

### 4.2 Children and child distances

The nodes of one term are written in **post-order**: first the nodes of each child, in the order of the table, then the node itself. So the node of a term comes after the nodes of all the terms below it, and the last node of a term is the node of the term itself. That node is the **root** of the term.

A child distance is the offset of the node that holds it, minus the offset of the root node of the child. Thus the root of the child is found at `o − d`, where `o` is the offset of the node and `d` is the distance. A child distance is always 1 or more, so no node can point to itself or to a node after it, and the nodes cannot form a loop. Each node is the child of at most one node: terms are trees, and no node is shared.

A child distance is relative. So the bytes of a term do not change when the term moves to another offset. Section 8 uses this property.

## 5. The group

A group is these bytes:

```
group   := version:u8 ‖ k:u32 ‖ member[k] ‖ nodes
member  := flags:u8 ‖ type:u32 ‖ body:u32
```

- `version` is `0x01`.
- `k` is the number of members. It is 1 or more.
- Member entry `p` starts at offset `5 + 9p`. `flags` is `0x00` for a definition that is not opaque and `0x01` for an opaque definition. `type` is the offset of the root node of the member's type. `body` is the offset of the root node of the member's body.
- The **node area** starts at offset `N0 = 5 + 9k` and continues to the last byte of the group. It holds, in this order: the nodes of the type of member 0, the nodes of the body of member 0, the nodes of the type of member 1, the nodes of the body of member 1, and so on to member `k − 1`.

A group holds no names of definitions or binders. A reference to a member of the same group is a tag `0x13` node with its position. A reference to a definition outside the group is a tag `0x01` node with its key. Bound variables are de Bruijn indices, as in the kernel, so binder names are not stored. A group holds the bytes of each label (section 3), so a different label gives a different group. Therefore, two books give the same groups when they differ only in whitespace, in comments, in the order of the definitions, or in names, if after the change each reference names the same definition and each variable has the same binder. This is true when no two definitions of a book have the same name, and each reached component has a canonical order (sections 8.3, 9 and 10).

The **range** of member `p` is the bytes from the first node of its type to the last byte of its body root node. The range of member 0 starts at `N0`. The range of member `p + 1` starts at the first byte after the range of member `p`.

## 6. Decoding

Decoding reads a group and either accepts it or refuses it with the code "decode" and a position `at`, which is an offset. The steps run in this order, and the first failure ends decoding. `L` is the number of bytes in the group.

1. If `L` is 0, or byte 0 is not `0x01`: refuse, `at = 0`.
2. If `L` is less than 5, or `k` (bytes 1 to 4) is 0: refuse, `at = 1`.
3. If `L` is less than `N0 = 5 + 9k`: refuse, `at = 5`.
4. For each `p` from 0 to `k − 1`: if the `flags` byte at offset `5 + 9p` is not `0x00` or `0x01`: refuse, `at = 5 + 9p`.
5. Read the nodes one after the other, from offset `N0` to offset `L`. Use a list `S` of offsets, empty at the start. For the node at offset `o`:
   1. If its tag is not one of `0x00` to `0x13`, the node is refused.
   2. If any of its bytes would be at offset `L` or later, the node is refused. For `Enu`, `Lab` and `Mat`, this applies to each length field and to each label's bytes.
   3. If it has a quantity byte and that byte is more than `0x02`, the node is refused.
   4. If it is a tag `0x13` node and its position is `k` or more, the node is refused.
   5. Let `c` be its number of children. If `S` has fewer than `c` entries, the node is refused. Otherwise remove the last `c` entries from `S`, and call them `r1` to `rc` in the order they had in `S`. If `o − rj` is not equal to child distance `j` for any `j`, the node is refused.
   6. Add `o` to the end of `S`. The next node starts at the first byte after this node.

   When a node is refused: refuse the group, `at = o`.
6. When no bytes are left: if `S` does not have exactly `2k` entries: refuse, `at = L`. Otherwise, for each `p` from 0 to `k − 1`: if entry `2p` of `S` is not the `type` field of member `p`: refuse, `at = 5 + 9p + 1`; if entry `2p + 1` of `S` is not the `body` field of member `p`: refuse, `at = 5 + 9p + 5`.

Step 5.5 compares `o − rj` with the distance, and does not compute `o − d`. Every `rj` is less than `o`, so the subtraction cannot go below zero.

When decoding accepts a group, each entry of `S` is the root of one tree, the trees fill the node area with no gap, and they are in the order that section 5 gives. No other bytes decode, so each list of members has exactly one encoding.

## 7. Live positions, callees and the reference graph

### 7.1 Live positions

These rules come from the kernel's live check, `Term.live` and `Term.tree` (lines 1382 to 1442). The live check reads only the live part of a body.

- The type of a member is dead.
- The root of the body of a member is live.
- A child of a dead node is dead.
- A child of a live node is live or dead as follows:
  - `Ann`: x is live; T is dead.
  - `Let`: v is live if q is not `Q0`; f is live.
  - `Lam`: f is live.
  - `App`: f is live; x is live if q is not `Q0`.
  - `Tup`: a is live if q is not `Q0`; b is live.
  - `Prj`: h is live.
  - `Mat`: h and m are live.
  - `Rwt`: e and f are live; P is dead.
  - `Min`: a and b are live.
  - `Typ`, `All`, `Sig` and `Eql`: every child is dead.

### 7.2 Callees

The **callees** of member `p` are the positions `q`, other than `p`, of the tag `0x13` nodes at live positions in the body of member `p`.

The kernel lets a live call name only an earlier definition, or its own definition with arguments that descend (`Term.called`, lines 1373 to 1379). So when a group passes the live check in some order, its callees form no cycle, and a callee always comes before its caller.

### 7.3 The reference graph

The **reference graph** of a group has one vertex for each member. It has an edge from member `p` to member `q` for each tag `0x13` node with position `q` in the type or the body of member `p`, live or dead. A node with position `p` in member `p` is an edge from `p` to `p`.

## 8. The canonical order of a group

### 8.1 One component

A group must be exactly one strongly connected component of the references of its definitions: every member must be reachable from every other member in the reference graph. A group of one member always satisfies this. So a definition that names none of the others is stored alone, and two definitions that do not name each other, directly or through other members, are never in one group.

### 8.2 Placeholder encoding

The **placeholder encoding** of member `p` is its `flags` byte followed by the bytes of its range, with the 4 position bytes of each tag `0x13` node in the range written as `0x00 0x00 0x00 0x00`. Because child distances are relative (section 4.2), the placeholder encoding of a member is the same at every position in the group.

Placeholder encodings are compared byte by byte, from the first byte. At the first byte that is different, the encoding with the smaller byte value is smaller. If one encoding is the start of the other, the shorter encoding is smaller.

### 8.3 Kahn's algorithm

The canonical order of a group is the order that Kahn's algorithm gives on its callees, with this choice at each step:

1. At the start, no member is placed.
2. A member that is not placed is **ready** when all its callees are placed.
3. The next member is the ready member with the smallest placeholder encoding. If two or more ready members share the smallest placeholder encoding, the placeholder encodings do not determine the next member. In that case, the group has no canonical order, and the group is **tied**. The members of a tied group can be different definitions, because the placeholder encoding does not record which member each tag `0x13` node names.
4. Repeat steps 2 and 3 until all members are placed. The member placed at step `i` (from 0) gets position `i`.

If at some step no member is ready, the callees form a cycle. Then the definitions fail the kernel's live check in every order, and the group has no canonical order.

### 8.4 The check of a given order

A program that receives a group checks its order with the bytes of the group only, in at most about `k²` comparisons of placeholder encodings. Let `C(p)` be the callees of member `p`. For each `i` from 0 to `k − 1`, in order:

1. If `C(i)` holds a position `i` or more: refuse with "not canonical", `at = i`.
2. Set `tied` to false. For each `j` from `i + 1` to `k − 1`, in order, when every position in `C(j)` is less than `i`:
   - if the placeholder encoding of `j` is smaller than that of `i`: refuse with "not canonical", `at = i`;
   - if the two placeholder encodings are equal: set `tied` to true.

   After the loop over `j`, if `tied` is true: refuse with "tied", `at = i`.

At step `i`, the members at positions 0 to `i − 1` are the placed members, and a member `j > i` whose callees are all below `i` is ready. So the check accepts a group if and only if its order is the order of section 8.3. Checking all ready `j > i` for a smaller placeholder encoding before refusing with "tied" ensures that section 8.4 gives the same refusal code and position as section 8.3, regardless of how the remaining members are ordered. At the step `i` where the check refuses, the code depends only on member `i` and the set of ready members: "not canonical" when member `i` is not ready, or when a ready member has a smaller placeholder encoding than member `i`; otherwise "tied", when another ready member has the same placeholder encoding as member `i`. No tied group is ever accepted: if the check does not already refuse the group with "not canonical", then when the first of the tied smallest ready members is placed at step `i`, the other one is still ready and step 2 refuses the group with "tied".

For example, let a group have three members with no callees, and let `A` and `B` be placeholder encodings with `A` smaller than `B`. The order `[A, B, B]` is refused with "tied", `at = 1`. The orders `[B, A, B]` and `[B, B, A]` are refused with "not canonical", `at = 0`, because member 0 is not the ready member with the smallest placeholder encoding.

## 9. Keys

The **group hash** is keccak256 of all the bytes of the group, from offset 0 to offset `L − 1`.

The **key** of member `p` is:

```
key(p) = keccak256(groupHash ‖ p:u32)
```

The input is 36 bytes: the 32 bytes of the group hash, then `p` as a `u32`. A group of one member uses the same formula, with `p = 0`.

A key depends only on the bytes of the group. When a component has a canonical order (section 8.3), the bytes of its group depend only on its definitions and on the keys of the definitions that they name outside the group (section 10). Here a definition consists of its type, its body and its opaque flag, including the bytes of each label and the member identified by each reference to a member. When a component has no canonical order (for example, a tied component), an encoder orders its members by another rule, such as the order of the book. In that case, the bytes and the keys of its group can change with that rule. A reference names the first definition with its name (section 10, step 1). Therefore, when two definitions of a book have the same name, a different order of the definitions can change which definition a reference names.

Therefore, changing the order of the definitions or changing names in a book does not change any key, if after the change each reference names the same definition and each variable has the same binder. This is true when no two definitions of the book have the same name, and each reached component has a canonical order. A store refuses a group that has no canonical order (section 12.1, check 6) and a group that names a key that is not stored (check 3). So a key that a store holds never comes from a component that has no canonical order, or from a component that reaches such a component.

## 10. From a book to groups

This section tells an encoder how to write the groups for one definition of a book, the **entry**, and every definition that the entry reaches.

1. **Names.** A name in a reference means the first definition in the book with that name (`Book.table`, lines 108 to 110). If a reached reference names no definition, the book cannot be encoded.
2. **Reach.** The reached definitions are the entry and, again and again, every definition that a reached definition names in its type or in its body.
3. **Components.** Find the strongly connected components of the reached definitions, with an edge from a definition to each definition it names in its type or body. Each component becomes one group.
4. **Order of groups.** A group can be written only when every group that it names is written, because a reference outside the group holds that group's key. Among the groups that can be written next, write the one with the smallest group hash first, comparing the 32 bytes as in section 8.2. The list of groups in this order is the **form** of the entry.

   Two different components can give groups with equal bytes. Examples: two definitions with equal types, bodies and opaque flags, such as `A : *2 = <()>` and `B : *2 = <()>`; or two definitions that become equal when their references outside their components are written as keys. Groups with equal bytes are one group. The form holds that group once. Every reference to a definition of any of those components takes the key of the member at the same position of that one group. So the form of an entry never holds the same group two times.
5. **One group.** In a component, write every reference to a definition outside the component as a tag `0x01` node with its key, and every reference to a member as a tag `0x13` node. Find the canonical order of section 8.3 with the placeholder encodings. Then write the group (section 5), compute its group hash and the key of each member (section 9).

An encoder can write the group of a component that is tied, or that holds an opaque definition, so that a tool can show its bytes. A store refuses such a group (section 12).

## 11. Nodes that are never stored

An evaluator that runs a form uses two more node kinds. They are not among the 19 kinds of the kernel, and no group holds them. Decoding refuses their tags (section 6, step 5.1).

- The **lazy list** node (tag `0x14`) stands for the list of the run's inputs from one index to the end, as the run's list cells and list end.
- The **lazy number** node (tag `0x15`) holds one 256-bit unsigned number `n` and stands for Bend's natural number `n`, as `n` successors of zero.

The labels of these lists and numbers are values given to each run. `MACHINE.md` defines the run, how each of these nodes opens, and their labels.

## 12. The store

### 12.1 The checks of a store

A store accepts a group only if every check below passes. The checks run in this order, and the first failure is the refusal. A refusal has a code (a `u8`) and a position `at`. The numbers of the checks give their order. The refusal codes (the table after the list) are different numbers, and they do not give the order.

1. **Decode** (section 6). `at` is an offset.
2. **Opaque.** The first member `p`, in position order, whose `flags` is `0x01`. `at = p`. The kernel's evaluator `Term.wnf` never unfolds an opaque definition (line 889), but the call rule of the evaluation relation `Eval` unfolds every definition (line 1690). The refusal removes the case where the two differ.
3. **Unknown key.** The first tag `0x01` node, in offset order, whose key is not the key of a member of a stored group. `at` is the offset of that node.
4. **Not closed.** The first member `p`, in position order, whose body has a free variable. `at = p`. A `Var` node with index `i` is free when `i` is not less than the number of binders between it and the body root. A binder is counted when the path from the root goes into f of `Let`, B of `All`, f of `Lam` or B of `Sig` (one binder each), or into P of `Rwt` (two binders). This is the kernel's check `Term.ren Nat.succ d.v == d.v` (line 1452). The type is not checked.
5. **Not canonical, one component** (section 8.1). The smallest position `p` such that member `p` is not reachable from member 0, or member 0 is not reachable from member `p`, in the reference graph. `at = p`.
6. **Not canonical** and **tied** (section 8.4). `at` is the position `i` of section 8.4.
7. **Not live.** The first member `p`, in position order, whose body fails the kernel's live check: `Term.tree` with the guard `⟨book, p, [], [], []⟩` on its body (lines 1453 to 1454). Section 12.2 lists every part of the kernel that this check uses. `at = p`. In `Term.called`, the index of a callee is found as follows: a tag `0x01` reference has an index less than every member, so a live call to it is always allowed; a tag `0x13` reference has the index given by its position. So a live call to a member at a position after `p` fails, and a live call to member `p` itself must have arguments that descend.

The order is important when a group fails more than one check. The first failing check in the order above gives the refusal, whatever its code. Examples (section 15 gives more):

- A group with an opaque member that also names a key that is not stored is refused with "opaque" (check 2), and not with "unknown key" (check 3).
- A group in which member 0 makes a live call to member 1 fails check 6 (step 1 of section 8.4) and check 7. It is refused with "not canonical", `at = 0`, and not with "not live".

Check 7 is the last check because the live check reads member positions (`Term.called`, line 1377). Its answer has a meaning only when the order of the members is known to be canonical.

The refusal codes:

| Code | Name | Check | `at` |
| --- | --- | --- | --- |
| 1 | decode | 1 | an offset (section 6) |
| 2 | unknown key | 3 | the offset of the first tag `0x01` node, in offset order, whose key is not stored |
| 3 | not closed | 4 | a member position |
| 4 | not live | 7 | a member position |
| 5 | opaque | 2 | a member position |
| 6 | not canonical | 5 or 6 | a member position: for check 5, the smallest position of a member that is not reachable from member 0, or from which member 0 is not reachable; for check 6, the position `i` of section 8.4 |
| 7 | tied | 6 | a member position: the position `i` of section 8.4 |

A set of test vectors for a store has, for each pair of checks whose order changes the refusal, a group that fails both checks.

The store does not run the kernel's type check, so a stored definition can be ill-typed. The types are stored and are part of the key, so any tool can run the kernel's type check on stored definitions.

Each group can name only keys that are already stored. So the stored groups have a topological order: a group comes after every group that it names. The live check of the kernel uses an order of definitions. For stored definitions, that order is the order of storing, and inside one group the canonical order of section 8.

### 12.2 The work of the checks

A store that copies the kernel's functions as they are written can do much more work than the checks require. This section tells how to get the same answers with less work. Each method gives the same answer as the kernel's function for every group.

**The parts of the kernel that the live check uses.** Check 7 uses these definitions of `bendtt.lean`, and no other definition of that file:

- the types `Quan` (lines 70 to 72), `Term` (lines 74 to 94) and `Arg` (line 126);
- `Quan.live` (lines 162 to 164) and `Quan.allows` (lines 200 to 203);
- `Tag` and `Guard` (lines 139 to 148);
- `Term.unspine` (lines 277 to 279) and `Term.takes` (lines 282 to 287);
- `Guard.bind` and `Guard.next` (lines 496 to 506);
- `Term.uses` (lines 1256 to 1285);
- `Pat`, `Pat.ins`, `Guard.pat` and `Guard.at` (lines 1289 to 1312);
- `Pat.cmp`, `Pat.fields` and `Pat.visit` (lines 1314 to 1354);
- `Arg.cmp` and `Arg.descend` (lines 1356 to 1370);
- `Term.called` (lines 1373 to 1379), with the index of a callee as check 7 gives it in place of `Book.index` (lines 470 to 471);
- `Term.live` (lines 1382 to 1416) and `Term.tree` (lines 1419 to 1442);
- the call in `Def.check` (lines 1453 to 1454), with `Res` (line 135) and `Res.need` (lines 1034 to 1035). This call reads only the body `d.v` of the definition (`Def`, lines 100 to 105). Check 7 does not read the book of the guard (`Book`, lines 114 to 117), because check 7 provides the index of a callee in place of `Book.index`;
- from the Lean library, besides its functions on lists, options and `Except`, `Ordering.then`: `eq.then o` is `o`, and `lt.then o` and `gt.then o` are `lt` and `gt`.

**The use counts.** `Term.live` and `Term.tree` compute `Term.uses f 0` again at each `Lam` and each `Let` that they read (lines 1391, 1396 and 1422). Done that way, the work is the number of nodes times the number of binders above them. One walk of the body gives every count:

1. The nodes that `Term.uses` reads below a binder are the live positions of section 7.1 below it. These are also the positions that `Term.live` and `Term.tree` read. On a path from the body root to a live position, every binder is the `f` of a `Lam` or the `f` of a `Let`, because the other binders (the `B` of `All` and `Sig`, and the `P` of `Rwt`) are at dead positions.
2. Walk the live positions of the body once. Keep a stack with one counter for each `Lam` and `Let` on the path from the body root, the nearest binder at the top. Push a counter set to 0 when the walk goes into the `f` of a `Lam` or of a `Let`. Do not push one for the `v` of a `Let`.
3. At a `Var` node with index `i`, add 1 to the counter `i` places below the top of the stack (`i = 0` is the top counter). Check 4 has passed, so the stack has more than `i` counters. A counter can stop at 2, because `Quan.allows` reads only whether the count is 0, 1, or 2 or more (lines 200 to 203).
4. When the walk leaves the `f` of a binder with quantity `q`, remove its counter `c`. The binder passes the use check if `Quan.allows q c` is true.

This walk visits each node one time.

**The descent of a call.** In one evaluation of `Term.called`, the guard `g` does not change. There, `Pat.cmp g j p π x` and `Pat.fields g j p π x` depend only on the column `j`, the path `π` and the argument `x`: the pattern `p` is always the part of `Guard.pat g j` at the path `π`, because `Pat.fields` and `Pat.visit` pass down the parts of `p` with the steps that they add to `π`. `Pat.visit` calls `Pat.cmp` again on the same whole argument at deeper paths, so if each result is computed again, the work can grow exponentially with the depth of a column's pattern. A store keeps the `Pat.cmp` result for each `(j, π, x)`, where `x` is identified by the offset of its root node, for the time of one evaluation of `Term.called` (and may keep `Pat.fields` results in a separate table of the same keys). Then it computes each result one time.

### 12.3 Groups that pass the checks but cannot be kept

A chain sets a cap on the size of contract code and a gas limit for one transaction. A group that passes every check, but whose code (section 12.4) is larger than the chain's cap, or whose `store` transaction runs out of gas, is not refused with a code of section 12.1. The store's call reverts with its error `NotCreated` (when the CREATE2 fails) or runs out of gas, and nothing is stored. The code of a group is 1 byte longer than the group. So on a chain whose cap on code is 98,304 bytes, the largest group that can be kept has 98,303 bytes.

A program that runs the checks off the chain does not read these limits from a chain. It reports the size of the group's code against a cap that its caller gives, as a warning. The warning is not a refusal code.

### 12.4 The code of a stored group

A store keeps a group as the runtime code of a contract. That code is the byte `0x00` followed by all the bytes of the group. Its length is `R = L + 1`, where `L` is the number of bytes in the group. A call to the code stops at its first byte (`0x00` is the instruction STOP). A reader reads the group from byte 1 of the code.

The store makes the contract with the instruction CREATE2. The salt is the group hash (section 9). The creation code is the **loader** followed by the runtime code:

```
creation = loader(R) ‖ 0x00 ‖ group
loader(R) = 0x63 ‖ R:u32 ‖ 0x80 ‖ 0x60 0x0e ‖ 0x60 0x00 ‖ 0x39 ‖ 0x60 0x00 ‖ 0xf3
```

The loader is 14 bytes:

| Offset | Bytes | Instruction | Stack after it, top first |
| --- | --- | --- | --- |
| 0 | `63` `R:u32` | PUSH4 `R` | `R` |
| 5 | `80` | DUP1 | `R`, `R` |
| 6 | `60 0e` | PUSH1 14 | `14`, `R`, `R` |
| 8 | `60 00` | PUSH1 0 | `0`, `14`, `R`, `R` |
| 10 | `39` | CODECOPY: copy `R` bytes of the creation code from offset 14 to memory offset 0 | `R` |
| 11 | `60 00` | PUSH1 0 | `0`, `R` |
| 13 | `f3` | RETURN: the `R` bytes at memory offset 0 become the runtime code | |

`R` is written as a `u32` (section 2), so the loader can hold the length of every group whose `R` is in the range of a `u32`. A chain's cap on code is much smaller (section 12.3).

The address of the code of a group, for a store at the 20-byte address `store`, is the last 20 bytes of

```
keccak256(0xff ‖ store ‖ groupHash ‖ keccak256(creation))
```

This is the address rule of CREATE2. The value `keccak256(creation)` depends only on the group. So any program can compute the address of a group's code from the group and the store's address, without the chain. A set of test vectors gives, for each group, `keccak256(creation)`, and states the store address for which it gives the code addresses.

## 13. Worked example 1: a group of two members

This book defines Bend's natural numbers as a pair of a label and its arms:

```
Nat.arms : ∀x0 : <Zero, Succ> -> *(.Q2) =
  λ{.Zero: <()>; λ{.Succ: Σx0 : Nat -> <()>; λ{}}}

Nat : *(.Q2) =
  Σx0 : <Zero, Succ> -> (Nat.arms x0)
```

`Nat.arms` names `Nat` in its body, and `Nat` names `Nat.arms` in its body. So the two definitions are one component and one group.

**Callees.** In `Nat.arms`, the reference to `Nat` is under a `Sig`, so it is dead. In `Nat`, the whole body is a `Sig`, so the reference to `Nat.arms` is dead. Neither member has a callee, so both are ready at step 0.

**Order.** The placeholder encoding of `Nat.arms` starts `00 0c` (its flags, then the `Enu` node, the first node of its type). The placeholder encoding of `Nat` starts `00 0d` (its flags, then the `Lab` node `Q2`, the first node of its type). `0x0c` is less than `0x0d`, so `Nat.arms` is at position 0 and `Nat` is at position 1.

Placeholder encoding of `Nat.arms`:

```
000c00000002000000045a65726f00000004537563630d0000000251320400000007060100000021000000050c0000000100000002282913000000000c000000010000000228290901000000100000000b0f0e0000000b0000000100000004537563630e0000003700000011000000045a65726f
```

Placeholder encoding of `Nat`:

```
000d00000002513204000000070c00000002000000045a65726f00000004537563631300000000000000000008010000000a000000050901000000290000000a
```

**Bytes.** The group is 201 bytes. `N0 = 5 + 9 × 2 = 23`.

| Offset | Bytes | Meaning |
| --- | --- | --- |
| 0 | `01` | version |
| 1 | `00000002` | k = 2 |
| 5 | `00 00000038 00000079` | member 0 (`Nat.arms`): not opaque, type root 56, body root 121 |
| 14 | `00 00000091 000000bf` | member 1 (`Nat`): not opaque, type root 145, body root 191 |
| 23 | `0c 00000002 00000004 5a65726f 00000004 53756363` | `Enu` `<Zero, Succ>` |
| 44 | `0d 00000002 5132` | `Lab` `Q2` |
| 51 | `04 00000007` | `Typ`, child at 51 − 7 = 44 |
| 56 | `06 01 00000021 00000005` | `All` Q1, A at 23, B at 51 (type root of member 0) |
| 66 | `0c 00000001 00000002 2829` | `Enu` `<()>` |
| 77 | `13 00000001` | reference to member 1 (`Nat`) |
| 82 | `0c 00000001 00000002 2829` | `Enu` `<()>` |
| 93 | `09 01 00000010 0000000b` | `Sig` Q1, A at 77, B at 82 |
| 103 | `0f` | `Efq` |
| 104 | `0e 0000000b 00000001 00000004 53756363` | `Mat` `Succ`, h at 93, m at 103 |
| 121 | `0e 00000037 00000011 00000004 5a65726f` | `Mat` `Zero`, h at 66, m at 104 (body root of member 0) |
| 138 | `0d 00000002 5132` | `Lab` `Q2` |
| 145 | `04 00000007` | `Typ`, child at 138 (type root of member 1) |
| 150 | `0c 00000002 00000004 5a65726f 00000004 53756363` | `Enu` `<Zero, Succ>` |
| 171 | `13 00000000` | reference to member 0 (`Nat.arms`) |
| 176 | `00 00000000` | `Var` 0 |
| 181 | `08 01 0000000a 00000005` | `App` Q1, f at 171, x at 176 |
| 191 | `09 01 00000029 0000000a` | `Sig` Q1, A at 150, B at 181 (body root of member 1) |

The whole group:

```
01000000020000000038000000790000000091000000bf0c00000002000000045a65726f00000004537563630d0000000251320400000007060100000021000000050c0000000100000002282913000000010c000000010000000228290901000000100000000b0f0e0000000b0000000100000004537563630e0000003700000011000000045a65726f0d00000002513204000000070c00000002000000045a65726f00000004537563631300000000000000000008010000000a000000050901000000290000000a
```

**Keys.**

```
group hash   d9a8720a7ff6db0de153a702f403f3b1e10ba1371ad55d3b47d7157a50eeb3f8
key(0)       48a50f1e6a96e7806b3136b09211281548fad43806841f7def965d2d6e3e433f   Nat.arms
key(1)       84c09c0340b0fe6894646c56c13345024a439b66425bf891e4c486c8f20202e9   Nat
```

**The other order.** The same two members with `Nat` at position 0 and `Nat.arms` at position 1 give these 201 bytes:

```
0100000002000000001e0000004c0000000077000000b80d00000002513204000000070c00000002000000045a65726f00000004537563631300000001000000000008010000000a000000050901000000290000000a0c00000002000000045a65726f00000004537563630d0000000251320400000007060100000021000000050c0000000100000002282913000000000c000000010000000228290901000000100000000b0f0e0000000b0000000100000004537563630e0000003700000011000000045a65726f
```

A store refuses them with "not canonical", `at = 0`: at step 0, `Nat.arms` is ready and its placeholder encoding is smaller than that of `Nat`.

## 14. Worked example 2: a recursive definition

This book adds one recursive definition to the book of example 1:

```
Nat.double : ∀x0 : Nat -> Nat =
  λ{(,): λ{.Zero: λ{(): (.Zero, ()); λ{}}; λ{.Succ: λ{(,): λx0 => λ{(): (.Succ, ((.Succ, ((Nat.double x0), ())), ())); λ{}}}; λ{}}}}
```

`Nat.double` names `Nat` and itself. `Nat` does not name `Nat.double`. So the form of the entry `Nat.double` has two groups: first the group of example 1, then a group with the one member `Nat.double`. Its two references to `Nat` are tag `0x01` nodes with key(1) of example 1. Its reference to itself is a tag `0x13` node with position 0. That reference is the head of a live `App`, but a member is never its own callee, so the member has no callees.

**Bytes.** The group is 291 bytes. `N0 = 5 + 9 × 1 = 14`.

| Offset | Bytes | Meaning |
| --- | --- | --- |
| 0 | `01` | version |
| 1 | `00000001` | k = 1 |
| 5 | `00 00000050 0000011e` | member 0: not opaque, type root 80, body root 286 |
| 14 | `01 84c09c03...f20202e9` | reference by key to `Nat` (33 bytes) |
| 47 | `01 84c09c03...f20202e9` | reference by key to `Nat` (33 bytes) |
| 80 | `06 01 00000042 00000021` | `All` Q1, A at 14, B at 47 (type root) |
| 90 | `0d 00000004 5a65726f` | `Lab` `Zero` |
| 99 | `0d 00000002 2829` | `Lab` `()` |
| 106 | `0a 01 00000010 00000007` | `Tup` Q1, a at 90, b at 99 |
| 116 | `0f` | `Efq` |
| 117 | `0e 0000000b 00000001 00000002 2829` | `Mat` `()`, h at 106, m at 116 |
| 132 | `0d 00000004 53756363` | `Lab` `Succ` |
| 141 | `0d 00000004 53756363` | `Lab` `Succ` |
| 150 | `13 00000000` | reference to member 0 (`Nat.double`) |
| 155 | `00 00000000` | `Var` 0 |
| 160 | `08 01 0000000a 00000005` | `App` Q1, f at 150, x at 155 |
| 170 | `0d 00000002 2829` | `Lab` `()` |
| 177 | `0a 01 00000011 00000007` | `Tup` Q1, a at 160, b at 170 |
| 187 | `0a 01 0000002e 0000000a` | `Tup` Q1, a at 141, b at 177 |
| 197 | `0d 00000002 2829` | `Lab` `()` |
| 204 | `0a 01 00000011 00000007` | `Tup` Q1, a at 187, b at 197 |
| 214 | `0a 01 00000052 0000000a` | `Tup` Q1, a at 132, b at 204 |
| 224 | `0f` | `Efq` |
| 225 | `0e 0000000b 00000001 00000002 2829` | `Mat` `()`, h at 214, m at 224 |
| 240 | `07 01 0000000f` | `Lam` Q1, f at 225 |
| 246 | `0b 00000006` | `Prj`, h at 240 |
| 251 | `0f` | `Efq` |
| 252 | `0e 00000006 00000001 00000004 53756363` | `Mat` `Succ`, h at 246, m at 251 |
| 269 | `0e 00000098 00000011 00000004 5a65726f` | `Mat` `Zero`, h at 117, m at 252 |
| 286 | `0b 00000011` | `Prj`, h at 269 (body root) |

The whole group:

```
010000000100000000500000011e0184c09c0340b0fe6894646c56c13345024a439b66425bf891e4c486c8f20202e90184c09c0340b0fe6894646c56c13345024a439b66425bf891e4c486c8f20202e9060100000042000000210d000000045a65726f0d0000000228290a0100000010000000070f0e0000000b000000010000000228290d00000004537563630d00000004537563631300000000000000000008010000000a000000050d0000000228290a0100000011000000070a010000002e0000000a0d0000000228290a0100000011000000070a01000000520000000a0f0e0000000b0000000100000002282907010000000f0b000000060f0e000000060000000100000004537563630e0000009800000011000000045a65726f0b00000011
```

**Keys.**

```
group hash   d0f4a82b4d4f006b4fe58db012676854fc024430e7fbacef14a2ad23441987ee
key(0)       3245451766c90667404561cb0678a6d31eff0923db45922a6c1e5b5e8c6f0a0f   Nat.double
```

If the group of example 1 is not stored, a store refuses this group with "unknown key", `at = 14`, the offset of the first tag `0x01` node.

## 15. More refusals, for tests

Each item gives a group and the refusal that sections 6 and 12 give.

- The group of example 1 with byte 0 changed to `0x02`: "decode", `at = 0`.
- The group of example 1 without its last byte: "decode", `at = 191`. The last node starts at 191 and does not fit.
- The group of example 2 with byte 5 (the `flags` of member 0) changed to `0x01`, when the group of example 1 is stored: "opaque", `at = 0`.
- The same group, when the group of example 1 is not stored: "opaque", `at = 0`. It also fails check 3 ("unknown key", `at = 14`), but check 2 runs first.
- The group of "the other order" in example 1, with byte 5 (the `flags` of member 0) changed to `0x01`: "opaque", `at = 0`. It also fails check 6 ("not canonical", `at = 0`), but check 2 runs first.
- Two members, in one group: member 0 is `A : *2 = (B ())`, that is `App Q1 (Ref B) (Lab "()")`, and member 1 is `B : *2 = Σx0 : A -> <()>`. Member 0 makes a live call to member 1, which comes after it. So the group fails check 6 (step 1 of section 8.4) and check 7. It is refused with "not canonical", `at = 0`, because check 6 runs first. Its 95 bytes:

  ```
  0100000002000000001e0000002f0000000040000000550d000000025132040000000713000000010d00000002282908010000000c000000070d000000025132040000000713000000000c000000010000000228290901000000100000000b
  ```
- A group of one member with type `*2` and body `Var 0`: "not closed", `at = 0`. Its 31 bytes:

  ```
  010000000100000000150000001a0d00000002513204000000070000000000
  ```

- Two members, each of type `*2` with body `Σx0 : *2 -> <()>`, in one group. Neither names the other, so the group is not one component: "not canonical", `at = 1`. Its 113 bytes:

  ```
  0100000002000000001e0000003a000000004b000000670d00000002513204000000070d00000002513204000000070c000000010000000228290901000000100000000b0d00000002513204000000070d00000002513204000000070c000000010000000228290901000000100000000b
  ```

- Two members `A : *2 = Σx0 : B -> <()>` and `B : *2 = Σx0 : A -> <()>`, in one group. Their placeholder encodings are equal and both are ready at step 0: "tied", `at = 0`. Its 99 bytes:

  ```
  0100000002000000001e000000330000000044000000590d000000025132040000000713000000010c000000010000000228290901000000100000000b0d000000025132040000000713000000000c000000010000000228290901000000100000000b
  ```
