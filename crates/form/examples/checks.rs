//! Writes `vectors/checks.json`, the shared vectors of the store's checks
//! (FORMAT.md section 12.1), to the standard output. `scripts/checks.sh`
//! runs this program to write the file, and with `--check` compares the
//! file with its output.
//!
//! Each vector is described in [`DESCRIPTIONS`] in the format's own terms:
//! a small group, given by the terms of its members, and the changes that
//! make it invalid. For each vector the program:
//!
//! 1. writes the bytes of the group from the terms, as FORMAT.md sections 4
//!    and 5 give them;
//! 2. when the description also gives a BendTT book, encodes the book with
//!    the crate's encoder ([`form::encode_text`]) and stops with an error
//!    unless the group of the entry has the same bytes. A book can give
//!    only a group that the encoder writes: no free variable, no key of a
//!    group that is not in the book, members that are one component, in
//!    the encoder's order;
//! 3. applies the changes in order;
//! 4. computes the answer with the crate's own checks ([`form::check`]),
//!    with the keys of the `stored` lines taken as stored;
//! 5. checks that the answer agrees with the name of the vector (see
//!    "Names" below), and stops with an error when it does not.
//!
//! The output is the same for each run: the vectors in the order of
//! [`DESCRIPTIONS`], in the JSON layout of the file (two spaces for each
//! level, one field on each line).
//!
//! # The descriptions
//!
//! Blocks are separated by empty lines. A line that starts with `#` is a
//! comment. Every other line is `field: value`. The first line of a block
//! names it:
//!
//! - `key: <name>` with `value: 0x<64 hex digits>`: a name for a key.
//! - `group: <name>`: a named group, which a vector can use. After it is
//!   written, the key of its member `p` has the name `<name>.<p>`.
//! - `vector: <name>`: a vector of the file, with `note: <text>`.
//!
//! A group, and a vector that uses no named group, has these fields:
//!
//! - `member: <type> <body>`: the next member, by its two terms. The flags
//!   of every member are `0x00`.
//! - `book: <BendTT text>`: one line of a book (optional, repeated); with
//!   `entry: <name>`, the definition that the encoder starts from.
//!
//! A vector also has these fields, each optional:
//!
//! - `group: <name>`: the vector's group is that named group.
//! - `change: opaque <p>`: set the flags of member `p` to `0x01`.
//! - `change: byte <offset> <value>`: set one byte, both numbers decimal.
//! - `stored: <key>`: a key taken as stored, by its name or as `0x` and 64
//!   hex digits.
//!
//! A term is written with the kinds of FORMAT.md section 4.1:
//!
//! - `(Var i)`, `(Mem p)` (a tag `0x13` reference to member `p`) and
//!   `(Key k)` (a tag `0x01` reference, `k` as in `stored`);
//! - `(Ann x T)`, `(Let q v f)`, `(Typ q)`, `(Min a b)`, `(All q A B)`,
//!   `(Lam q f)`, `(App q f x)`, `(Sig q A B)`, `(Tup q a b)`, `(Prj h)`,
//!   `(Efq)`, `(Eql a b T)`, `(Rfl)`, `(Rwt e P f)`, with `q` one of `Q0`,
//!   `Q1`, `Q2`;
//! - `(Enu "k" ...)`, `(Lab "k")` and `(Mat "k" h m)`, with each label in
//!   double quotes;
//! - `*1` and `*2` for `(Typ (Lab "Q1"))` and `(Typ (Lab "Q2"))`, as Bend
//!   writes them.
//!
//! # Names
//!
//! - A name `A before B` is a group that fails check `A` and check `B`, and
//!   is refused by check `A`. `A` and `B` are among `decode`, `opaque`,
//!   `unknown key`, `not closed`, `one component`, `order`, `tied` and
//!   `not live`; `order` and `tied` are both check 6. The program checks
//!   that the refusal code is that of `A`, and that the group fails check
//!   `B` too: the group after its changes or, when it does not decode, the
//!   group before its last change. A name `A before B, <more>` is a variant
//!   of `A before B` (for example with a key stored): only its refusal code
//!   is checked.
//! - A name `live: <...>` is a group that passes checks 1 to 6: its answer
//!   is "accepted" or "not live".
//! - A name `accepted: <...>` is a group that the store accepts.

use std::collections::{BTreeMap, BTreeSet};
use std::process::ExitCode;

use form::check::{check_closed, check_component, check_keys, check_live, check_opaque, check_order};
use form::group::{VERSION, tag};
use form::{Code, Group, Key, Refusal, check, decode, encode_text, group_hash, hex, member_key, unhex};

/// The field `about` of the file.
const ABOUT: &str = "Groups with the answer of a store that runs the checks of FORMAT.md section 12.1. \"stored\" lists the keys taken as stored. \"code\" is the refusal code, or 0 when the store accepts the group; \"at\" is the position or offset of the refusal, and 0 when the store accepts it. A name \"A before B\" is a group that fails check A and check B, and is refused by check A.";

/// The vectors, in the order of the file. See the module documentation.
const DESCRIPTIONS: &str = r##"
key: k11
value: 0x1111111111111111111111111111111111111111111111111111111111111111

# FORMAT.md section 13: worked example 1.
group: ex13
book: Nat.arms : ∀x0 : <Zero, Succ> -> *(.Q2) = λ{.Zero: <()>; λ{.Succ: Σx0 : Nat -> <()>; λ{}}}
book: Nat : *(.Q2) = Σx0 : <Zero, Succ> -> (Nat.arms x0)
entry: Nat
member: (All Q1 (Enu "Zero" "Succ") *2) (Mat "Zero" (Enu "()") (Mat "Succ" (Sig Q1 (Mem 1) (Enu "()")) (Efq)))
member: *2 (Sig Q1 (Enu "Zero" "Succ") (App Q1 (Mem 0) (Var 0)))

# FORMAT.md section 13, "the other order". The encoder never writes it.
group: ex13-other-order
member: *2 (Sig Q1 (Enu "Zero" "Succ") (App Q1 (Mem 1) (Var 0)))
member: (All Q1 (Enu "Zero" "Succ") *2) (Mat "Zero" (Enu "()") (Mat "Succ" (Sig Q1 (Mem 0) (Enu "()")) (Efq)))

# FORMAT.md section 14: worked example 2. Its key ex13.1 is Nat.
group: ex14
book: Nat.arms : ∀x0 : <Zero, Succ> -> *(.Q2) = λ{.Zero: <()>; λ{.Succ: Σx0 : Nat -> <()>; λ{}}}
book: Nat : *(.Q2) = Σx0 : <Zero, Succ> -> (Nat.arms x0)
book: Nat.double : ∀x0 : Nat -> Nat = λ{(,): λ{.Zero: λ{(): (.Zero, ()); λ{}}; λ{.Succ: λ{(,): λx0 => λ{(): (.Succ, ((.Succ, ((Nat.double x0), ())), ())); λ{}}}; λ{}}}}
entry: Nat.double
member: (All Q1 (Key ex13.1) (Key ex13.1)) (Prj (Mat "Zero" (Mat "()" (Tup Q1 (Lab "Zero") (Lab "()")) (Efq)) (Mat "Succ" (Prj (Lam Q1 (Mat "()" (Tup Q1 (Lab "Succ") (Tup Q1 (Tup Q1 (Lab "Succ") (Tup Q1 (App Q1 (Mem 0) (Var 0)) (Lab "()"))) (Lab "()"))) (Efq)))) (Efq))))

# FORMAT.md section 15: the group "live call". The encoder writes the
# other order, the canonical one.
group: live-call
member: *2 (App Q1 (Mem 1) (Lab "()"))
member: *2 (Sig Q1 (Mem 0) (Enu "()"))

# FORMAT.md section 15: the group "not closed".
group: not-closed
member: *2 (Var 0)

# FORMAT.md section 15: the group "not one component".
group: not-one-component
member: *2 (Sig Q1 *2 (Enu "()"))
member: *2 (Sig Q1 *2 (Enu "()"))

# FORMAT.md section 15: the group "tied".
group: tied
book: A : *2 = Σx0 : B -> <()>
book: B : *2 = Σx0 : A -> <()>
entry: A
member: *2 (Sig Q1 (Mem 1) (Enu "()"))
member: *2 (Sig Q1 (Mem 0) (Enu "()"))

# For each pair of checks whose order changes the refusal, a group that
# fails both (FORMAT.md section 12.1).

vector: decode before opaque
note: Section 14 example with member 0 opaque and byte 290 set to 0: the Prj node at 286 reads a wrong child distance.
group: ex14
change: opaque 0
change: byte 290 0

vector: decode before unknown key
note: Section 14 example with byte 290 set to 0, and section 13 example not stored.
group: ex14
change: byte 290 0

vector: opaque before unknown key
note: Section 14 example with member 0 opaque; the key it names is not stored.
group: ex14
change: opaque 0

vector: opaque before unknown key, key stored
note: Section 14 example with member 0 opaque; the key it names is stored.
group: ex14
change: opaque 0
stored: ex13.1

vector: opaque before not closed
note: Section 15 group "not closed" with member 0 opaque.
group: not-closed
change: opaque 0

vector: opaque before not closed, other member
note: Member 0 is open and member 1 is opaque.
member: *2 (Var 0)
member: *2 (Enu "a")
change: opaque 1

vector: opaque before one component
note: Section 15 group "not one component" with member 0 opaque.
group: not-one-component
change: opaque 0

vector: opaque before order
note: Section 13 example in the other order, with member 0 opaque.
group: ex13-other-order
change: opaque 0

vector: opaque before tied
note: Section 15 group "tied" with member 0 opaque.
group: tied
change: opaque 0

vector: opaque before not live
note: One opaque member, body: lambda Q1 x => (x, x).
book: F : *2 = λx => (x, x)
entry: F
member: *2 (Lam Q1 (Tup Q1 (Var 0) (Var 0)))
change: opaque 0

vector: unknown key before not closed
note: One member: type a key that is not stored, body Var 0.
member: (Key k11) (Var 0)

vector: unknown key before one component
note: Two members that do not name each other; the body of member 1 is a key that is not stored.
member: *2 (Enu "a")
member: *2 (Key k11)

vector: unknown key before order
note: Member 0 makes a live call to member 1; the type of member 0 is a key that is not stored.
member: (Key k11) (App Q1 (Mem 1) (Lab "()"))
member: *2 (Sig Q1 (Mem 0) (Enu "()"))

vector: unknown key before tied
note: Two members with equal placeholder encodings; the type of each is a key that is not stored.
member: (Key k11) (Sig Q1 (Mem 1) (Enu "()"))
member: (Key k11) (Sig Q1 (Mem 0) (Enu "()"))

vector: unknown key before not live
note: One member: lambda Q1 x => (x, (x, k)), with a key k that is not stored.
member: *2 (Lam Q1 (Tup Q1 (Var 0) (Tup Q1 (Var 0) (Key k11))))

vector: not closed before one component
note: Two members that do not name each other; the body of member 0 is Var 0.
member: *2 (Var 0)
member: *2 (Efq)

vector: not closed before one component, other member
note: Two members that do not name each other; the body of member 1 is Var 0.
member: *2 (Enu "a")
member: *2 (Var 0)

vector: not closed before order
note: Member 0 makes a live call to member 1; the body of member 1 has a free Var 0.
member: *2 (App Q1 (Mem 1) (Lab "()"))
member: *2 (Tup Q1 (Var 0) (Sig Q1 (Mem 0) (Enu "()")))

vector: not closed before tied
note: Two members with equal placeholder encodings; both bodies have a free Var 0.
member: *2 (Tup Q1 (Var 0) (Sig Q1 (Mem 1) (Enu "()")))
member: *2 (Tup Q1 (Var 0) (Sig Q1 (Mem 0) (Enu "()")))

vector: not closed before not live
note: One member: (f .a, Var 0), with a free Var 0 and a call of itself that does not descend.
member: *2 (Tup Q1 (App Q1 (Mem 0) (Lab "a")) (Var 0))

vector: one component before order
note: Section 15 group "not one component": the two members are also tied.
group: not-one-component

vector: one component before not live
note: Two members that do not name each other; member 0 is lambda Q1 x => (x, x).
member: *2 (Lam Q1 (Tup Q1 (Var 0) (Var 0)))
member: *2 (Enu "a")

vector: order before not live
note: Section 15 group "live call": member 0 makes a live call to member 1.
group: live-call

vector: tied before not live
note: Two members with equal placeholder encodings, each lambda Q1 x => (x, (x, S)) where S names the other member at a dead position.
book: A : *2 = λx => (x, (x, Σy : B -> <()>))
book: B : *2 = λx => (x, (x, Σy : A -> <()>))
entry: A
member: *2 (Lam Q1 (Tup Q1 (Var 0) (Tup Q1 (Var 0) (Sig Q1 (Mem 1) (Enu "()")))))
member: *2 (Lam Q1 (Tup Q1 (Var 0) (Tup Q1 (Var 0) (Sig Q1 (Mem 0) (Enu "()")))))

# Check 7, the live check (FORMAT.md section 12.2): groups that pass
# checks 1 to 6.

vector: live: lambda Q1 x => x
note: One member of type *2.
book: F : *2 = λx => x
entry: F
member: *2 (Lam Q1 (Var 0))

vector: live: lambda Q1 x => (x, x)
note: One member of type *2.
book: F : *2 = λx => (x, x)
entry: F
member: *2 (Lam Q1 (Tup Q1 (Var 0) (Var 0)))

vector: live: lambda Q2 x => (x, x)
note: One member of type *2.
book: F : *2 = λ+x => (x, x)
entry: F
member: *2 (Lam Q2 (Tup Q1 (Var 0) (Var 0)))

vector: live: lambda Q0 x => x
note: One member of type *2.
book: F : *2 = λ-x => x
entry: F
member: *2 (Lam Q0 (Var 0))

vector: live: lambda Q0: the a of a Tup at Q0 is dead
note: One member of type *2.
book: F : *2 = λ-x => (-x, .a)
entry: F
member: *2 (Lam Q0 (Tup Q0 (Var 0) (Lab "a")))

vector: live: lambda Q0: the x of an App at Q0 is dead
note: One member of type *2.
book: F : *2 = λ-x => (.f -x)
entry: F
member: *2 (Lam Q0 (App Q0 (Lab "f") (Var 0)))

vector: live: lambda Q1: the T of Ann is dead
note: One member of type *2.
book: F : *2 = λx => {x : x}
entry: F
member: *2 (Lam Q1 (Ann (Var 0) (Var 0)))

vector: live: lambda Q0: Sig is dead
note: One member of type *2.
book: F : *2 = λ-x => Σy : x -> x
entry: F
member: *2 (Lam Q0 (Sig Q1 (Var 0) (Var 1)))

vector: live: lambda Q0: the P of Rwt is dead
note: One member of type *2.
book: F : *2 = λ-x => %.e : y, h => x; .f
entry: F
member: *2 (Lam Q0 (Rwt (Lab "e") (Var 2) (Lab "f")))

vector: live: lambda Q1: the two sides of Min add
note: One member of type *2.
book: F : *2 = λx => (x <&> x)
entry: F
member: *2 (Lam Q1 (Min (Var 0) (Var 0)))

vector: live: lambda Q1: e and f of Rwt add
note: One member of type *2.
book: F : *2 = λx => %x : y, h => .P; x
entry: F
member: *2 (Lam Q1 (Rwt (Var 0) (Lab "P") (Var 0)))

vector: live: lambda Q1: the arms of a match add
note: One member of type *2.
book: F : *2 = λx => λ{.a: x; λ{.b: x; λ{}}}
entry: F
member: *2 (Lam Q1 (Mat "a" (Var 0) (Mat "b" (Var 0) (Efq))))

vector: live: let Q1, used two times
note: One member of type *2.
book: F : *2 = !y = .a; (y, y)
entry: F
member: *2 (Let Q1 (Lab "a") (Tup Q1 (Var 0) (Var 0)))

vector: live: let Q2, used two times
note: One member of type *2.
book: F : *2 = !+y = .a; (y, y)
entry: F
member: *2 (Let Q2 (Lab "a") (Tup Q1 (Var 0) (Var 0)))

vector: live: let Q0, used
note: One member of type *2.
book: F : *2 = !-y = .a; y
entry: F
member: *2 (Let Q0 (Lab "a") (Var 0))

vector: live: v is not under the binder of its let
note: One member of type *2.
book: F : *2 = λx => !y = x; y
entry: F
member: *2 (Lam Q1 (Let Q1 (Var 0) (Var 0)))

vector: live: the x of lambda Q1 x => !1 y = x; x is used two times
note: One member of type *2.
book: F : *2 = λx => !y = x; x
entry: F
member: *2 (Lam Q1 (Let Q1 (Var 0) (Var 1)))

vector: live: the v of a let at Q0 is dead
note: One member of type *2.
book: F : *2 = λx => !-y = (x, x); .a
entry: F
member: *2 (Lam Q1 (Let Q0 (Tup Q1 (Var 0) (Var 0)) (Lab "a")))

vector: live: lambda Q1 x => lambda Q1 y => (x, x)
note: One member of type *2.
book: F : *2 = λx => λy => (x, x)
entry: F
member: *2 (Lam Q1 (Lam Q1 (Tup Q1 (Var 1) (Var 1))))

vector: live: lambda Q1 x => lambda Q1 y => (y, x)
note: One member of type *2.
book: F : *2 = λx => λy => (y, x)
entry: F
member: *2 (Lam Q1 (Lam Q1 (Tup Q1 (Var 0) (Var 1))))

vector: live: a lambda under Sig is not read
note: One member of type *2.
book: F : *2 = Σy : .A -> λx => (x, x)
entry: F
member: *2 (Sig Q1 (Lab "A") (Lam Q1 (Tup Q1 (Var 0) (Var 0))))

vector: live: a stored key at the top
note: One member of type *2.
member: *2 (Key k11)
stored: k11

vector: live: a call of a stored key
note: One member of type *2.
member: *2 (App Q1 (Key k11) (Lab "a"))
stored: k11

vector: live: itself at the top
note: One member of type *2.
book: F : *2 = F
entry: F
member: *2 (Mem 0)

vector: live: itself on a label
note: One member of type *2.
book: F : *2 = (F .a)
entry: F
member: *2 (App Q1 (Mem 0) (Lab "a"))

vector: live: lambda x => f x
note: One member of type *2.
book: F : *2 = λx => (F x)
entry: F
member: *2 (Lam Q1 (App Q1 (Mem 0) (Var 0)))

vector: live: itself under Ann at the head
note: One member of type *2.
book: F : *2 = ({F : *2} .a)
entry: F
member: *2 (App Q1 (Ann (Mem 0) *2) (Lab "a"))

vector: live: itself under Sig
note: One member of type *2.
book: F : *2 = Σy : F -> <()>
entry: F
member: *2 (Sig Q1 (Mem 0) (Enu "()"))

vector: live: itself as the x of an App at Q0
note: One member of type *2.
book: F : *2 = (.f -F)
entry: F
member: *2 (App Q0 (Lab "f") (Mem 0))

vector: live: a label at the head
note: One member of type *2.
book: F : *2 = (.a .b)
entry: F
member: *2 (App Q1 (Lab "a") (Lab "b"))

vector: live: a call of an earlier member
note: Member 1 calls member 0; member 0 names member 1 only in its type.
book: A : Σy : B -> <()> = <z>
book: B : *2 = (A .a)
entry: A
member: (Sig Q1 (Mem 1) (Enu "()")) (Enu "z")
member: *2 (App Q1 (Mem 0) (Lab "a"))

vector: live: the parts of a pair are not fields: f b
note: One member of type *2.
book: F : *2 = λ{(,): λa => λb => (F b)}
entry: F
member: *2 (Prj (Lam Q1 (Lam Q1 (App Q1 (Mem 0) (Var 0)))))

vector: live: the parts of a pair are not fields: f a
note: One member of type *2.
book: F : *2 = λ{(,): λa => λb => (F a)}
entry: F
member: *2 (Prj (Lam Q1 (Lam Q1 (App Q1 (Mem 0) (Var 1)))))

vector: live: f p, p the first field of S
note: One member of type *2.
book: F : *2 = λ{(,): λ{.S: λ{(,): λp => λu => (F p)}; λ{}}}
entry: F
member: *2 (Prj (Mat "S" (Prj (Lam Q1 (Lam Q1 (App Q1 (Mem 0) (Var 1))))) (Efq)))

vector: live: f u, u the rest of S
note: One member of type *2.
book: F : *2 = λ{(,): λ{.S: λ{(,): λp => λu => (F u)}; λ{}}}
entry: F
member: *2 (Prj (Mat "S" (Prj (Lam Q1 (Lam Q1 (App Q1 (Mem 0) (Var 0))))) (Efq)))

vector: live: f p .a: the first argument descends
note: One member of type *2.
book: F : *2 = λ{(,): λ{.S: λ{(,): λp => λu => (F p .a)}; λ{}}}
entry: F
member: *2 (Prj (Mat "S" (Prj (Lam Q1 (Lam Q1 (App Q1 (App Q1 (Mem 0) (Var 1)) (Lab "a"))))) (Efq)))

vector: live: f (S, (p, u)): the same value built again
note: One member of type *2.
book: F : *2 = λ{(,): λ{.S: λ{(,): λp => λu => (F (.S, (p, u)))}; λ{}}}
entry: F
member: *2 (Prj (Mat "S" (Prj (Lam Q1 (Lam Q1 (App Q1 (Mem 0) (Tup Q1 (Lab "S") (Tup Q1 (Var 1) (Var 0))))))) (Efq)))

vector: live: f (T, (p, u))
note: One member of type *2.
book: F : *2 = λ{(,): λ{.S: λ{(,): λp => λu => (F (.T, (p, u)))}; λ{}}}
entry: F
member: *2 (Prj (Mat "S" (Prj (Lam Q1 (Lam Q1 (App Q1 (Mem 0) (Tup Q1 (Lab "T") (Tup Q1 (Var 1) (Var 0))))))) (Efq)))

vector: live: a case tree applied to a variable passes its tag on
note: One member of type *2.
book: F : *2 = λx => (λ{(,): λ{.S: λ{(,): λp => λu => (F p)}; λ{}}} x)
entry: F
member: *2 (Lam Q1 (App Q1 (Prj (Mat "S" (Prj (Lam Q1 (Lam Q1 (App Q1 (Mem 0) (Var 1))))) (Efq))) (Var 0)))

vector: live: two case trees in a chain, f p z
note: One member of type *2.
book: F : *2 = λx => λz => (λ{(,): λ{.S: λ{(,): λp => λu => λw => (F p w)}; λ{}}} x z)
entry: F
member: *2 (Lam Q1 (Lam Q1 (App Q1 (App Q1 (Prj (Mat "S" (Prj (Lam Q1 (Lam Q1 (Lam Q1 (App Q1 (App Q1 (Mem 0) (Var 2)) (Var 0)))))) (Efq))) (Var 1)) (Var 0))))

vector: live: two case trees in a chain, f u z
note: One member of type *2.
book: F : *2 = λx => λz => (λ{(,): λ{.S: λ{(,): λp => λu => λw => (F u w)}; λ{}}} x z)
entry: F
member: *2 (Lam Q1 (Lam Q1 (App Q1 (App Q1 (Prj (Mat "S" (Prj (Lam Q1 (Lam Q1 (Lam Q1 (App Q1 (App Q1 (Mem 0) (Var 1)) (Var 0)))))) (Efq))) (Var 1)) (Var 0))))

vector: live: a let ends the case tree
note: One member of type *2.
book: F : *2 = λ{(,): λ{.S: λ{(,): !c = .a; λp => λu => (F p)}; λ{}}}
entry: F
member: *2 (Prj (Mat "S" (Prj (Let Q1 (Lab "a") (Lam Q1 (Lam Q1 (App Q1 (Mem 0) (Var 1)))))) (Efq)))

vector: live: two levels down
note: One member of type *2.
book: F : *2 = λ{(,): λ{.S: λ{(,): λ{(,): λ{.S: λ{(,): λa => λb => λc => (F a)}; λ{}}}}; λ{}}}
entry: F
member: *2 (Prj (Mat "S" (Prj (Prj (Mat "S" (Prj (Lam Q1 (Lam Q1 (Lam Q1 (App Q1 (Mem 0) (Var 2)))))) (Efq)))) (Efq)))

vector: live: two levels down, the rest
note: One member of type *2.
book: F : *2 = λ{(,): λ{.S: λ{(,): λ{(,): λ{.S: λ{(,): λa => λb => λc => (F b)}; λ{}}}}; λ{}}}
entry: F
member: *2 (Prj (Mat "S" (Prj (Prj (Mat "S" (Prj (Lam Q1 (Lam Q1 (Lam Q1 (App Q1 (Mem 0) (Var 1)))))) (Efq)))) (Efq)))

vector: live: a dead column, then a descent
note: One member of type *2.
book: F : *2 = λ-x => λ{(,): λ{.S: λ{(,): λp => λu => (F -x p)}; λ{}}}
entry: F
member: *2 (Lam Q0 (Prj (Mat "S" (Prj (Lam Q1 (Lam Q1 (App Q1 (App Q0 (Mem 0) (Var 2)) (Var 1))))) (Efq))))

vector: live: a dead argument in a live column
note: One member of type *2.
book: F : *2 = λ-x => λ{(,): λ{.S: λ{(,): λp => λu => (F -x -p)}; λ{}}}
entry: F
member: *2 (Lam Q0 (Prj (Mat "S" (Prj (Lam Q1 (Lam Q1 (App Q0 (App Q0 (Mem 0) (Var 2)) (Var 1))))) (Efq))))

vector: live: a second argument with no column
note: One member of type *2.
book: F : *2 = λx => (F x .a)
entry: F
member: *2 (Lam Q1 (App Q1 (App Q1 (Mem 0) (Var 0)) (Lab "a")))

vector: live: both arms descend
note: One member of type *2.
book: F : *2 = λ{(,): λ{.S: λ{(,): λp => λu => (F p)}; λ{.T: λ{(,): λp => λu => (F p)}; λ{}}}}
entry: F
member: *2 (Prj (Mat "S" (Prj (Lam Q1 (Lam Q1 (App Q1 (Mem 0) (Var 1))))) (Mat "T" (Prj (Lam Q1 (Lam Q1 (App Q1 (Mem 0) (Var 1))))) (Efq))))

vector: live: the second arm does not descend
note: One member of type *2.
book: F : *2 = λ{(,): λ{.S: λ{(,): λp => λu => (F p)}; λ{.T: λ{(,): λp => λu => (F u)}; λ{}}}}
entry: F
member: *2 (Prj (Mat "S" (Prj (Lam Q1 (Lam Q1 (App Q1 (Mem 0) (Var 1))))) (Mat "T" (Prj (Lam Q1 (Lam Q1 (App Q1 (Mem 0) (Var 0))))) (Efq))))

vector: live: the first arm does not descend
note: One member of type *2.
book: F : *2 = λ{(,): λ{.S: λ{(,): λp => λu => (F u)}; λ{.T: λ{(,): λp => λu => (F p)}; λ{}}}}
entry: F
member: *2 (Prj (Mat "S" (Prj (Lam Q1 (Lam Q1 (App Q1 (Mem 0) (Var 0))))) (Mat "T" (Prj (Lam Q1 (Lam Q1 (App Q1 (Mem 0) (Var 1))))) (Efq))))

# The worked examples, accepted.

vector: accepted: section 13 example
note: Nat.arms and Nat.
group: ex13

vector: accepted: section 14 example
note: Nat.double, with the section 13 example stored.
group: ex14
stored: ex13.1
"##;

fn main() -> ExitCode {
    match run() {
        Ok(text) => {
            print!("{text}");
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("checks: {e}");
            ExitCode::FAILURE
        }
    }
}

/// Builds every vector and returns the text of the file.
fn run() -> Result<String, String> {
    let mut keys: BTreeMap<String, Key> = BTreeMap::new();
    let mut groups: BTreeMap<String, Vec<u8>> = BTreeMap::new();
    let mut vectors: Vec<Vector> = Vec::new();
    let mut names: BTreeSet<String> = BTreeSet::new();
    for block in blocks(DESCRIPTIONS) {
        let (first, value) = block[0];
        match first {
            "key" => {
                let &[(field, text)] = &block[1..] else {
                    return Err(format!("key {value}: one line \"value: 0x...\" follows the name"));
                };
                if field != "value" {
                    return Err(format!("key {value}: a field {field} in place of value"));
                }
                let key =
                    key_literal(text).ok_or_else(|| format!("key {value}: {text} is not 0x and 64 hex digits"))?;
                keys.insert(value.to_string(), key);
            }
            "group" => {
                let base = Base::read(value, &block[1..], &keys)?;
                let bytes = base.bytes(value)?;
                let hash = group_hash(&bytes);
                for p in 0..base.members.len() {
                    let p = u32::try_from(p).map_err(|_| format!("group {value}: too many members"))?;
                    keys.insert(format!("{value}.{p}"), member_key(&hash, p));
                }
                groups.insert(value.to_string(), bytes);
            }
            "vector" => {
                if !names.insert(value.to_string()) {
                    return Err(format!("two vectors are named {value}"));
                }
                vectors.push(Vector::build(value, &block[1..], &keys, &groups)?);
            }
            other => return Err(format!("a block starts with {other}: one of key, group or vector")),
        }
    }
    if vectors.is_empty() {
        return Err("no vector".to_string());
    }
    Ok(json(&vectors))
}

/// The blocks of the descriptions: the `field: value` lines of each, with
/// comments and empty blocks left out.
fn blocks(text: &str) -> Vec<Vec<(&str, &str)>> {
    let mut out: Vec<Vec<(&str, &str)>> = vec![Vec::new()];
    for line in text.lines() {
        let line = line.trim_end();
        if line.is_empty() {
            out.push(Vec::new());
        } else if !line.starts_with('#') {
            let (field, value) = line.split_once(": ").unwrap_or((line, ""));
            out.last_mut().expect("a block").push((field, value));
        }
    }
    out.retain(|b| !b.is_empty());
    out
}

/// A key written as `0x` and 64 hex digits.
fn key_literal(text: &str) -> Option<Key> {
    if !text.starts_with("0x") || text.len() != 66 {
        return None;
    }
    unhex(text)?.try_into().ok()
}

/// A key by its name, or as `0x` and 64 hex digits.
fn key_of(text: &str, keys: &BTreeMap<String, Key>) -> Result<Key, String> {
    if text.starts_with("0x") {
        return key_literal(text).ok_or_else(|| format!("{text} is not 0x and 64 hex digits"));
    }
    keys.get(text).copied().ok_or_else(|| format!("no key is named {text}"))
}

// ---- Terms ----

/// One term in the format's terms: a node and the terms below it.
struct Term {
    tag: u8,
    /// The quantity byte of `Let`, `All`, `Lam`, `App`, `Sig` and `Tup`.
    quan: Option<u8>,
    /// The index of `Var`, or the position of a tag 0x13 reference.
    number: Option<u32>,
    /// The key of a tag 0x01 reference.
    key: Option<Key>,
    /// The labels of `Enu`, or the one label of `Lab` and `Mat`.
    labels: Vec<Vec<u8>>,
    /// The children, in the order of FORMAT.md section 4.1.
    kids: Vec<Term>,
}

impl Term {
    fn new(tag: u8) -> Term {
        Term { tag, quan: None, number: None, key: None, labels: Vec::new(), kids: Vec::new() }
    }
}

/// The kinds of FORMAT.md section 4.1 whose fields are only an optional
/// quantity and child distances: the name, the tag, whether a quantity
/// byte follows the tag, and the number of children.
const SHAPES: [(&str, u8, bool, usize); 14] = [
    ("Ann", tag::ANN, false, 2),
    ("Let", tag::LET, true, 2),
    ("Typ", tag::TYP, false, 1),
    ("Min", tag::MIN, false, 2),
    ("All", tag::ALL, true, 2),
    ("Lam", tag::LAM, true, 1),
    ("App", tag::APP, true, 2),
    ("Sig", tag::SIG, true, 2),
    ("Tup", tag::TUP, true, 2),
    ("Prj", tag::PRJ, false, 1),
    ("Efq", tag::EFQ, false, 0),
    ("Eql", tag::EQL, false, 3),
    ("Rfl", tag::RFL, false, 0),
    ("Rwt", tag::RWT, false, 3),
];

/// One token of a term: `(`, `)`, a label in double quotes, or a word.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Token {
    Open,
    Close,
    Label(String),
    Word(String),
}

fn tokens(text: &str) -> Result<Vec<Token>, String> {
    let mut out = Vec::new();
    let mut chars = text.chars().peekable();
    while let Some(&c) = chars.peek() {
        if c.is_whitespace() {
            chars.next();
        } else if c == '(' {
            chars.next();
            out.push(Token::Open);
        } else if c == ')' {
            chars.next();
            out.push(Token::Close);
        } else if c == '"' {
            chars.next();
            let mut s = String::new();
            loop {
                match chars.next() {
                    Some('"') => break,
                    Some(c) => s.push(c),
                    None => return Err(format!("a label with no closing quote in {text}")),
                }
            }
            out.push(Token::Label(s));
        } else {
            let mut s = String::new();
            while let Some(&c) = chars.peek() {
                if c.is_whitespace() || c == '(' || c == ')' || c == '"' {
                    break;
                }
                s.push(c);
                chars.next();
            }
            out.push(Token::Word(s));
        }
    }
    Ok(out)
}

/// Reads terms from tokens, one after the other.
struct Reader<'a> {
    tokens: Vec<Token>,
    at: usize,
    keys: &'a BTreeMap<String, Key>,
}

impl Reader<'_> {
    fn next(&mut self) -> Result<Token, String> {
        let t = self.tokens.get(self.at).cloned().ok_or("a term ends too early")?;
        self.at += 1;
        Ok(t)
    }

    fn word(&mut self) -> Result<String, String> {
        match self.next()? {
            Token::Word(w) => Ok(w),
            t => Err(format!("{t:?} in place of a word")),
        }
    }

    fn label(&mut self) -> Result<Vec<u8>, String> {
        match self.next()? {
            Token::Label(s) => Ok(s.into_bytes()),
            t => Err(format!("{t:?} in place of a label in double quotes")),
        }
    }

    fn number(&mut self) -> Result<u32, String> {
        let w = self.word()?;
        w.parse().map_err(|_| format!("{w} is not a number"))
    }

    fn quan(&mut self) -> Result<u8, String> {
        match self.word()?.as_str() {
            "Q0" => Ok(0x00),
            "Q1" => Ok(0x01),
            "Q2" => Ok(0x02),
            w => Err(format!("{w} is not a quantity: Q0, Q1 or Q2")),
        }
    }

    fn close(&mut self) -> Result<(), String> {
        match self.next()? {
            Token::Close => Ok(()),
            t => Err(format!("{t:?} in place of )")),
        }
    }

    fn term(&mut self) -> Result<Term, String> {
        match self.next()? {
            Token::Word(w) if w == "*1" || w == "*2" => {
                let mut lab = Term::new(tag::LAB);
                lab.labels.push(if w == "*1" { b"Q1".to_vec() } else { b"Q2".to_vec() });
                let mut typ = Term::new(tag::TYP);
                typ.kids.push(lab);
                Ok(typ)
            }
            Token::Open => {
                let kind = self.word()?;
                let t = match kind.as_str() {
                    "Var" | "Mem" => {
                        let mut t = Term::new(if kind == "Var" { tag::VAR } else { tag::MEMBER });
                        t.number = Some(self.number()?);
                        t
                    }
                    "Key" => {
                        let mut t = Term::new(tag::KEY);
                        t.key = Some(key_of(&self.word()?, self.keys)?);
                        t
                    }
                    "Enu" => {
                        let mut t = Term::new(tag::ENU);
                        while matches!(self.tokens.get(self.at), Some(Token::Label(_))) {
                            t.labels.push(self.label()?);
                        }
                        t
                    }
                    "Lab" => {
                        let mut t = Term::new(tag::LAB);
                        t.labels.push(self.label()?);
                        t
                    }
                    "Mat" => {
                        let mut t = Term::new(tag::MAT);
                        t.labels.push(self.label()?);
                        t.kids.push(self.term()?);
                        t.kids.push(self.term()?);
                        t
                    }
                    _ => {
                        let &(_, byte, quan, n) =
                            SHAPES.iter().find(|s| s.0 == kind).ok_or_else(|| format!("{kind} is not a kind"))?;
                        let mut t = Term::new(byte);
                        if quan {
                            t.quan = Some(self.quan()?);
                        }
                        for _ in 0..n {
                            t.kids.push(self.term()?);
                        }
                        t
                    }
                };
                self.close()?;
                Ok(t)
            }
            t => Err(format!("{t:?} in place of a term")),
        }
    }
}

/// The type and the body of a member, from the value of a `member` line.
fn member(text: &str, keys: &BTreeMap<String, Key>) -> Result<(Term, Term), String> {
    let mut r = Reader { tokens: tokens(text)?, at: 0, keys };
    let ty = r.term()?;
    let body = r.term()?;
    if r.at != r.tokens.len() {
        return Err(format!("more than two terms in member: {text}"));
    }
    Ok((ty, body))
}

fn put_u32(out: &mut Vec<u8>, v: usize) -> Result<(), String> {
    let v = u32::try_from(v).map_err(|_| format!("{v} does not fit in four bytes"))?;
    out.extend_from_slice(&v.to_be_bytes());
    Ok(())
}

/// Writes the nodes of a term in post-order (FORMAT.md section 4.2) at the
/// end of the node area `area`, which starts at offset `n0` of the group.
/// Returns the offset of the root.
fn write_term(area: &mut Vec<u8>, n0: usize, t: &Term) -> Result<usize, String> {
    let mut roots = Vec::with_capacity(t.kids.len());
    for c in &t.kids {
        roots.push(write_term(area, n0, c)?);
    }
    let at = n0 + area.len();
    area.push(t.tag);
    if let Some(q) = t.quan {
        area.push(q);
    }
    if let Some(n) = t.number {
        area.extend_from_slice(&n.to_be_bytes());
    }
    if let Some(k) = &t.key {
        area.extend_from_slice(k);
    }
    for r in roots {
        put_u32(area, at - r)?;
    }
    if t.tag == tag::ENU {
        put_u32(area, t.labels.len())?;
    }
    for l in &t.labels {
        put_u32(area, l.len())?;
        area.extend_from_slice(l);
    }
    Ok(at)
}

/// The bytes of a group of these members, each with the flags `0x00`
/// (FORMAT.md section 5).
fn write_group(members: &[(Term, Term)]) -> Result<Vec<u8>, String> {
    let k = members.len();
    let n0 = 5 + 9 * k;
    let mut area = Vec::new();
    let mut roots = Vec::with_capacity(k);
    for (ty, body) in members {
        let t = write_term(&mut area, n0, ty)?;
        let b = write_term(&mut area, n0, body)?;
        roots.push((t, b));
    }
    let mut out = vec![VERSION];
    put_u32(&mut out, k)?;
    for (t, b) in roots {
        out.push(0x00);
        put_u32(&mut out, t)?;
        put_u32(&mut out, b)?;
    }
    out.extend_from_slice(&area);
    Ok(out)
}

// ---- Groups and vectors ----

/// A group given by the terms of its members, and maybe by a book.
struct Base {
    members: Vec<(Term, Term)>,
    book: String,
    entry: Option<String>,
}

impl Base {
    /// Reads the `member`, `book` and `entry` lines of a block. Any other
    /// field is an error.
    fn read(name: &str, lines: &[(&str, &str)], keys: &BTreeMap<String, Key>) -> Result<Base, String> {
        let mut base = Base { members: Vec::new(), book: String::new(), entry: None };
        for &(field, value) in lines {
            match field {
                "member" => base.members.push(member(value, keys).map_err(|e| format!("{name}: {e}"))?),
                "book" => {
                    base.book.push_str(value);
                    base.book.push('\n');
                }
                "entry" => base.entry = Some(value.to_string()),
                other => return Err(format!("{name}: a field {other}")),
            }
        }
        Ok(base)
    }

    /// The bytes of the group. With a book, the encoder must write the same
    /// bytes for the group of the entry.
    fn bytes(&self, name: &str) -> Result<Vec<u8>, String> {
        if self.members.is_empty() {
            return Err(format!("{name}: no member"));
        }
        let bytes = write_group(&self.members).map_err(|e| format!("{name}: {e}"))?;
        match (&self.entry, self.book.is_empty()) {
            (None, true) => {}
            (Some(entry), false) => {
                let form = encode_text(self.book.as_bytes(), entry).map_err(|e| format!("{name}: {e}"))?;
                let g = form
                    .groups
                    .iter()
                    .find(|g| g.keys.contains(&form.entry))
                    .ok_or_else(|| format!("{name}: the form has no group of its entry"))?;
                if g.bytes != bytes {
                    return Err(format!(
                        "{name}: the encoder writes the group of the book as\n  {}\nand the members give\n  {}",
                        hex(&g.bytes),
                        hex(&bytes)
                    ));
                }
            }
            _ => return Err(format!("{name}: a book goes with an entry")),
        }
        Ok(bytes)
    }
}

/// One vector of the file.
struct Vector {
    name: String,
    note: String,
    group: Vec<u8>,
    stored: Vec<Key>,
    answer: Result<(), Refusal>,
}

impl Vector {
    fn build(
        name: &str,
        lines: &[(&str, &str)],
        keys: &BTreeMap<String, Key>,
        groups: &BTreeMap<String, Vec<u8>>,
    ) -> Result<Vector, String> {
        let mut note = None;
        let mut named = None;
        let mut changes = Vec::new();
        let mut stored = Vec::new();
        let mut own = Vec::new();
        for &(field, value) in lines {
            match field {
                "note" => note = Some(value.to_string()),
                "group" => {
                    named = Some(groups.get(value).ok_or_else(|| format!("{name}: no group is named {value}"))?.clone())
                }
                "change" => changes.push(value),
                "stored" => stored.push(key_of(value, keys).map_err(|e| format!("{name}: {e}"))?),
                _ => own.push((field, value)),
            }
        }
        let note = note.ok_or_else(|| format!("{name}: no note"))?;
        let base = match (named, own.is_empty()) {
            (Some(bytes), true) => bytes,
            (None, false) => Base::read(name, &own, keys)?.bytes(name)?,
            (Some(_), false) => return Err(format!("{name}: a named group and members of its own")),
            (None, true) => return Err(format!("{name}: no group")),
        };
        // The group after each change; `before` is the group before the
        // last change.
        let mut group = base;
        let mut before = group.clone();
        for c in changes {
            before = group.clone();
            change(&mut group, c).map_err(|e| format!("{name}: {e}"))?;
        }
        let answer = check(&group, &|k| stored.contains(k));
        let v = Vector { name: name.to_string(), note, group, stored, answer };
        v.agrees_with_name(&before)?;
        Ok(v)
    }

    /// Checks that the answer agrees with the name (see "Names" in the
    /// module documentation).
    fn agrees_with_name(&self, before: &[u8]) -> Result<(), String> {
        let name = &self.name;
        let code = code_number(&self.answer);
        if name.starts_with("live: ") {
            if code != 0 && code != Code::NotLive.number() {
                return Err(format!("{name}: refused with code {code}, so it does not pass checks 1 to 6"));
            }
            return Ok(());
        }
        if name.starts_with("accepted: ") {
            if code != 0 {
                return Err(format!("{name}: refused with code {code}"));
            }
            return Ok(());
        }
        let (pair, variant) = match name.split_once(", ") {
            Some((pair, _)) => (pair, true),
            None => (name.as_str(), false),
        };
        let (a, b) = pair
            .split_once(" before ")
            .ok_or_else(|| format!("{name}: a name is \"A before B\", or starts with live: or accepted:"))?;
        let (na, ca) = check_of(a).ok_or_else(|| format!("{name}: {a} is not a check"))?;
        let (nb, _) = check_of(b).ok_or_else(|| format!("{name}: {b} is not a check"))?;
        if na >= nb {
            return Err(format!("{name}: check {a} does not run before check {b}"));
        }
        if code != ca.number() {
            return Err(format!("{name}: refused with code {code}, and {a} is code {}", ca.number()));
        }
        if variant {
            return Ok(());
        }
        let g = match decode(&self.group) {
            Ok(g) => g,
            Err(_) => decode(before).map_err(|r| format!("{name}: the group before its last change: {r}"))?,
        };
        if !self.fails(&g, nb) {
            return Err(format!("{name}: the group passes check {b}"));
        }
        Ok(())
    }

    /// Whether check `n` (2 to 7) refuses the group.
    fn fails(&self, g: &Group, n: u8) -> bool {
        let stored = |k: &Key| self.stored.contains(k);
        match n {
            2 => check_opaque(g).is_err(),
            3 => check_keys(g, &stored).is_err(),
            4 => check_closed(g).is_err(),
            5 => check_component(g).is_err(),
            6 => check_order(g).is_err(),
            7 => check_live(g).is_err(),
            _ => false,
        }
    }
}

/// The number of a check of FORMAT.md section 12.1 by its word in a name,
/// and the refusal code it gives.
fn check_of(word: &str) -> Option<(u8, Code)> {
    match word {
        "decode" => Some((1, Code::Decode)),
        "opaque" => Some((2, Code::Opaque)),
        "unknown key" => Some((3, Code::UnknownKey)),
        "not closed" => Some((4, Code::NotClosed)),
        "one component" => Some((5, Code::NotCanonical)),
        "order" => Some((6, Code::NotCanonical)),
        "tied" => Some((6, Code::Tied)),
        "not live" => Some((7, Code::NotLive)),
        _ => None,
    }
}

/// Applies one change: `opaque <p>` or `byte <offset> <value>`.
fn change(group: &mut [u8], text: &str) -> Result<(), String> {
    let words: Vec<&str> = text.split_whitespace().collect();
    let number = |w: &str| -> Result<usize, String> { w.parse().map_err(|_| format!("{w} is not a number")) };
    let (at, value) = match words.as_slice() {
        ["opaque", p] => (5 + 9 * number(p)?, 0x01),
        ["byte", o, v] => {
            let v = number(v)?;
            (number(o)?, u8::try_from(v).map_err(|_| format!("{v} is not a byte"))?)
        }
        _ => return Err(format!("a change {text}: opaque <p> or byte <offset> <value>")),
    };
    let b = group.get_mut(at).ok_or_else(|| format!("the change {text} is past the end of the group"))?;
    *b = value;
    Ok(())
}

/// The code of an answer: 0 when the store accepts the group.
fn code_number(answer: &Result<(), Refusal>) -> u8 {
    match answer {
        Ok(()) => 0,
        Err(r) => r.code.number(),
    }
}

// ---- The file ----

/// A JSON string: the text in double quotes, with `"`, `\` and control
/// characters escaped as Python's `json.dumps` writes them.
fn string(text: &str) -> String {
    let mut s = String::with_capacity(text.len() + 2);
    s.push('"');
    for c in text.chars() {
        match c {
            '"' => s.push_str("\\\""),
            '\\' => s.push_str("\\\\"),
            '\n' => s.push_str("\\n"),
            '\r' => s.push_str("\\r"),
            '\t' => s.push_str("\\t"),
            '\u{8}' => s.push_str("\\b"),
            '\u{c}' => s.push_str("\\f"),
            c if (c as u32) < 0x20 => s.push_str(&format!("\\u{:04x}", c as u32)),
            c => s.push(c),
        }
    }
    s.push('"');
    s
}

/// The text of the file, with a newline at the end.
fn json(vectors: &[Vector]) -> String {
    let mut out = String::new();
    out.push_str("{\n");
    out.push_str(&format!("  \"about\": {},\n", string(ABOUT)));
    out.push_str("  \"vectors\": [\n");
    for (i, v) in vectors.iter().enumerate() {
        let at = match &v.answer {
            Ok(()) => 0,
            Err(r) => r.at,
        };
        out.push_str("    {\n");
        out.push_str(&format!("      \"name\": {},\n", string(&v.name)));
        out.push_str(&format!("      \"note\": {},\n", string(&v.note)));
        out.push_str(&format!("      \"group\": \"0x{}\",\n", hex(&v.group)));
        if v.stored.is_empty() {
            out.push_str("      \"stored\": [],\n");
        } else {
            out.push_str("      \"stored\": [\n");
            for (j, k) in v.stored.iter().enumerate() {
                let sep = if j + 1 < v.stored.len() { "," } else { "" };
                out.push_str(&format!("        \"0x{}\"{sep}\n", hex(k)));
            }
            out.push_str("      ],\n");
        }
        out.push_str(&format!("      \"code\": {},\n", code_number(&v.answer)));
        out.push_str(&format!("      \"at\": {at}\n"));
        let sep = if i + 1 < vectors.len() { "," } else { "" };
        out.push_str(&format!("    }}{sep}\n"));
    }
    out.push_str("  ]\n");
    out.push_str("}\n");
    out
}
