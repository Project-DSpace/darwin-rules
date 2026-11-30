//! Writes the cases of the differential check of the store
//! (`scripts/storediff.sh`, `contracts/test/StoreDiff.t.sol`).
//!
//! Each case is the bytes of one group and a set of keys taken as stored.
//! The answer of each case is the answer of [`form::check`] (FORMAT.md
//! section 12.1): accepted, with the key of each member, or refused, with a
//! code and a position. The contract test sends the same bytes to a fresh
//! `FormStore` and compares.
//!
//! The cases start from valid groups and apply mutations to them:
//!
//! - the groups written as hex in FORMAT.md and in `vectors/checks.json`;
//! - the forms of every definition of the books in `fixtures/eval/`;
//! - the forms of small books made at random from a grammar over the node
//!   kinds of FORMAT.md section 4.1: self-calls under matches, calls between
//!   definitions, references in types and bodies, labels, lists of labels,
//!   every binder and every quantity.
//!
//! The mutations: a byte changed, inserted or removed; a length, count,
//! distance, index, position or root field changed; two nodes swapped; two
//! members swapped, with and without their positions renumbered; a member
//! repeated or left out; the group cut short or extended; a reference set
//! to its own member, to a member out of range, or a child distance set to
//! zero or past the start of the node area; a key changed; a tag, a
//! quantity, a flags byte or the version changed; a stored key left out.
//!
//! Usage:
//!
//! ```text
//! storediff --seed S --count N --out DIR [--per-file M] [--root DIR] [--mutate P]
//! ```
//!
//! `P` is the percent of cases, after the first pass over the fixed
//! starts, that get one to three mutations (75 when not given).
//!
//! It writes `DIR/cases-<i>.json` (M cases each), `DIR/index.json` and
//! `DIR/cases.txt` (one line per case: number, origin, answer, stored keys,
//! bytes), and prints the number of cases of each answer.

use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::rc::Rc;

use bendtt_check::env::book_of;
use bendtt_check::types::{Def, Name, Term, Tm};
use bendtt_check::{Meter, Quan, lim};
use form::check::{
    check_closed, check_component, check_keys, check_live, check_live_kernel, check_opaque, check_order,
};
use form::{Group, Key, Kind, check, decode, encode, group_hash, hex, keccak256, member_key, unhex};

// ---------------------------------------------------------------------------
// A small deterministic random source (splitmix64).
// ---------------------------------------------------------------------------

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    /// A number in `0..n`, `n > 0`.
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }

    /// True with probability `p` percent.
    fn pct(&mut self, p: u64) -> bool {
        self.next() % 100 < p
    }

    fn byte(&mut self) -> u8 {
        self.next() as u8
    }

    fn pick<'a, T>(&mut self, xs: &'a [T]) -> &'a T {
        &xs[self.below(xs.len())]
    }
}

// ---------------------------------------------------------------------------
// Cases.
// ---------------------------------------------------------------------------

/// A group and the keys taken as stored.
#[derive(Clone)]
struct Base {
    bytes: Vec<u8>,
    stored: Vec<Key>,
    origin: String,
}

/// The answer of the checks: code 0 when accepted.
struct Answer {
    code: u8,
    at: u64,
    keys: Key,
}

fn answer(bytes: &[u8], stored: &[Key]) -> Answer {
    let set: BTreeSet<Key> = stored.iter().copied().collect();
    match check(bytes, &|k: &Key| set.contains(k)) {
        Ok(()) => {
            let g = decode(bytes).expect("an accepted group decodes");
            let mut all = Vec::with_capacity(32 * g.len());
            for k in g.keys() {
                all.extend_from_slice(&k);
            }
            Answer { code: 0, at: 0, keys: keccak256(&all) }
        }
        Err(r) => Answer { code: r.code.number(), at: r.at, keys: [0u8; 32] },
    }
}

/// Whether the two forms of check 7 in the library give different answers
/// for a group that passes checks 1 to 6. None when check 7 is not reached.
fn live_forms_differ(bytes: &[u8], stored: &[Key]) -> Option<bool> {
    let set: BTreeSet<Key> = stored.iter().copied().collect();
    let g = decode(bytes).ok()?;
    check_opaque(&g).ok()?;
    check_keys(&g, &|k: &Key| set.contains(k)).ok()?;
    check_closed(&g).ok()?;
    check_component(&g).ok()?;
    check_order(&g).ok()?;
    Some(check_live(&g) != check_live_kernel(&g))
}

// ---------------------------------------------------------------------------
// Sources of valid groups.
// ---------------------------------------------------------------------------

/// Adds to `lib`, again and again, every group of `groups` that the checks
/// accept with the keys of `lib` as stored. Returns the keys of `lib`.
fn library(groups: &[Vec<u8>]) -> Vec<Key> {
    let mut keys: Vec<Key> = Vec::new();
    let mut done = vec![false; groups.len()];
    loop {
        let mut grew = false;
        for (i, g) in groups.iter().enumerate() {
            if done[i] {
                continue;
            }
            if answer(g, &keys).code == 0 {
                done[i] = true;
                grew = true;
                keys.extend(decode(g).expect("decodes").keys());
            }
        }
        if !grew {
            return keys;
        }
    }
}

/// The groups written as lines of hex in FORMAT.md: every line that holds
/// only hex digits and starts with the version byte.
fn format_groups(root: &str) -> Vec<Base> {
    let text = std::fs::read_to_string(format!("{root}/FORMAT.md")).expect("FORMAT.md");
    let mut groups = Vec::new();
    for line in text.lines() {
        let t = line.trim();
        if t.len() >= 20 && t.starts_with("01") && t.bytes().all(|c| c.is_ascii_hexdigit()) {
            groups.push(unhex(t).expect("hex"));
        }
    }
    let keys = library(&groups);
    groups.into_iter().map(|bytes| Base { bytes, stored: keys.clone(), origin: "format".into() }).collect()
}

/// The groups of `vectors/checks.json`, with their stored keys.
fn vector_groups(root: &str) -> Vec<Base> {
    let Ok(text) = std::fs::read_to_string(format!("{root}/vectors/checks.json")) else {
        return Vec::new();
    };
    let v: serde_json::Value = serde_json::from_str(&text).expect("checks.json");
    let mut out = Vec::new();
    for c in v["vectors"].as_array().into_iter().flatten() {
        let Some(bytes) = c["group"].as_str().and_then(unhex) else { continue };
        let stored: Vec<Key> = c["stored"]
            .as_array()
            .into_iter()
            .flatten()
            .filter_map(|k| k.as_str().and_then(unhex))
            .filter(|k| k.len() == 32)
            .map(|k| <Key>::try_from(k.as_slice()).expect("32 bytes"))
            .collect();
        // The answer that the file records, against the Rust checks.
        let a = answer(&bytes, &stored);
        let (code, at) = (c["code"].as_u64(), c["at"].as_u64());
        if code != Some(u64::from(a.code)) || at != Some(a.at) {
            println!(
                "GEN vectors/checks.json: {} records {code:?} at {at:?}, the checks give {} at {}",
                c["name"], a.code, a.at
            );
        }
        out.push(Base { bytes, stored, origin: "vectors".into() });
    }
    out
}

/// The groups of the form of every definition of a book.
fn book_groups(book: &bendtt_check::Book, origin: &str, out: &mut Vec<Base>, seen: &mut BTreeSet<Vec<u8>>) {
    let names: BTreeSet<String> = book.defs.iter().map(|d| d.k.to_string()).collect();
    for name in names {
        let Ok(form) = encode(book, &name) else { continue };
        let mut stored: Vec<Key> = Vec::new();
        for g in &form.groups {
            if seen.insert(g.bytes.clone()) {
                out.push(Base { bytes: g.bytes.clone(), stored: stored.clone(), origin: origin.into() });
            }
            stored.extend(g.keys.iter().copied());
        }
    }
}

/// The forms of the definitions of the books in `fixtures/eval/`, each
/// file read after `lib.bendtt`.
fn fixture_groups(root: &str) -> Vec<Base> {
    let dir = format!("{root}/fixtures/eval");
    let Ok(lib) = std::fs::read_to_string(format!("{dir}/lib.bendtt")) else {
        return Vec::new();
    };
    let mut files = vec![format!("{dir}/typed.bendtt")];
    if let Ok(rd) = std::fs::read_dir(format!("{dir}/untyped")) {
        let mut more: Vec<String> =
            rd.filter_map(|e| e.ok()).map(|e| e.path().to_string_lossy().into_owned()).collect();
        more.sort();
        files.extend(more);
    }
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    if let Ok(book) = bendtt_check::parse_book(lib.as_bytes()) {
        book_groups(&book, "fixture", &mut out, &mut seen);
    }
    for f in files {
        let Ok(text) = std::fs::read_to_string(&f) else { continue };
        let all = format!("{lib}\n{text}\n");
        if let Ok(book) = bendtt_check::parse_book(all.as_bytes()) {
            book_groups(&book, "fixture", &mut out, &mut seen);
        }
    }
    out
}

// ---------------------------------------------------------------------------
// Random books.
// ---------------------------------------------------------------------------

const LABELS: [&str; 12] = ["()", "Zero", "Succ", "Nil", "Cons", "Q1", "Q2", "A.B", "", "Red", "True", "False"];

/// The term with every reference to `a` made a reference to `b`, and every
/// reference to `b` made a reference to `a`.
fn swap(t: &Tm, a: &Name, b: &Name) -> Tm {
    let s = |x: &Tm| swap(x, a, b);
    Rc::new(match &**t {
        Term::Ref(k) if k == a => Term::Ref(b.clone()),
        Term::Ref(k) if k == b => Term::Ref(a.clone()),
        Term::Ann(x, y) => Term::Ann(s(x), s(y)),
        Term::Let(q, x, y) => Term::Let(*q, s(x), s(y)),
        Term::Typ(x) => Term::Typ(s(x)),
        Term::Min(x, y) => Term::Min(s(x), s(y)),
        Term::All(q, x, y) => Term::All(*q, s(x), s(y)),
        Term::Lam(q, x) => Term::Lam(*q, s(x)),
        Term::App(q, x, y) => Term::App(*q, s(x), s(y)),
        Term::Sig(q, x, y) => Term::Sig(*q, s(x), s(y)),
        Term::Tup(q, x, y) => Term::Tup(*q, s(x), s(y)),
        Term::Prj(x) => Term::Prj(s(x)),
        Term::Mat(k, x, y) => Term::Mat(k.clone(), s(x), s(y)),
        Term::Eql(x, y, z) => Term::Eql(s(x), s(y), s(z)),
        Term::Rwt(x, y, z) => Term::Rwt(s(x), s(y), s(z)),
        other => other.clone(),
    })
}

struct Books<'a> {
    rng: &'a mut Rng,
    names: Vec<Name>,
}

impl Books<'_> {
    fn quan(&mut self) -> Quan {
        match self.rng.below(10) {
            0 | 1 => Quan::Q0,
            2..=4 => Quan::Q1,
            _ => Quan::Q2,
        }
    }

    fn label(&mut self) -> Name {
        Rc::from(*self.rng.pick(&LABELS))
    }

    fn name(&mut self) -> Name {
        self.names[self.rng.below(self.names.len())].clone()
    }

    fn enu(&mut self) -> Tm {
        let n = 1 + self.rng.below(3);
        let ls: Vec<Name> = (0..n).map(|_| self.label()).collect();
        Rc::new(Term::Enu(Rc::from(ls)))
    }

    fn var(&mut self, b: u64) -> Tm {
        if b == 0 && self.rng.pct(80) {
            // No binder: mostly a label in place of a variable.
            return Rc::new(Term::Lab(self.label()));
        }
        if b == 0 || self.rng.pct(3) {
            // A free variable: index at or above the binders.
            Rc::new(Term::Var(b + self.rng.below(2) as u64))
        } else {
            Rc::new(Term::Var(self.rng.below(b as usize) as u64))
        }
    }

    fn leaf(&mut self, b: u64) -> Tm {
        match self.rng.below(9) {
            0..=2 => self.var(b),
            3 => Rc::new(Term::Ref(self.name())),
            4 | 5 => Rc::new(Term::Lab(self.label())),
            6 => self.enu(),
            7 => Rc::new(Term::Efq),
            _ => Rc::new(Term::Rfl),
        }
    }

    /// A term whose position the live check does not read: a type.
    fn dead(&mut self, size: &mut i64, b: u64) -> Tm {
        *size -= 1;
        if *size <= 0 {
            return match self.rng.below(4) {
                0 => Rc::new(Term::Typ(Rc::new(Term::Lab(Rc::from("Q2"))))),
                1 => Rc::new(Term::Ref(self.name())),
                2 => self.enu(),
                _ => self.leaf(b),
            };
        }
        match self.rng.below(8) {
            0 => Rc::new(Term::Typ(Rc::new(Term::Lab(Rc::from(if self.rng.pct(50) { "Q1" } else { "Q2" }))))),
            1 => Rc::new(Term::Ref(self.name())),
            2 => self.enu(),
            3 => {
                let q = self.quan();
                Rc::new(Term::All(q, self.dead(size, b), self.dead(size, b + 1)))
            }
            4 => {
                let q = self.quan();
                Rc::new(Term::Sig(q, self.dead(size, b), self.dead(size, b + 1)))
            }
            5 => Rc::new(Term::Eql(self.dead(size, b), self.dead(size, b), self.dead(size, b))),
            6 => {
                let q = self.quan();
                Rc::new(Term::App(q, self.dead(size, b), self.dead(size, b)))
            }
            _ => self.leaf(b),
        }
    }

    /// A self-call whose argument descends: `λ{(,): λx => (me x)}`, under
    /// a match on a label.
    fn descending(&mut self, me: &Name, size: &mut i64, b: u64) -> Tm {
        let call = Rc::new(Term::App(Quan::Q1, Rc::new(Term::Ref(me.clone())), Rc::new(Term::Var(0))));
        let inner = if self.rng.pct(50) {
            call
        } else {
            let lab = self.label();
            Rc::new(Term::Mat(lab, call, self.live(size, b + 1, me)))
        };
        let q = if self.rng.pct(70) { Quan::Q1 } else { self.quan() };
        Rc::new(Term::Prj(Rc::new(Term::Lam(q, inner))))
    }

    /// A term at a live position.
    fn live(&mut self, size: &mut i64, b: u64, me: &Name) -> Tm {
        *size -= 1;
        if *size <= 0 {
            return self.leaf(b);
        }
        match self.rng.below(20) {
            0 | 1 => {
                let q = self.quan();
                Rc::new(Term::Lam(q, self.live(size, b + 1, me)))
            }
            2 | 3 => {
                let q = self.quan();
                Rc::new(Term::App(q, self.live(size, b, me), self.live(size, b, me)))
            }
            4 => {
                let q = self.quan();
                Rc::new(Term::Let(q, self.live(size, b, me), self.live(size, b + 1, me)))
            }
            5 => {
                let q = self.quan();
                Rc::new(Term::Tup(q, self.live(size, b, me), self.live(size, b, me)))
            }
            6 => Rc::new(Term::Prj(self.live(size, b, me))),
            7 | 8 => {
                let lab = self.label();
                Rc::new(Term::Mat(lab, self.live(size, b, me), self.live(size, b, me)))
            }
            9 => Rc::new(Term::Min(self.live(size, b, me), self.live(size, b, me))),
            10 => Rc::new(Term::Ann(self.live(size, b, me), self.dead(size, b))),
            11 => Rc::new(Term::Rwt(self.live(size, b, me), self.dead(size, b + 2), self.live(size, b, me))),
            12 => Rc::new(Term::Typ(self.dead(size, b))),
            13 => {
                let q = self.quan();
                Rc::new(Term::Sig(q, self.dead(size, b), self.dead(size, b + 1)))
            }
            14 => {
                let q = self.quan();
                Rc::new(Term::All(q, self.dead(size, b), self.dead(size, b + 1)))
            }
            15 => Rc::new(Term::Eql(self.dead(size, b), self.dead(size, b), self.dead(size, b))),
            16 | 17 => self.descending(me, size, b),
            18 => {
                // A call to another definition: a live reference.
                let q = self.quan();
                let f = Rc::new(Term::Ref(self.name()));
                Rc::new(Term::App(q, f, self.live(size, b, me)))
            }
            19 if self.rng.pct(50) => self.call(size, b, me),
            _ => self.leaf(b),
        }
    }

    /// An argument of a call: a variable, a label, a pair of arguments, or
    /// another term.
    fn arg(&mut self, size: &mut i64, b: u64, me: &Name) -> Tm {
        *size -= 1;
        match self.rng.below(10) {
            0..=4 if b > 0 => Rc::new(Term::Var(self.rng.below(b as usize) as u64)),
            5 | 6 => Rc::new(Term::Lab(self.label())),
            7 | 8 if *size > 0 => {
                let q = if self.rng.pct(70) { Quan::Q1 } else { self.quan() };
                Rc::new(Term::Tup(q, self.arg(size, b, me), self.arg(size, b, me)))
            }
            _ => self.live(size, b, me),
        }
    }

    /// A call of the definition itself (mostly) or of another, with one to
    /// three arguments.
    fn call(&mut self, size: &mut i64, b: u64, me: &Name) -> Tm {
        let head = if self.rng.pct(75) { me.clone() } else { self.name() };
        let mut t = Rc::new(Term::Ref(head));
        for _ in 0..1 + self.rng.below(3) {
            let q = if self.rng.pct(75) { Quan::Q1 } else { self.quan() };
            t = Rc::new(Term::App(q, t, self.arg(size, b, me)));
        }
        t
    }

    /// A case tree (the part of a body that the kernel's `Term.tree`
    /// reads): binders, splits of pairs, matches on labels and matches
    /// applied to a variable, with calls at the leaves.
    fn tree(&mut self, size: &mut i64, b: u64, me: &Name) -> Tm {
        *size -= 1;
        if *size <= 0 {
            return self.tail(size, b, me);
        }
        match self.rng.below(13) {
            0..=2 => {
                let q = self.quan();
                Rc::new(Term::Lam(q, self.tree(size, b + 1, me)))
            }
            3 | 4 => Rc::new(Term::Prj(self.tree(size, b, me))),
            5..=7 => {
                let lab = self.label();
                Rc::new(Term::Mat(lab, self.tree(size, b, me), self.tree(size, b, me)))
            }
            8 | 9 => {
                // A node that takes an argument, applied to arguments, the
                // last a variable: `Term.tree` reads the spine.
                let mut f = match self.rng.below(7) {
                    0 | 1 => {
                        let q = self.quan();
                        Rc::new(Term::Lam(q, self.tree(size, b + 1, me)))
                    }
                    2 | 3 => Rc::new(Term::Prj(self.tree(size, b, me))),
                    4 | 5 => {
                        let lab = self.label();
                        Rc::new(Term::Mat(lab, self.tree(size, b, me), self.tree(size, b, me)))
                    }
                    _ => Rc::new(Term::Efq),
                };
                for _ in 0..self.rng.below(3) {
                    let q = self.quan();
                    let x = if self.rng.pct(60) { self.var(b) } else { self.arg(size, b, me) };
                    f = Rc::new(Term::App(q, f, x));
                }
                let q = self.quan();
                Rc::new(Term::App(q, f, self.var(b)))
            }
            10 => Rc::new(Term::Efq),
            _ => self.tail(size, b, me),
        }
    }

    /// A leaf of a case tree.
    fn tail(&mut self, size: &mut i64, b: u64, me: &Name) -> Tm {
        match self.rng.below(5) {
            0 | 1 => self.call(size, b, me),
            2 => {
                let q = self.quan();
                let lab = Rc::new(Term::Lab(self.label()));
                Rc::new(Term::Tup(q, lab, self.call(size, b, me)))
            }
            3 => self.var(b),
            _ => self.live(size, b, me),
        }
    }

    /// Two definitions whose terms differ only in naming each other: equal
    /// placeholder encodings.
    fn pair(&mut self) -> Vec<Def> {
        let (a, b): (Name, Name) = (Rc::from("D0"), Rc::from("D1"));
        self.names = vec![b.clone()];
        let mut s = 1 + self.rng.below(4) as i64;
        let ty = self.dead(&mut s, 0);
        let mut s = 2 + self.rng.below(12) as i64;
        let v = if self.rng.pct(50) { self.tree(&mut s, 0, &a) } else { self.live(&mut s, 0, &a) };
        self.names = vec![a.clone(), b.clone()];
        let o = self.rng.pct(4);
        vec![
            Def { k: a.clone(), ty: ty.clone(), v: v.clone(), o },
            Def { k: b.clone(), ty: swap(&ty, &a, &b), v: swap(&v, &a, &b), o },
        ]
    }

    /// One definition `D0` whose body is a chain of 100 to 3,000 nodes deep:
    /// binders, pairs, matches, splits and applied binders, with a call or a
    /// variable at the bottom.
    fn deep(&mut self) -> Def {
        let me: Name = Rc::from("D0");
        self.names = vec![me.clone()];
        let depth = 100 + self.rng.below(2900);
        let kinds: Vec<usize> = (0..depth).map(|_| self.rng.below(6)).collect();
        let b = kinds.iter().filter(|&&k| k == 0 || k == 5).count() as u64;
        let mut s = 4i64;
        let mut t = if self.rng.pct(50) { self.call(&mut s, b, &me) } else { self.var(b) };
        for &k in kinds.iter().rev() {
            t = Rc::new(match k {
                0 => Term::Lam(self.quan(), t),
                1 => Term::Tup(Quan::Q1, Rc::new(Term::Lab(self.label())), t),
                2 => Term::Mat(self.label(), Rc::new(Term::Efq), t),
                3 => Term::Prj(t),
                4 => Term::Mat(self.label(), t, Rc::new(Term::Efq)),
                _ => Term::App(Quan::Q1, Rc::new(Term::Lam(Quan::Q2, t)), Rc::new(Term::Lab(self.label()))),
            });
        }
        let ty = Rc::new(Term::Typ(Rc::new(Term::Lab(Rc::from("Q2")))));
        Def { k: me, ty, v: t, o: false }
    }

    /// A book of `n` definitions `D0`..`Dn-1`, and its groups.
    fn book(&mut self) -> Vec<Base> {
        let n = if self.rng.pct(10) { 1 + self.rng.below(10) } else { 1 + self.rng.below(5) };
        self.names = (0..n).map(|i| Rc::from(format!("D{i}").as_str())).collect();
        let budget = if self.rng.pct(5) { 50 + self.rng.below(400) as i64 } else { 2 + self.rng.below(24) as i64 };
        let mut defs = Vec::with_capacity(n);
        if self.rng.pct(2) {
            defs = vec![self.deep()];
        } else if self.rng.pct(8) {
            defs = self.pair();
        } else {
            for i in 0..n {
                let me = self.names[i].clone();
                let mut s = 1 + self.rng.below(6) as i64;
                let ty = self.dead(&mut s, 0);
                let mut s = budget;
                let v = if self.rng.pct(55) { self.tree(&mut s, 0, &me) } else { self.live(&mut s, 0, &me) };
                let o = self.rng.pct(4);
                defs.push(Def { k: me, ty, v, o });
            }
        }
        let n = defs.len();
        // Sometimes a copy of a definition under another name: equal
        // members, for the tied refusal.
        if n >= 1 && self.rng.pct(15) {
            let d = defs[self.rng.below(n)].clone();
            let k: Name = Rc::from(format!("D{}", defs.len()).as_str());
            self.names.push(k.clone());
            defs.push(Def { k, ty: d.ty, v: d.v, o: d.o });
        }
        let book = lim(book_of(&mut Meter::new(), defs));
        let entry = self.name().to_string();
        let Ok(form) = encode(&book, &entry) else { return Vec::new() };
        let mut stored: Vec<Key> = Vec::new();
        let mut out = Vec::new();
        for g in &form.groups {
            out.push(Base { bytes: g.bytes.clone(), stored: stored.clone(), origin: "book".into() });
            stored.extend(g.keys.iter().copied());
        }
        out
    }
}

// ---------------------------------------------------------------------------
// Mutations.
// ---------------------------------------------------------------------------

fn u32_at(b: &[u8], o: usize) -> u32 {
    u32::from_be_bytes([b[o], b[o + 1], b[o + 2], b[o + 3]])
}

fn put_u32(b: &mut [u8], o: usize, v: u32) {
    b[o..o + 4].copy_from_slice(&v.to_be_bytes());
}

/// The offsets of the `u32` fields of a decoded group, with what each is.
fn fields(g: &Group) -> Vec<(usize, &'static str)> {
    let mut out = vec![(1, "count of members")];
    for p in 0..g.len() {
        out.push((5 + 9 * p + 1, "type root"));
        out.push((5 + 9 * p + 5, "body root"));
    }
    for n in g.nodes() {
        let o = n.offset;
        match &n.kind {
            Kind::Var(_) => out.push((o + 1, "variable index")),
            Kind::Key(_) => {}
            Kind::Ann | Kind::Min => {
                out.push((o + 1, "child distance"));
                out.push((o + 5, "child distance"));
            }
            Kind::Let(_) | Kind::All(_) | Kind::App(_) | Kind::Sig(_) | Kind::Tup(_) => {
                out.push((o + 2, "child distance"));
                out.push((o + 6, "child distance"));
            }
            Kind::Lam(_) => out.push((o + 2, "child distance")),
            Kind::Typ | Kind::Prj => out.push((o + 1, "child distance")),
            Kind::Enu(ls) => {
                out.push((o + 1, "label count"));
                for r in ls {
                    out.push((r.start - 4, "label length"));
                }
            }
            Kind::Lab(r) => out.push((r.start - 4, "label length")),
            Kind::Mat(r) => {
                out.push((o + 1, "child distance"));
                out.push((o + 5, "child distance"));
                out.push((r.start - 4, "label length"));
            }
            Kind::Eql | Kind::Rwt => {
                out.push((o + 1, "child distance"));
                out.push((o + 5, "child distance"));
                out.push((o + 9, "child distance"));
            }
            Kind::Efq | Kind::Rfl => {}
            Kind::Member(_) => out.push((o + 1, "member position")),
        }
    }
    out
}

/// The offsets of the quantity bytes of a decoded group.
fn quantities(g: &Group) -> Vec<usize> {
    g.nodes()
        .iter()
        .filter(|n| {
            matches!(n.kind, Kind::Let(_) | Kind::All(_) | Kind::App(_) | Kind::Sig(_) | Kind::Tup(_) | Kind::Lam(_))
        })
        .map(|n| n.offset + 1)
        .collect()
}

/// The group with its members in `order` (old positions; a position may
/// repeat or be left out), each with its flags byte. With `renumber`, each
/// tag 0x13 position `q` becomes the first new position of old member `q`,
/// when there is one.
fn rebuild(g: &Group, order: &[usize], renumber: bool) -> Vec<u8> {
    let b = g.bytes();
    let k = order.len();
    let n0 = 5 + 9 * k;
    let mut out = vec![1u8];
    out.extend_from_slice(&(k as u32).to_be_bytes());
    let mut area = Vec::new();
    let mut entries = Vec::new();
    for &p in order {
        let m = &g.members()[p];
        let start = n0 + area.len();
        let t = g.node(m.type_root).offset - m.range.start;
        let v = g.node(m.body_root).offset - m.range.start;
        entries.push((u8::from(m.opaque), (start + t) as u32, (start + v) as u32));
        let at = area.len();
        area.extend_from_slice(&b[m.range.clone()]);
        if renumber {
            for i in m.nodes() {
                let n = g.node(i);
                if let Kind::Member(q) = n.kind
                    && let Some(newq) = order.iter().position(|&x| x == q as usize)
                {
                    let o = at + n.offset - m.range.start + 1;
                    put_u32(&mut area, o, newq as u32);
                }
            }
        }
    }
    for (f, t, v) in entries {
        out.push(f);
        out.extend_from_slice(&t.to_be_bytes());
        out.extend_from_slice(&v.to_be_bytes());
    }
    out.extend_from_slice(&area);
    out
}

/// A value to write into a `u32` field that holds `v`.
fn new_u32(rng: &mut Rng, v: u32, len: usize) -> u32 {
    match rng.below(9) {
        0 => v.wrapping_add(1),
        1 => v.wrapping_sub(1),
        2 => 0,
        3 => u32::MAX,
        4 => rng.next() as u32,
        5 => rng.below(len + 2) as u32,
        6 => v.wrapping_add(1 + rng.below(8) as u32),
        7 => 0x8000_0000,
        _ => v ^ (1 << rng.below(32)),
    }
}

// ---------------------------------------------------------------------------
// Mutations of the terms of a decoded group, written back as a group that
// decodes: subtrees swapped, copied, replaced, wrapped and unwrapped.
// ---------------------------------------------------------------------------

/// A node and its children. `pre` is the tag and the quantity byte, if
/// any; `post` is the bytes after the child distances (a label, a count and
/// labels, an index, a key or a position).
#[derive(Clone)]
struct T {
    pre: Vec<u8>,
    post: Vec<u8>,
    kids: Vec<T>,
}

impl T {
    fn leaf(bytes: Vec<u8>) -> T {
        T { pre: bytes, post: Vec::new(), kids: Vec::new() }
    }

    fn size(&self) -> usize {
        let mut n = 0;
        let mut work = vec![self];
        while let Some(t) = work.pop() {
            n += 1;
            work.extend(t.kids.iter());
        }
        n
    }

    /// The subtree at `path` (child indexes from the root).
    fn at(&mut self, path: &[usize]) -> &mut T {
        let mut t = self;
        for &i in path {
            t = &mut t.kids[i];
        }
        t
    }

    /// Every path, in pre-order.
    fn paths(&self) -> Vec<Vec<usize>> {
        let mut out = Vec::new();
        let mut work = vec![(self, Vec::new())];
        while let Some((t, p)) = work.pop() {
            for (i, k) in t.kids.iter().enumerate() {
                let mut q = p.clone();
                q.push(i);
                work.push((k, q));
            }
            out.push(p);
        }
        out
    }
}

/// The terms of a group: each member's flags, type and body.
struct Terms {
    members: Vec<(u8, T, T)>,
}

fn has_quantity(tag: u8) -> bool {
    matches!(tag, 0x03 | 0x06 | 0x07 | 0x08 | 0x09 | 0x0A)
}

fn tree_of(g: &Group, i: usize) -> T {
    // Built from the leaves up: a node's children have smaller indexes.
    let b = g.bytes();
    let mut done: Vec<Option<T>> = vec![None; i + 1];
    let first = {
        // The first node of the subtree of node i.
        let mut f = i;
        loop {
            match g.node(f).children().first() {
                Some(&c) => f = c,
                None => break f,
            }
        }
    };
    for j in first..=i {
        let n = g.node(j);
        let tag = b[n.offset];
        let q = usize::from(has_quantity(tag));
        let c = n.children().len();
        let pre = b[n.offset..n.offset + 1 + q].to_vec();
        let post = b[n.offset + 1 + q + 4 * c..n.end()].to_vec();
        let kids = n.children().iter().map(|&k| done[k].take().expect("a child once")).collect();
        done[j] = Some(T { pre, post, kids });
    }
    done[i].take().expect("the root")
}

fn terms_of(g: &Group) -> Terms {
    let members =
        g.members().iter().map(|m| (u8::from(m.opaque), tree_of(g, m.type_root), tree_of(g, m.body_root))).collect();
    Terms { members }
}

/// Writes the nodes of `t` in post-order after `area`, which starts at
/// offset `base`. Returns the offset of the root.
fn emit(t: &T, base: usize, area: &mut Vec<u8>) -> usize {
    // An explicit stack: (node, children written so far, their roots).
    let mut stack: Vec<(&T, Vec<usize>)> = vec![(t, Vec::new())];
    loop {
        let top = stack.len() - 1;
        let node: &T = stack[top].0;
        let done = stack[top].1.len();
        if done < node.kids.len() {
            stack.push((&node.kids[done], Vec::new()));
            continue;
        }
        let (node, roots) = stack.pop().expect("a frame");
        let o = base + area.len();
        area.extend_from_slice(&node.pre);
        for r in &roots {
            area.extend_from_slice(&((o - r) as u32).to_be_bytes());
        }
        area.extend_from_slice(&node.post);
        match stack.last_mut() {
            Some((_, up)) => up.push(o),
            None => return o,
        }
    }
}

fn group_of(ts: &Terms) -> Vec<u8> {
    let k = ts.members.len();
    let n0 = 5 + 9 * k;
    let mut area = Vec::new();
    let mut entries = Vec::new();
    for (f, ty, v) in &ts.members {
        let t = emit(ty, n0, &mut area);
        let b = emit(v, n0, &mut area);
        entries.push((*f, t as u32, b as u32));
    }
    let mut out = vec![1u8];
    out.extend_from_slice(&(k as u32).to_be_bytes());
    for (f, t, b) in entries {
        out.push(f);
        out.extend_from_slice(&t.to_be_bytes());
        out.extend_from_slice(&b.to_be_bytes());
    }
    out.extend_from_slice(&area);
    out
}

/// A small new subtree.
fn new_leaf(rng: &mut Rng, k: usize) -> T {
    let mut v = Vec::new();
    match rng.below(5) {
        0 => {
            v.push(0x00);
            v.extend_from_slice(&(rng.below(4) as u32).to_be_bytes());
        }
        1 => {
            v.push(0x13);
            v.extend_from_slice(&(rng.below(k) as u32).to_be_bytes());
        }
        2 => {
            let l = rng.pick(&LABELS).as_bytes();
            v.push(0x0D);
            v.extend_from_slice(&(l.len() as u32).to_be_bytes());
            v.extend_from_slice(l);
        }
        3 => v.push(0x0F),
        _ => v.push(0x11),
    }
    T::leaf(v)
}

/// `x` under a new node.
fn wrap(rng: &mut Rng, x: T, k: usize) -> T {
    let q = rng.below(3) as u8;
    let other = new_leaf(rng, k);
    match rng.below(7) {
        0 => T { pre: vec![0x07, q], post: Vec::new(), kids: vec![x] },
        1 => T { pre: vec![0x0B], post: Vec::new(), kids: vec![x] },
        2 => T { pre: vec![0x08, q], post: Vec::new(), kids: vec![x, other] },
        3 => T { pre: vec![0x08, q], post: Vec::new(), kids: vec![other, x] },
        4 => {
            let l = rng.pick(&LABELS).as_bytes();
            let mut post = (l.len() as u32).to_be_bytes().to_vec();
            post.extend_from_slice(l);
            let efq = T::leaf(vec![0x0F]);
            let kids = if rng.pct(50) { vec![x, efq] } else { vec![efq, x] };
            T { pre: vec![0x0E], post, kids }
        }
        5 => T { pre: vec![0x03, q], post: Vec::new(), kids: vec![other, x] },
        _ => T { pre: vec![0x0A, q], post: Vec::new(), kids: vec![other, x] },
    }
}

/// One mutation of the terms of a decoded group. The result decodes,
/// unless a new 0x13 position is out of range (none is).
fn mutate_terms(rng: &mut Rng, g: &Group) -> (Vec<u8>, &'static str) {
    let mut ts = terms_of(g);
    assert!(group_of(&ts) == g.bytes(), "the terms of a group write back to its bytes");
    let k = ts.members.len();
    // A subtree: member, type (0) or body (1), path.
    let pick = |rng: &mut Rng, ts: &Terms| -> (usize, usize, Vec<usize>) {
        let p = rng.below(ts.members.len());
        let w = if rng.pct(80) { 1 } else { 0 };
        let t = if w == 0 { &ts.members[p].1 } else { &ts.members[p].2 };
        let paths = t.paths();
        (p, w, rng.pick(&paths).clone())
    };
    fn get<'a>(ts: &'a mut Terms, at: &(usize, usize, Vec<usize>)) -> &'a mut T {
        let m = &mut ts.members[at.0];
        let t = if at.1 == 0 { &mut m.1 } else { &mut m.2 };
        t.at(&at.2)
    }
    let what = match rng.below(9) {
        0 | 1 => {
            // Two subtrees swapped, when neither holds the other.
            let a = pick(rng, &ts);
            let b = pick(rng, &ts);
            let nested = a.0 == b.0 && a.1 == b.1 && (a.2.starts_with(&b.2) || b.2.starts_with(&a.2));
            if nested {
                return (g.bytes().to_vec(), "nothing");
            }
            let ta = get(&mut ts, &a).clone();
            let tb = std::mem::replace(get(&mut ts, &b), ta);
            *get(&mut ts, &a) = tb;
            "two subtrees swapped"
        }
        2 => {
            let a = pick(rng, &ts);
            let b = pick(rng, &ts);
            let ta = get(&mut ts, &a).clone();
            if ta.size() > 2000 {
                return (g.bytes().to_vec(), "nothing");
            }
            *get(&mut ts, &b) = ta;
            "a subtree copied over another"
        }
        3 => {
            let b = pick(rng, &ts);
            *get(&mut ts, &b) = new_leaf(rng, k);
            "a subtree replaced by a leaf"
        }
        4 | 5 => {
            let b = pick(rng, &ts);
            let x = get(&mut ts, &b).clone();
            *get(&mut ts, &b) = wrap(rng, x, k);
            "a subtree wrapped in a node"
        }
        6 => {
            let b = pick(rng, &ts);
            let t = get(&mut ts, &b);
            if t.kids.is_empty() {
                return (g.bytes().to_vec(), "nothing");
            }
            let i = rng.below(t.kids.len());
            let c = t.kids[i].clone();
            *t = c;
            "a node replaced by one of its children"
        }
        7 => {
            // The binder of a node changed: its quantity, or a variable's
            // index by one.
            let b = pick(rng, &ts);
            let t = get(&mut ts, &b);
            if t.pre.len() == 2 {
                t.pre[1] = rng.below(3) as u8;
                "a quantity changed"
            } else if t.pre == [0x00] && t.post.len() == 4 {
                let v = u32_at(&t.post, 0);
                let nv = if rng.pct(50) { v.wrapping_add(1) } else { v.saturating_sub(1) };
                t.post.copy_from_slice(&nv.to_be_bytes());
                "a variable index changed by one"
            } else if t.pre == [0x13] && t.post.len() == 4 {
                t.post.copy_from_slice(&(rng.below(k) as u32).to_be_bytes());
                "a member position changed"
            } else {
                "nothing"
            }
        }
        _ => {
            // Two members' types or bodies exchanged.
            if k < 2 {
                return (g.bytes().to_vec(), "nothing");
            }
            let (x, y) = (rng.below(k), rng.below(k));
            if rng.pct(50) {
                let t = ts.members[x].1.clone();
                ts.members[x].1 = std::mem::replace(&mut ts.members[y].1, t);
                "two member types exchanged"
            } else {
                let t = ts.members[x].2.clone();
                ts.members[x].2 = std::mem::replace(&mut ts.members[y].2, t);
                "two member bodies exchanged"
            }
        }
    };
    (group_of(&ts), what)
}

/// Applies one mutation. Returns its name.
fn mutate(rng: &mut Rng, base: &mut Base) -> &'static str {
    let g = decode(&base.bytes).ok();
    let len = base.bytes.len();
    // Mutations of the terms, which keep the group decodable.
    if let Some(g) = &g
        && rng.pct(35)
    {
        let (bytes, what) = mutate_terms(rng, g);
        base.bytes = bytes;
        return what;
    }
    // Mutations that need a decoded group, tried first when there is one.
    if let Some(g) = &g
        && rng.pct(70)
    {
        let b = &mut base.bytes;
        let k = g.len();
        match rng.below(16) {
            0 | 1 => {
                let fs = fields(g);
                let (o, what) = *rng.pick(&fs);
                let v = u32_at(b, o);
                put_u32(b, o, new_u32(rng, v, len));
                return what;
            }
            2 => {
                // Two nodes swapped, byte for byte.
                let ns = g.nodes();
                let (x, y) = (rng.below(ns.len()), rng.below(ns.len()));
                let (a, c) = if x <= y { (&ns[x], &ns[y]) } else { (&ns[y], &ns[x]) };
                if a.offset == c.offset {
                    return "nothing";
                }
                let mut out = b[..a.offset].to_vec();
                out.extend_from_slice(&b[c.offset..c.end()]);
                out.extend_from_slice(&b[a.end()..c.offset]);
                out.extend_from_slice(&b[a.offset..a.end()]);
                out.extend_from_slice(&b[c.end()..]);
                *b = out;
                return "two nodes swapped";
            }
            3 => {
                if k < 2 {
                    return "nothing";
                }
                let (x, y) = (rng.below(k), rng.below(k));
                let mut order: Vec<usize> = (0..k).collect();
                order.swap(x, y);
                let renumber = rng.pct(60);
                *b = rebuild(g, &order, renumber);
                return if renumber { "two members swapped, renumbered" } else { "two members swapped" };
            }
            4 => {
                let p = rng.below(k);
                let mut order: Vec<usize> = (0..k).collect();
                order.insert(rng.below(k + 1), p);
                let renumber = rng.pct(50);
                *b = rebuild(g, &order, renumber);
                return "a member repeated";
            }
            5 => {
                if k < 2 {
                    return "nothing";
                }
                let mut order: Vec<usize> = (0..k).collect();
                order.remove(rng.below(k));
                *b = rebuild(g, &order, rng.pct(50));
                return "a member left out";
            }
            6 => {
                let ms: Vec<usize> =
                    g.nodes().iter().filter(|n| matches!(n.kind, Kind::Member(_))).map(|n| n.offset).collect();
                if ms.is_empty() {
                    return "nothing";
                }
                let o = *rng.pick(&ms);
                let own = g.members().iter().position(|m| m.range.contains(&o)).expect("in a member");
                let v = match rng.below(4) {
                    0 => own as u32,
                    1 => k as u32,
                    2 => rng.below(k) as u32,
                    _ => u32::MAX,
                };
                put_u32(b, o + 1, v);
                return "member position set";
            }
            7 => {
                // A child distance set to zero, to past the node area, or
                // to another earlier node.
                let fs: Vec<usize> = fields(g).into_iter().filter(|f| f.1 == "child distance").map(|f| f.0).collect();
                if fs.is_empty() {
                    return "nothing";
                }
                let o = *rng.pick(&fs);
                let node = g.nodes().iter().rev().find(|n| n.offset < o).expect("a node").offset;
                let n0 = 5 + 9 * k;
                let v = match rng.below(3) {
                    0 => 0,
                    1 => (node - n0 + 1 + rng.below(9)) as u32,
                    _ => {
                        let earlier: Vec<usize> =
                            g.nodes().iter().filter(|n| n.offset < node).map(|n| n.offset).collect();
                        if earlier.is_empty() { 1 } else { (node - *rng.pick(&earlier)) as u32 }
                    }
                };
                put_u32(b, o, v);
                return "child distance pointed elsewhere";
            }
            8 => {
                // A member's root set to another node, to the end, or past.
                let p = rng.below(k);
                let o = 5 + 9 * p + 1 + 4 * rng.below(2);
                let v = match rng.below(3) {
                    0 => g.nodes()[rng.below(g.nodes().len())].offset as u32,
                    1 => len as u32,
                    _ => (len + 1 + rng.below(100)) as u32,
                };
                put_u32(b, o, v);
                return "member root set";
            }
            9 => {
                let ks: Vec<usize> =
                    g.nodes().iter().filter(|n| matches!(n.kind, Kind::Key(_))).map(|n| n.offset).collect();
                if ks.is_empty() {
                    return "nothing";
                }
                let o = *rng.pick(&ks) + 1;
                match rng.below(3) {
                    0 => b[o + rng.below(32)] ^= 1 << rng.below(8),
                    1 if !base.stored.is_empty() => {
                        let s = *rng.pick(&base.stored);
                        b[o..o + 32].copy_from_slice(&s);
                    }
                    _ => {
                        let own = g.key(0);
                        b[o..o + 32].copy_from_slice(&own);
                    }
                }
                return "key changed";
            }
            10 => {
                let qs = quantities(g);
                if qs.is_empty() {
                    return "nothing";
                }
                let o = *rng.pick(&qs);
                b[o] = if rng.pct(50) { rng.below(3) as u8 } else { 3 + rng.below(253) as u8 };
                return "quantity changed";
            }
            11 => {
                let n = &g.nodes()[rng.below(g.nodes().len())];
                let any = rng.below(0x14) as u8;
                b[n.offset] = *rng.pick(&[0x13, 0x14, 0x15, 0x16, 0xff, any]);
                return "tag changed";
            }
            12 => {
                let p = rng.below(k);
                b[5 + 9 * p] = *rng.pick(&[1u8, 1, 2, 0xff]);
                return "flags changed";
            }
            13 => {
                if base.stored.is_empty() {
                    return "nothing";
                }
                let i = rng.below(base.stored.len());
                base.stored.remove(i);
                return "a stored key left out";
            }
            14 => {
                // Extended by one more node.
                let n = &g.nodes()[rng.below(g.nodes().len())];
                let node = b[n.offset..n.end()].to_vec();
                b.extend_from_slice(&node);
                return "extended by a node";
            }
            _ => {
                // Cut at a node boundary.
                let n = &g.nodes()[rng.below(g.nodes().len())];
                b.truncate(if rng.pct(50) { n.offset } else { n.end() });
                return "cut at a node";
            }
        }
    }
    let b = &mut base.bytes;
    match rng.below(7) {
        0 | 1 => {
            if b.is_empty() {
                b.push(rng.byte());
            } else {
                let i = rng.below(b.len());
                b[i] = if rng.pct(50) { rng.byte() } else { b[i] ^ (1 << rng.below(8)) };
            }
            "byte changed"
        }
        2 => {
            let i = rng.below(b.len() + 1);
            b.insert(i, rng.byte());
            "byte inserted"
        }
        3 => {
            if !b.is_empty() {
                b.remove(rng.below(b.len()));
            }
            "byte removed"
        }
        4 => {
            b.truncate(rng.below(b.len() + 1));
            "cut short"
        }
        5 => {
            for _ in 0..1 + rng.below(12) {
                b.push(rng.byte());
            }
            "extended"
        }
        _ => {
            if b.is_empty() {
                return "nothing";
            }
            b[0] = *rng.pick(&[0u8, 2, 0xff]);
            "version changed"
        }
    }
}

// ---------------------------------------------------------------------------
// Output.
// ---------------------------------------------------------------------------

struct Case {
    base: Base,
    answer: Answer,
}

/// Hex with `0x` and one leading byte `0x00`, so that no value is empty.
fn padded(bytes: &[u8]) -> String {
    format!("\"0x00{}\"", hex(bytes))
}

fn keys_bytes(keys: &[Key]) -> Vec<u8> {
    keys.iter().flat_map(|k| k.iter().copied()).collect()
}

fn write_file(path: &str, first: usize, cases: &[Case]) {
    let mut s = String::new();
    let _ = write!(s, "{{\"first\":{first},\"count\":{},\n\"group\":[", cases.len());
    let list = |f: &dyn Fn(&Case) -> String| cases.iter().map(f).collect::<Vec<_>>().join(",\n");
    s.push_str(&list(&|c| padded(&c.base.bytes)));
    s.push_str("],\n\"stored\":[");
    s.push_str(&list(&|c| padded(&keys_bytes(&c.base.stored))));
    s.push_str("],\n\"code\":[");
    s.push_str(&list(&|c| c.answer.code.to_string()));
    s.push_str("],\n\"at\":[");
    s.push_str(&list(&|c| c.answer.at.to_string()));
    s.push_str("],\n\"keys\":[");
    s.push_str(&list(&|c| format!("\"0x{}\"", hex(&c.answer.keys))));
    s.push_str("]}\n");
    std::fs::write(path, s).expect("write cases");
}

fn arg(args: &[String], name: &str) -> Option<String> {
    args.iter().position(|a| a == name).and_then(|i| args.get(i + 1).cloned())
}

fn run() {
    let args: Vec<String> = std::env::args().collect();
    let need = |n: &str| arg(&args, n).unwrap_or_else(|| panic!("missing {n}"));
    let seed: u64 = need("--seed").parse().expect("seed");
    let count: usize = need("--count").parse().expect("count");
    let out = need("--out");
    let per: usize = arg(&args, "--per-file").map(|v| v.parse().expect("per-file")).unwrap_or(200).max(1);
    let root = arg(&args, "--root").unwrap_or_else(|| ".".into());
    let mutate_pct: u64 = arg(&args, "--mutate").map(|v| v.parse().expect("mutate")).unwrap_or(75);

    let mut rng = Rng(seed);
    let mut pool: Vec<Base> = Vec::new();
    pool.extend(format_groups(&root));
    pool.extend(vector_groups(&root));
    pool.extend(fixture_groups(&root));
    let fixed = pool.len();

    std::fs::create_dir_all(&out).expect("out folder");
    let mut text = String::new();
    let mut counts = [0usize; 8];
    let mut live_checked = 0usize;
    let mut live_differ = 0usize;
    let mut batch: Vec<Case> = Vec::new();
    let mut files = 0usize;
    let mut book_cases = 0usize;
    for n in 0..count {
        // The start: a group of the fixed pool, or of a new random book.
        let mut base = if n < fixed {
            pool[n].clone()
        } else if rng.pct(40) {
            let gs = Books { rng: &mut rng, names: Vec::new() }.book();
            if gs.is_empty() {
                pool[rng.below(pool.len())].clone()
            } else {
                book_cases += 1;
                let i = if rng.pct(70) { gs.len() - 1 } else { rng.below(gs.len()) };
                let b = gs[i].clone();
                if pool.len() < fixed + 4000 {
                    pool.push(b.clone());
                }
                b
            }
        } else {
            pool[rng.below(pool.len())].clone()
        };
        // Mutations: none for the first pass over the fixed pool and for
        // some others, one to three for the rest.
        let mut how: Vec<&str> = Vec::new();
        if n >= fixed && rng.pct(mutate_pct) {
            for _ in 0..1 + rng.below(3) {
                how.push(mutate(&mut rng, &mut base));
                if !rng.pct(40) {
                    break;
                }
            }
        }
        // A store answers a group whose first key is stored with that
        // group's keys and runs no check: the group was stored before, and
        // its first key is stored only then. A case never takes that key as
        // stored without the group.
        let own = member_key(&group_hash(&base.bytes), 0);
        base.stored.retain(|k| *k != own);
        let a = answer(&base.bytes, &base.stored);
        if let Some(d) = live_forms_differ(&base.bytes, &base.stored) {
            live_checked += 1;
            if d {
                live_differ += 1;
                eprintln!("GEN live forms differ at case {n}: {}", hex(&base.bytes));
            }
        }
        counts[usize::from(a.code)] += 1;
        let origin = if how.is_empty() { base.origin.clone() } else { format!("{}: {}", base.origin, how.join(", ")) };
        let _ = writeln!(
            text,
            "{n} | {origin} | code {} at {} | stored {} | {}",
            a.code,
            a.at,
            hex(&keys_bytes(&base.stored)),
            hex(&base.bytes)
        );
        batch.push(Case { base, answer: a });
        if batch.len() == per || n + 1 == count {
            write_file(&format!("{out}/cases-{files}.json"), n + 1 - batch.len(), &batch);
            files += 1;
            batch.clear();
        }
    }
    std::fs::write(format!("{out}/index.json"), format!("{{\"files\":{files},\"cases\":{count}}}\n")).expect("index");
    std::fs::write(format!("{out}/cases.txt"), text).expect("cases.txt");
    let names = ["accepted", "decode", "unknown key", "not closed", "not live", "opaque", "not canonical", "tied"];
    let mut line = format!(
        "GEN seed {seed}: {count} cases in {files} files, {fixed} fixed starts, {book_cases} from random books;"
    );
    for (i, c) in counts.iter().enumerate() {
        let _ = write!(line, " {}={c}", names[i]);
        if i == 0 {
            line.push(',');
        }
    }
    println!("{line}");
    println!(
        "GEN check 7: the two forms agree on {} of {live_checked} groups that reach it",
        live_checked - live_differ
    );
    if counts.contains(&0) {
        println!("GEN some answer was never reached");
    }
}

fn main() {
    // Check 7's kernel form recurses on the native stack.
    let t = std::thread::Builder::new().stack_size(1 << 30).spawn(run).expect("thread");
    t.join().expect("generator");
}
