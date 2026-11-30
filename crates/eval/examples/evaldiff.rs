//! Random cases for a differential check of the evaluator contract against
//! this crate's machine.
//!
//! ```text
//! cargo run --release -p eval --example evaldiff -- <seed> <books> <bound> <dir>
//! ```
//!
//! From a seed, the program makes `books` small random closed books from a
//! grammar over the node kinds of `FORMAT.md`. Most of the books follow a
//! simple type discipline, so that many runs end with a value; a part of
//! the choices break it on purpose, so that some runs are ill-typed and end
//! Stuck. Each book is encoded with the `form` crate, and its groups are
//! stored, in the order of the form, in a [`Stored`] that runs the store's
//! checks. A book whose groups the checks refuse is counted and left out.
//!
//! Each kept book is run on several inputs (`docs/lazy-inputs.md`): an
//! argument, and a list of parts of several lengths, the empty list
//! included. Each run is done by the machine with a bound on the number of
//! steps; a run that does not end within the bound is counted and left out.
//!
//! For each run that ends, the program writes `case-<i>.bin` in `dir`: the
//! ABI encoding of one tuple, as Solidity's `abi.encode` of a struct with
//! these fields, in order:
//!
//! ```text
//! bytes32[5]   the run labels: cell, end, record, zero, succ
//! bytes32      the entry key
//! uint256      the argument
//! uint256      the status code (3 Value, 4 Stuck)
//! bytes32      the result
//! uint256      the number of steps
//! bytes32[3][] the parts, each three label hashes
//! bytes[]      the groups, in the order in which they must be stored
//! ```
//!
//! It also writes `case-<i>.txt`, the text view of the groups with the
//! inputs and the answer, the file `count` with the number of cases, and
//! `summary.txt` with the counts and the node kinds that the cases hold.
//!
//! The program prints the counts. It uses no randomness other than its own
//! generator, so one seed always gives the same files.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::rc::Rc;

use bendtt_check::env::book_of;
use bendtt_check::quan::{quan_fld, quan_live};
use bendtt_check::types::{Def, Term, Tm};
use bendtt_check::{Meter, Quan, lim};
use eval::{Machine, Part, RunLabels, Status, U256};
use form::{Group, Key, Kind, Stored, decode, encode, hex, keccak256, show_all};

// ---------------------------------------------------------------------------
// The generator of numbers
// ---------------------------------------------------------------------------

/// splitmix64.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    /// A number from 0 to `n - 1`; `n` is 1 or more.
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }

    /// True with the chance `per_mille` / 1000.
    fn chance(&mut self, per_mille: u32) -> bool {
        (self.next() % 1000) < u64::from(per_mille)
    }

    fn pick<'a, T>(&mut self, xs: &'a [T]) -> &'a T {
        &xs[self.below(xs.len())]
    }

    /// An index chosen with the given weights; at least one is not 0.
    fn weighted(&mut self, ws: &[u32]) -> usize {
        let total: u32 = ws.iter().sum();
        let mut r = (self.next() % u64::from(total)) as u32;
        for (i, w) in ws.iter().enumerate() {
            if r < *w {
                return i;
            }
            r -= w;
        }
        ws.len() - 1
    }
}

// ---------------------------------------------------------------------------
// Terms
// ---------------------------------------------------------------------------

fn mk(t: Term) -> Tm {
    Rc::new(t)
}
fn lab(s: &str) -> Tm {
    mk(Term::Lab(Rc::from(s)))
}
fn unit() -> Tm {
    lab("()")
}
fn var(i: usize) -> Tm {
    mk(Term::Var(i as u64))
}
fn tup(q: Quan, a: Tm, b: Tm) -> Tm {
    mk(Term::Tup(q, a, b))
}
fn app(q: Quan, f: Tm, x: Tm) -> Tm {
    mk(Term::App(q, f, x))
}
fn lam(q: Quan, f: Tm) -> Tm {
    mk(Term::Lam(q, f))
}
fn prj(h: Tm) -> Tm {
    mk(Term::Prj(h))
}
fn mat(k: &str, h: Tm, m: Tm) -> Tm {
    mk(Term::Mat(Rc::from(k), h, m))
}
fn efq() -> Tm {
    mk(Term::Efq)
}
fn reference(name: &str) -> Tm {
    mk(Term::Ref(Rc::from(name)))
}

/// The labels of the stored definitions. The run labels are the same
/// spellings, so the input values match the stored matches.
const LABELS: [&str; 4] = ["A", "B", "C", "D"];
const CELL: &str = "Con";
const END: &str = "Nil";
const RECORD: &str = "Rec";
const ZERO: &str = "Zero";
const SUCC: &str = "Succ";
const QUANTITY_LABELS: [&str; 3] = ["Q0", "Q1", "Q2"];
/// Labels of other lengths: empty, longer than one word, two words, more,
/// and with dots.
const ODD_LABELS: [&str; 5] = [
    "",
    "xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx",
    "yyyyyyyyyyyyyyyyyyyyyyyyyyyyyyyyyyyyyyyyyyyyyyyyyyyyyyyyyyyyyyyy",
    "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz",
    "Very.Long.Dotted.Name",
];

/// When the nodes left for a definition fall to minus this number, every
/// term that is still to make is a smallest value.
const HARD: i64 = 60;

// ---------------------------------------------------------------------------
// Types of the discipline
// ---------------------------------------------------------------------------

/// The types that guide the generator. They are not stored: the store does
/// not check types. `Nat` and `List` are the values of the run's inputs.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Ty {
    Lab,
    Unit,
    Nat,
    List,
    /// The labels `Q0`, `Q1` and `Q2`, the arguments of `Min`.
    Ql,
    /// `Rfl`.
    Pf,
    /// A closure of `Typ`, `All`, `Sig`, `Enu` or `Eql`.
    Junk,
    Pair(Quan, Box<Ty>, Box<Ty>),
    Fun(Quan, Box<Ty>, Box<Ty>),
}

fn pair_ty(q: Quan, a: Ty, b: Ty) -> Ty {
    Ty::Pair(q, Box::new(a), Box::new(b))
}

/// `(.k, ())`, the shape of a result.
fn res_ty() -> Ty {
    pair_ty(Quan::Q1, Ty::Lab, Ty::Unit)
}

/// The record of a part: `(.Rec, ((.x, ()), ((.y, ()), ((.z, ()), ()))))`.
fn rec_ty() -> Ty {
    pair_ty(
        Quan::Q1,
        Ty::Lab,
        pair_ty(Quan::Q1, res_ty(), pair_ty(Quan::Q1, res_ty(), pair_ty(Quan::Q1, res_ty(), Ty::Unit))),
    )
}

/// Whether the values of a type are data (`MACHINE.md`, section 4.3).
fn is_data(t: &Ty) -> bool {
    match t {
        Ty::Lab | Ty::Unit | Ty::Nat | Ty::List | Ty::Ql | Ty::Pf => true,
        Ty::Junk | Ty::Fun(..) => false,
        Ty::Pair(q, a, b) => is_data(b) && (!quan_live(*q) || is_data(a)),
    }
}

// ---------------------------------------------------------------------------
// Definitions
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum DefKind {
    /// Lambdas for the parameters, then a leaf.
    Flat,
    /// Lambdas, and the last parameter split by a case tree at the top.
    Tree,
    /// Recursion down a number: an optional first parameter, then the
    /// number, split at the top.
    NatRec { extra: bool },
    /// Recursion down a list.
    ListRec { extra: bool },
}

#[derive(Clone, Debug)]
struct Sig {
    name: String,
    params: Vec<(Quan, Ty)>,
    ret: Ty,
    kind: DefKind,
}

/// One variable of the context: its type, the quantity of its binder, and
/// the number of live uses so far.
#[derive(Clone, Debug)]
struct Var {
    ty: Ty,
    q: Quan,
    uses: u32,
}

/// The arguments of a recursive call that descends: the levels of the
/// variables, in the order of the parameters, with the quantity of each
/// application.
#[derive(Clone, Debug)]
struct RecCall {
    args: Vec<(Quan, usize)>,
}

struct Gen {
    rng: Rng,
    ctx: Vec<Var>,
    sigs: Vec<Sig>,
    cur: usize,
    rec: Option<RecCall>,
    /// The chance, per mille, that a choice breaks the type discipline.
    chaos: u32,
    /// Nodes left for the current definition.
    budget: i64,
    chaotic: u64,
}

impl Gen {
    fn level_index(&self, level: usize) -> usize {
        self.ctx.len() - 1 - level
    }

    fn usable(&self, level: usize) -> bool {
        let v = &self.ctx[level];
        quan_live(v.q) && (v.q == Quan::Q2 || v.uses == 0)
    }

    fn use_var(&mut self, level: usize) -> Tm {
        self.ctx[level].uses += 1;
        var(self.level_index(level))
    }

    fn push(&mut self, ty: Ty, q: Quan) {
        self.ctx.push(Var { ty, q, uses: 0 });
    }

    fn pop(&mut self) {
        self.ctx.pop();
    }

    fn label(&mut self) -> &'static str {
        if self.rng.chance(30) {
            return self.rng.pick(&["()", ZERO, CELL, "E"]);
        }
        if self.rng.chance(40) {
            return self.rng.pick(&ODD_LABELS);
        }
        self.rng.pick(&LABELS)
    }

    /// A quantity for a binder of a value of type `t`.
    fn binder_q(&mut self, t: &Ty, allow_zero: bool) -> Quan {
        let r = self.rng.below(10);
        if allow_zero && r == 0 {
            Quan::Q0
        } else if is_data(t) && r < 6 {
            Quan::Q2
        } else {
            Quan::Q1
        }
    }

    /// A random type, small.
    fn rand_ty(&mut self, depth: u32) -> Ty {
        let ws = [30, 4, 10, 8, 3, 2, 3, 12, 4, if depth > 0 { 6 } else { 0 }, if depth > 0 { 6 } else { 0 }];
        match self.rng.weighted(&ws) {
            0 => Ty::Lab,
            1 => Ty::Unit,
            2 => Ty::Nat,
            3 => Ty::List,
            4 => Ty::Ql,
            5 => Ty::Pf,
            6 => Ty::Junk,
            7 => res_ty(),
            8 => rec_ty(),
            9 => {
                let q = if self.rng.chance(150) { Quan::Q0 } else { Quan::Q1 };
                let a = self.rand_ty(depth - 1);
                let b = self.rand_ty(depth - 1);
                pair_ty(q, a, b)
            }
            _ => {
                let q = if self.rng.chance(100) { Quan::Q0 } else { *self.rng.pick(&[Quan::Q1, Quan::Q2]) };
                let a = self.rand_ty(depth - 1);
                let b = self.rand_ty(depth - 1);
                Ty::Fun(q, Box::new(a), Box::new(b))
            }
        }
    }

    // ---- Dead terms ----

    /// A term at a dead position: any kind, closed under the context and
    /// `local` binders, and never run. It may name any definition.
    fn dead(&mut self, d: u32, local: usize) -> Tm {
        self.budget -= 1;
        let scope = self.ctx.len() + local;
        let leaf = d == 0 || self.budget <= 0;
        let k = if leaf { self.rng.below(7) } else { self.rng.below(19) };
        match k {
            0 if scope > 0 => var(self.rng.below(scope)),
            1 if !self.sigs.is_empty() && self.rng.chance(700) => {
                let j = self.rng.below(self.sigs.len());
                reference(&self.sigs[j].name.clone())
            }
            2 => {
                let n = 1 + self.rng.below(3);
                let ks: Vec<Rc<str>> = (0..n).map(|_| Rc::from(self.label())).collect();
                mk(Term::Enu(ks.into()))
            }
            3 => mk(Term::Typ(lab(self.rng.pick(&["Q1", "Q2"])))),
            4 => mk(Term::Rfl),
            5 => efq(),
            6 | 0 | 1 => lab(self.label()),
            7 => {
                let q = *self.rng.pick(&[Quan::Q0, Quan::Q1, Quan::Q2]);
                let a = self.dead(d - 1, local);
                let b = self.dead(d - 1, local + 1);
                mk(Term::All(q, a, b))
            }
            8 => {
                let q = *self.rng.pick(&[Quan::Q0, Quan::Q1, Quan::Q2]);
                let a = self.dead(d - 1, local);
                let b = self.dead(d - 1, local + 1);
                mk(Term::Sig(q, a, b))
            }
            9 => {
                let q = *self.rng.pick(&[Quan::Q0, Quan::Q1, Quan::Q2]);
                lam(q, self.dead(d - 1, local + 1))
            }
            10 => {
                let q = *self.rng.pick(&[Quan::Q0, Quan::Q1, Quan::Q2]);
                let f = self.dead(d - 1, local);
                app(q, f, self.dead(d - 1, local))
            }
            11 => {
                let q = *self.rng.pick(&[Quan::Q0, Quan::Q1]);
                let a = self.dead(d - 1, local);
                tup(q, a, self.dead(d - 1, local))
            }
            12 => {
                let a = self.dead(d - 1, local);
                let b = self.dead(d - 1, local);
                mk(Term::Eql(a, b, self.dead(d - 1, local)))
            }
            13 => {
                let a = self.dead(d - 1, local);
                mk(Term::Min(a, self.dead(d - 1, local)))
            }
            14 => prj(self.dead(d - 1, local)),
            15 => {
                let k = self.label();
                let h = self.dead(d - 1, local);
                mat(k, h, self.dead(d - 1, local))
            }
            16 => {
                let q = *self.rng.pick(&[Quan::Q0, Quan::Q1, Quan::Q2]);
                let v = self.dead(d - 1, local);
                mk(Term::Let(q, v, self.dead(d - 1, local + 1)))
            }
            17 => {
                let x = self.dead(d - 1, local);
                mk(Term::Ann(x, self.dead(d - 1, local)))
            }
            _ => {
                let e = self.dead(d - 1, local);
                let p = self.dead(d - 1, local + 2);
                mk(Term::Rwt(e, p, self.dead(d - 1, local)))
            }
        }
    }

    // ---- Live terms ----

    /// A term of type `ty` at a live position.
    fn live(&mut self, ty: &Ty, d: u32) -> Tm {
        self.budget -= 1;
        if self.budget <= -HARD {
            return self.atom(ty);
        }
        if self.budget > 0 && self.rng.chance(self.chaos) {
            let other = self.rand_ty(1);
            if &other != ty {
                self.chaotic += 1;
                return self.live(&other, d.saturating_sub(1));
            }
        }
        let small = d == 0 || self.budget <= 0;
        let vars: Vec<usize> = (0..self.ctx.len()).filter(|&l| self.ctx[l].ty == *ty && self.usable(l)).collect();
        let funs: Vec<usize> = (0..self.ctx.len())
            .filter(|&l| matches!(&self.ctx[l].ty, Ty::Fun(_, _, b) if **b == *ty) && self.usable(l))
            .collect();
        let calls: Vec<usize> = (0..self.cur).filter(|&j| self.sigs[j].ret == *ty).collect();
        let selfcall = self.rec.is_some() && self.sigs[self.cur].ret == *ty;
        let labs = (0..self.ctx.len()).any(|l| self.ctx[l].ty == Ty::Lab && self.usable(l));
        let w = |on: bool, x: u32| if on { x } else { 0 };
        // Var, Cons, Let, Ann, Beta, CallDef, ApplyVar, SplitLab, SplitPair,
        // SplitNat, SplitList, Rwt, SelfCall, Min
        let ws = [
            w(!vars.is_empty(), if small { 40 } else { 14 }),
            if small { 30 } else { 14 },
            w(!small, 7),
            w(!small, 3),
            w(!small, 6),
            w(!calls.is_empty(), if small { 10 } else { 12 }),
            w(!funs.is_empty(), 10),
            w(!small, if labs { 12 } else { 6 }),
            w(!small, 7),
            w(!small, 6),
            w(!small, 6),
            w(!small, 2),
            w(selfcall, if small { 25 } else { 14 }),
            w(!small && *ty == Ty::Lab, 3),
        ];
        let d1 = d.saturating_sub(1);
        match self.rng.weighted(&ws) {
            0 => {
                let l = *self.rng.pick(&vars);
                self.use_var(l)
            }
            1 => self.cons(ty, d),
            2 => {
                let t = self.rand_ty(1);
                let q = self.binder_q(&t, true);
                let v = if quan_live(q) { self.live(&t, d1) } else { self.dead(2, 0) };
                self.push(t, q);
                let f = self.live(ty, d1);
                self.pop();
                mk(Term::Let(q, v, f))
            }
            3 => {
                let x = self.live(ty, d1);
                mk(Term::Ann(x, self.dead(2, 0)))
            }
            4 => self.beta(ty, d1),
            5 => {
                let j = *self.rng.pick(&calls);
                self.call(j, self.sigs[j].params.len(), d1)
            }
            6 => {
                let l = *self.rng.pick(&funs);
                let Ty::Fun(q, a, _) = self.ctx[l].ty.clone() else { unreachable!() };
                let f = self.use_var(l);
                let x = if quan_live(q) { self.live(&a, d1) } else { self.dead(1, 0) };
                app(q, f, x)
            }
            7 => {
                let x = self.live(&Ty::Lab, d1);
                let t = self.lab_tree(ty, Quan::Q1, d1);
                app(Quan::Q1, t, x)
            }
            8 => {
                let p = if self.rng.chance(300) {
                    rec_ty()
                } else if self.rng.chance(300) {
                    res_ty()
                } else {
                    let q = if self.rng.chance(150) { Quan::Q0 } else { Quan::Q1 };
                    pair_ty(q, self.rand_ty(1), self.rand_ty(1))
                };
                let Ty::Pair(r, a, b) = p.clone() else { unreachable!() };
                let x = self.live(&p, d1);
                let t = self.pair_tree(r, &a, &b, ty, Quan::Q1, d1);
                app(Quan::Q1, t, x)
            }
            9 => {
                let x = self.live(&Ty::Nat, d1);
                let t = self.nat_tree(ty, d1);
                app(Quan::Q1, t, x)
            }
            10 => {
                let x = self.live(&Ty::List, d1);
                let t = self.list_tree(ty, d1);
                app(Quan::Q1, t, x)
            }
            11 => {
                let e = self.live(&Ty::Pf, d1);
                let p = self.dead(1, 2);
                let f = self.live(ty, d1);
                mk(Term::Rwt(e, p, f))
            }
            12 => self.self_call(),
            _ => {
                let a = self.live(&Ty::Ql, d1);
                mk(Term::Min(a, self.live(&Ty::Ql, d1)))
            }
        }
    }

    /// The smallest value of a type, with no variable and no call.
    fn atom(&mut self, ty: &Ty) -> Tm {
        match ty {
            Ty::Lab => lab(self.label()),
            Ty::Unit => unit(),
            Ty::Nat => tup(Quan::Q1, lab(ZERO), unit()),
            Ty::List => tup(Quan::Q1, lab(END), unit()),
            Ty::Ql => lab("Q1"),
            Ty::Pf => mk(Term::Rfl),
            Ty::Junk => efq(),
            Ty::Pair(q, a, b) => {
                let x = if quan_live(*q) { self.atom(a) } else { unit() };
                let y = self.atom(b);
                tup(*q, x, y)
            }
            Ty::Fun(q, _, b) => lam(*q, self.atom(b)),
        }
    }

    /// `(λq x => body) arg`, or with a quantity that does not match, on
    /// purpose, now and then.
    fn beta(&mut self, ty: &Ty, d: u32) -> Tm {
        let t = self.rand_ty(1);
        let mut q = self.binder_q(&t, true);
        let mut p = q;
        if self.rng.chance(self.chaos) {
            self.chaotic += 1;
            match self.rng.below(3) {
                0 => p = if quan_live(q) { Quan::Q0 } else { Quan::Q1 },
                1 => {
                    p = Quan::Q2;
                    q = Quan::Q1;
                }
                _ => q = if quan_live(p) { Quan::Q0 } else { Quan::Q1 },
            }
        }
        let x = if quan_live(q) { self.live(&t, d) } else { self.dead(1, 0) };
        self.push(t, p);
        let body = self.live(ty, d);
        self.pop();
        app(q, lam(p, body), x)
    }

    /// Definition `j` applied to its first `n` parameters.
    fn call(&mut self, j: usize, n: usize, d: u32) -> Tm {
        let sig = self.sigs[j].clone();
        let mut f = reference(&sig.name);
        for (q, t) in sig.params.iter().take(n) {
            let x = if quan_live(*q) { self.live(t, d) } else { self.dead(1, 0) };
            f = app(*q, f, x);
        }
        f
    }

    /// The call of the current definition on arguments that descend.
    fn self_call(&mut self) -> Tm {
        let rc = self.rec.clone().expect("a recursive definition");
        let mut f = reference(&self.sigs[self.cur].name.clone());
        for (q, level) in rc.args {
            self.ctx[level].uses += 1;
            f = app(q, f, var(self.level_index(level)));
        }
        f
    }

    /// A value of type `ty` made by its own constructor.
    fn cons(&mut self, ty: &Ty, d: u32) -> Tm {
        let d1 = d.saturating_sub(1);
        match ty {
            Ty::Lab => lab(self.label()),
            Ty::Unit => unit(),
            Ty::Pf => mk(Term::Rfl),
            Ty::Ql => {
                if d > 0 && self.rng.chance(400) {
                    let a = self.live(&Ty::Ql, d1);
                    let b = if self.rng.chance(self.chaos) {
                        self.chaotic += 1;
                        lab(self.label())
                    } else {
                        self.live(&Ty::Ql, d1)
                    };
                    mk(Term::Min(a, b))
                } else {
                    lab(self.rng.pick(&QUANTITY_LABELS))
                }
            }
            Ty::Junk => match self.rng.below(6) {
                0 => mk(Term::Typ(self.dead(1, 0))),
                1 => {
                    let a = self.dead(1, 0);
                    mk(Term::All(Quan::Q1, a, self.dead(1, 1)))
                }
                2 => {
                    let a = self.dead(1, 0);
                    mk(Term::Sig(Quan::Q1, a, self.dead(1, 1)))
                }
                3 => {
                    let ks: Vec<Rc<str>> = vec![Rc::from(self.label()), Rc::from(self.label())];
                    mk(Term::Enu(ks.into()))
                }
                4 => {
                    let a = self.dead(1, 0);
                    let b = self.dead(1, 0);
                    mk(Term::Eql(a, b, self.dead(1, 0)))
                }
                _ => efq(),
            },
            Ty::Nat => {
                if d == 0 || self.rng.chance(350) {
                    tup(Quan::Q1, lab(ZERO), unit())
                } else {
                    let n = self.live(&Ty::Nat, d1);
                    tup(Quan::Q1, lab(SUCC), tup(Quan::Q1, n, unit()))
                }
            }
            Ty::List => {
                if d == 0 || self.rng.chance(400) {
                    tup(Quan::Q1, lab(END), unit())
                } else {
                    let r = self.live(&rec_ty(), d1);
                    let rest = self.live(&Ty::List, d1);
                    tup(Quan::Q1, lab(CELL), tup(Quan::Q1, r, tup(Quan::Q1, rest, unit())))
                }
            }
            Ty::Pair(q, a, b) => {
                let x = if quan_live(*q) { self.live(a, d1) } else { self.dead(1, 0) };
                let y = self.live(b, d1);
                tup(*q, x, y)
            }
            Ty::Fun(q, a, b) => {
                let partial: Vec<usize> = (0..self.cur)
                    .filter(|&j| {
                        let s = &self.sigs[j];
                        s.ret == **b && s.params.last().is_some_and(|(pq, pt)| pq == q && pt == &**a)
                    })
                    .collect();
                let r = self.rng.below(10);
                if !partial.is_empty() && r < 3 {
                    let j = *self.rng.pick(&partial);
                    let n = self.sigs[j].params.len() - 1;
                    self.call(j, n, d1)
                } else if quan_live(*q) && **a == Ty::Lab && r < 6 {
                    self.lab_tree(b, *q, d1)
                } else if let (true, Ty::Pair(pr, pa, pb), true) = (quan_live(*q), &**a, r < 6) {
                    self.pair_tree(*pr, pa, pb, b, *q, d1)
                } else {
                    self.push((**a).clone(), *q);
                    let body = self.live(b, d1);
                    self.pop();
                    lam(*q, body)
                }
            }
        }
    }

    // ---- Case trees ----

    /// `λ{.k1: h1; λ{.k2: h2; ... default}}`, a function of a label applied
    /// at quantity `q`. The default is `λ{}` or a lambda.
    fn lab_tree(&mut self, ret: &Ty, q: Quan, d: u32) -> Tm {
        let n = 1 + self.rng.below(3);
        let mut ks: Vec<&'static str> = Vec::new();
        for _ in 0..n {
            ks.push(self.label());
        }
        let default = if self.rng.chance(300) {
            efq()
        } else {
            let p = if q == Quan::Q2 || self.rng.chance(500) { Quan::Q2 } else { Quan::Q1 };
            self.push(Ty::Lab, p);
            let body = self.live(ret, d);
            self.pop();
            lam(p, body)
        };
        let mut arms: Vec<Tm> = Vec::new();
        for _ in 0..n {
            arms.push(self.live(ret, d));
        }
        let mut t = default;
        for (k, h) in ks.into_iter().zip(arms).rev() {
            t = mat(k, h, t);
        }
        t
    }

    /// `λ{(,): λa => λb => body}` for a pair `(r a, b)` applied at quantity
    /// `q`: rule A2 gives `a` at `fld(r, q)` and `b` at `q`.
    fn pair_tree(&mut self, r: Quan, a: &Ty, b: &Ty, ret: &Ty, q: Quan, d: u32) -> Tm {
        let fa = quan_fld(r, q);
        let qa = if !quan_live(fa) {
            Quan::Q0
        } else if is_data(a) && self.rng.chance(600) {
            Quan::Q2
        } else {
            Quan::Q1
        };
        let qb = if is_data(b) && self.rng.chance(600) { Quan::Q2 } else { Quan::Q1 };
        self.push(a.clone(), qa);
        self.push(b.clone(), qb);
        let body = self.live(ret, d);
        self.pop();
        self.pop();
        prj(lam(qa, lam(qb, body)))
    }

    /// The split of a number:
    /// `λ{(,): λ{.Zero: λ{(): z; λ{}}; λ{.Succ: λ{(,): λm => λ{(): s; λ{}}}; λ{}}}}`.
    fn nat_tree(&mut self, ret: &Ty, d: u32) -> Tm {
        let z = self.live(ret, d);
        self.push(Ty::Nat, Quan::Q2);
        let s = self.live(ret, d);
        self.pop();
        nat_split(z, s)
    }

    /// The split of a list:
    /// `λ{(,): λ{.Nil: λ{(): z; λ{}}; λ{.Con: λ{(,): λhd => λ{(,): λtl => λ{(): s; λ{}}}}; λ{}}}}`.
    fn list_tree(&mut self, ret: &Ty, d: u32) -> Tm {
        let z = self.live(ret, d);
        self.push(rec_ty(), Quan::Q2);
        self.push(Ty::List, Quan::Q2);
        let s = self.live(ret, d);
        self.pop();
        self.pop();
        list_split(z, s)
    }
}

fn nat_split(z: Tm, s: Tm) -> Tm {
    let zero_arm = mat("()", z, efq());
    let succ_arm = prj(lam(Quan::Q2, mat("()", s, efq())));
    prj(mat(ZERO, zero_arm, mat(SUCC, succ_arm, efq())))
}

fn list_split(z: Tm, s: Tm) -> Tm {
    let end_arm = mat("()", z, efq());
    let cell_arm = prj(lam(Quan::Q2, prj(lam(Quan::Q2, mat("()", s, efq())))));
    prj(mat(END, end_arm, mat(CELL, cell_arm, efq())))
}

// ---------------------------------------------------------------------------
// Books
// ---------------------------------------------------------------------------

struct Book {
    defs: Vec<Def>,
    entry: String,
    /// "random", or the name of a fixed shape.
    shape: &'static str,
}

fn make_sigs(rng: &mut Rng, chaos: u32, helpers: usize) -> Vec<Sig> {
    let mut g =
        Gen { rng: Rng(rng.next()), ctx: vec![], sigs: vec![], cur: 0, rec: None, chaos, budget: 0, chaotic: 0 };
    let mut sigs = Vec::new();
    for i in 0..helpers {
        let kind = match g.rng.below(10) {
            0..=2 => DefKind::NatRec { extra: g.rng.chance(400) },
            3..=4 => DefKind::ListRec { extra: g.rng.chance(400) },
            5..=6 => DefKind::Tree,
            _ => DefKind::Flat,
        };
        let ret = match g.rng.below(6) {
            0 | 1 => Ty::Lab,
            2 => res_ty(),
            3 => Ty::Nat,
            4 => Ty::List,
            _ => g.rand_ty(1),
        };
        let params = match kind {
            DefKind::NatRec { extra } | DefKind::ListRec { extra } => {
                let mut ps = Vec::new();
                if extra {
                    ps.push((Quan::Q2, Ty::Lab));
                }
                let t = if matches!(kind, DefKind::NatRec { .. }) { Ty::Nat } else { Ty::List };
                ps.push((Quan::Q1, t));
                ps
            }
            DefKind::Flat | DefKind::Tree => {
                let n = 1 + g.rng.below(3);
                let mut ps = Vec::new();
                for k in 0..n {
                    let t = if kind == DefKind::Tree && k == n - 1 {
                        match g.rng.below(4) {
                            0 => Ty::Lab,
                            1 => Ty::Nat,
                            2 => Ty::List,
                            _ => rec_ty(),
                        }
                    } else {
                        g.rand_ty(1)
                    };
                    let q = if kind == DefKind::Tree && k == n - 1 { Quan::Q1 } else { g.binder_q(&t, true) };
                    ps.push((q, t));
                }
                ps
            }
        };
        sigs.push(Sig { name: format!("d{i}"), params, ret, kind });
    }
    let n_q = if g.rng.chance(chaos) { Quan::Q0 } else { *g.rng.pick(&[Quan::Q1, Quan::Q2]) };
    let l_q = *g.rng.pick(&[Quan::Q1, Quan::Q2]);
    let ret = if g.rng.chance(80) { g.rand_ty(1) } else { res_ty() };
    let kind = if g.rng.chance(300) { DefKind::Tree } else { DefKind::Flat };
    sigs.push(Sig { name: "main".to_string(), params: vec![(n_q, Ty::Nat), (l_q, Ty::List)], ret, kind });
    sigs
}

fn make_book(rng: &mut Rng, chaos: u32, stats: &mut Stats) -> Book {
    let helpers = rng.below(5);
    let sigs = make_sigs(rng, chaos, helpers);
    let mut g =
        Gen { rng: Rng(rng.next()), ctx: vec![], sigs: sigs.clone(), cur: 0, rec: None, chaos, budget: 0, chaotic: 0 };
    let mut defs = Vec::new();
    for (i, sig) in sigs.iter().enumerate() {
        g.cur = i;
        g.ctx.clear();
        g.rec = None;
        g.budget = 60;
        let depth = 2 + g.rng.below(3) as u32;
        let ty = g.dead(2, 0);
        let body = match sig.kind {
            DefKind::Flat => {
                for (q, t) in &sig.params {
                    g.push(t.clone(), *q);
                }
                let mut b = g.live(&sig.ret, depth);
                for (q, _) in sig.params.iter().rev() {
                    g.pop();
                    b = lam(*q, b);
                }
                b
            }
            DefKind::Tree => {
                let (last, rest) = sig.params.split_last().expect("one parameter or more");
                for (q, t) in rest {
                    g.push(t.clone(), *q);
                }
                let mut b = match &last.1 {
                    Ty::Lab => g.lab_tree(&sig.ret, last.0, depth),
                    Ty::Nat => g.nat_tree(&sig.ret, depth),
                    Ty::List => g.list_tree(&sig.ret, depth),
                    Ty::Pair(r, a, bt) => g.pair_tree(*r, a, bt, &sig.ret, last.0, depth),
                    _ => unreachable!(),
                };
                for (q, _) in rest.iter().rev() {
                    g.pop();
                    b = lam(*q, b);
                }
                b
            }
            DefKind::NatRec { extra } | DefKind::ListRec { extra } => {
                if extra {
                    g.push(Ty::Lab, Quan::Q2);
                }
                let z = g.live(&sig.ret, depth);
                let s = if matches!(sig.kind, DefKind::NatRec { .. }) {
                    g.push(Ty::Nat, Quan::Q2);
                    let m = g.ctx.len() - 1;
                    let mut args = if extra { vec![(Quan::Q2, 0)] } else { vec![] };
                    args.push((Quan::Q1, m));
                    g.rec = Some(RecCall { args });
                    let s = g.live(&sig.ret, depth);
                    g.rec = None;
                    g.pop();
                    nat_split(z, s)
                } else {
                    g.push(rec_ty(), Quan::Q2);
                    g.push(Ty::List, Quan::Q2);
                    let tl = g.ctx.len() - 1;
                    let mut args = if extra { vec![(Quan::Q2, 0)] } else { vec![] };
                    args.push((Quan::Q1, tl));
                    g.rec = Some(RecCall { args });
                    let s = g.live(&sig.ret, depth);
                    g.rec = None;
                    g.pop();
                    g.pop();
                    list_split(z, s)
                };
                if extra {
                    g.pop();
                    lam(Quan::Q2, s)
                } else {
                    s
                }
            }
        };
        defs.push(Def { k: Rc::from(sig.name.as_str()), ty, v: body, o: false });
    }
    stats.chaotic_choices += g.chaotic;
    Book { defs, entry: "main".to_string(), shape: "random" }
}

// ---------------------------------------------------------------------------
// Fixed shapes
// ---------------------------------------------------------------------------
//
// Books of fixed shapes, with random parts, for rows that the random books
// reach rarely: the end of a run on values of other shapes, the walk of
// `λ{}` with arguments, applications of values that are not functions, the
// data check and the quantity check at each binder kind, splits at
// quantity 0, matches on values that are not labels, long environments,
// long spines, chains of match nodes, references to a whole member and
// deep pairs.

fn res(k: &str) -> Tm {
    tup(Quan::Q1, lab(k), unit())
}

fn star() -> Tm {
    mk(Term::Typ(lab("Q2")))
}

fn def(name: &str, ty: Tm, body: Tm) -> Def {
    Def { k: Rc::from(name), ty, v: body, o: false }
}

fn any_q(rng: &mut Rng) -> Quan {
    *rng.pick(&[Quan::Q0, Quan::Q1, Quan::Q2])
}

fn live_q(rng: &mut Rng) -> Quan {
    *rng.pick(&[Quan::Q1, Quan::Q2])
}

fn some_label(rng: &mut Rng) -> &'static str {
    if rng.chance(200) { rng.pick(&ODD_LABELS) } else { rng.pick(&LABELS) }
}

/// A value of some shape, for the data check and for applications. `n` is
/// the index of the variable of the argument (a lazy number).
fn odd_value(rng: &mut Rng, n: usize) -> Tm {
    match rng.below(12) {
        0 => lab(some_label(rng)),
        1 => var(n),
        2 => lam(Quan::Q1, var(0)),
        3 => res(some_label(rng)),
        4 => tup(Quan::Q1, lam(Quan::Q1, var(0)), unit()),
        5 => tup(Quan::Q0, lam(Quan::Q1, var(0)), lab(some_label(rng))),
        6 => mk(Term::Rfl),
        7 => star(),
        8 => tup(Quan::Q1, lab("A"), lam(Quan::Q2, var(0))),
        9 => mat("A", res("A"), efq()),
        10 => tup(Quan::Q1, var(n), tup(Quan::Q0, var(n), unit())),
        _ => tup(Quan::Q1, var(n - 1), unit()),
    }
}

/// A term that is never run.
fn dead_leaf(rng: &mut Rng) -> Tm {
    match rng.below(4) {
        0 => lab(some_label(rng)),
        1 => star(),
        2 => mk(Term::Enu(vec![Rc::from("A"), Rc::from("B")].into())),
        _ => efq(),
    }
}

fn main_of(qn: Quan, ql: Quan, x: Tm) -> Tm {
    lam(qn, lam(ql, x))
}

const SHAPES: [&str; 14] = [
    "final value",
    "walk of efq",
    "apply a value",
    "rewrite",
    "meet",
    "data check",
    "walk data check",
    "split at Q0",
    "match a non-label",
    "long environment",
    "long spine",
    "match node chain",
    "reference body",
    "deep pairs",
];

fn shaped_book(rng: &mut Rng) -> Book {
    let shape = rng.below(SHAPES.len());
    let qn = live_q(rng);
    let ql = live_q(rng);
    let mut defs: Vec<Def> = Vec::new();
    let main = match shape {
        // R0 on values of many shapes, lazy values included.
        0 => {
            let x = match rng.below(11) {
                0 => var(1),
                1 => var(0),
                2 => tup(Quan::Q0, lab("A"), unit()),
                3 => tup(Quan::Q1, lab("A"), lab("B")),
                4 => tup(Quan::Q1, mk(Term::Rfl), unit()),
                5 => tup(Quan::Q1, res("A"), unit()),
                6 => tup(Quan::Q1, var(1), unit()),
                7 => tup(Quan::Q1, lab(some_label(rng)), var(0)),
                8 => mk(Term::Rfl),
                9 => lab("A"),
                _ => lam(Quan::Q1, var(0)),
            };
            main_of(qn, ql, x)
        }
        // W4 and W5 on an empty match, and W3 on a pair.
        1 => match rng.below(4) {
            0 => efq(),
            1 => lam(qn, efq()),
            2 => lam(qn, lam(ql, efq())),
            _ => lam(qn, mat("A", res("A"), efq())),
        },
        // A5: the function of an application is not a function.
        2 => {
            let f = match rng.below(10) {
                0 => lab("A"),
                1 => res("A"),
                2 => mk(Term::Rfl),
                3 => star(),
                4 => efq(),
                5 => var(1),
                6 => var(0),
                7 => mk(Term::Enu(vec![Rc::from("A")].into())),
                8 => mk(Term::Eql(lab("A"), lab("A"), star())),
                _ => mk(Term::All(Quan::Q1, star(), star())),
            };
            let q = any_q(rng);
            let x = if quan_live(q) { var(1) } else { dead_leaf(rng) };
            main_of(qn, ql, app(q, f, x))
        }
        // R7: the first child of a rewrite is a proof or not.
        3 => {
            let e = match rng.below(5) {
                0 | 1 => mk(Term::Rfl),
                2 => lab("A"),
                3 => var(1),
                _ => lam(Quan::Q1, var(0)),
            };
            main_of(qn, ql, mk(Term::Rwt(e, dead_leaf(rng), res(some_label(rng)))))
        }
        // R9 on quantity labels and on other values.
        4 => {
            let part = |rng: &mut Rng| match rng.below(8) {
                0..=4 => lab(rng.pick(&QUANTITY_LABELS)),
                5 => lab("A"),
                6 => var(1),
                _ => mk(Term::Min(lab(rng.pick(&QUANTITY_LABELS)), lab(rng.pick(&QUANTITY_LABELS)))),
            };
            let a = part(rng);
            let b = part(rng);
            main_of(qn, ql, tup(Quan::Q1, mk(Term::Min(a, b)), unit()))
        }
        // R6 and A1: the data check and the quantity check.
        5 => {
            let v = odd_value(rng, 1);
            let x = match rng.below(5) {
                0 => mk(Term::Let(Quan::Q2, v, res("A"))),
                1 => mk(Term::Let(Quan::Q1, v, res("B"))),
                2 => {
                    let q = live_q(rng);
                    app(q, lam(Quan::Q2, res("A")), v)
                }
                3 => {
                    // The quantities of the lambda and of the argument.
                    let p = any_q(rng);
                    let q = any_q(rng);
                    let arg = if quan_live(q) { v } else { dead_leaf(rng) };
                    app(q, lam(p, res("A")), arg)
                }
                _ => {
                    // The value is used after the check.
                    mk(Term::Let(Quan::Q2, v, tup(Quan::Q1, lab("A"), tup(Quan::Q1, var(0), var(0)))))
                }
            };
            main_of(qn, ql, x)
        }
        // W1: the data check and the quantity check in a walk.
        6 => {
            let p = any_q(rng);
            defs.push(def("h", star(), lam(p, lam(Quan::Q1, res("A")))));
            let q = any_q(rng);
            let v = if quan_live(q) { odd_value(rng, 1) } else { dead_leaf(rng) };
            main_of(qn, ql, app(Quan::Q1, app(q, reference("h"), v), lab("B")))
        }
        // A2, A3, W2 and W3 at quantity 0.
        7 => {
            let tree =
                if rng.chance(500) { prj(lam(Quan::Q0, lam(Quan::Q0, res("A")))) } else { mat("A", res("A"), efq()) };
            let x = dead_leaf(rng);
            if rng.chance(500) {
                main_of(qn, ql, app(Quan::Q0, tree, x))
            } else {
                defs.push(def("h", star(), tree));
                main_of(qn, ql, app(Quan::Q0, reference("h"), x))
            }
        }
        // A3 and W3 on a lazy value, a pair or a closure.
        8 => {
            let s = match rng.below(4) {
                0 => var(1),
                1 => var(0),
                2 => res("A"),
                _ => lam(Quan::Q1, var(0)),
            };
            let tree = mat("A", res("A"), lam(Quan::Q1, res("B")));
            let x = match rng.below(3) {
                0 => app(Quan::Q1, tree, s),
                1 => mk(Term::Ann(app(Quan::Q1, tree, s), star())),
                _ => {
                    defs.push(def("h", star(), tree));
                    app(Quan::Q1, reference("h"), s)
                }
            };
            main_of(qn, ql, x)
        }
        // Long environments: lookups at every distance.
        9 => {
            let k = 1 + rng.below(90);
            let labels: Vec<&'static str> = (0..k).map(|_| some_label(rng)).collect();
            let j = rng.below(k + 2);
            let mut x = if rng.chance(500) {
                tup(Quan::Q1, var(j), unit())
            } else {
                // A match on the label at distance j, then the label at
                // distance i.
                let i = rng.below(k + 2);
                let hit = labels[rng.below(k)];
                app(Quan::Q1, mat(hit, tup(Quan::Q1, var(i), unit()), lam(Quan::Q2, res("Miss"))), var(j))
            };
            for l in labels.iter().rev() {
                x = mk(Term::Let(Quan::Q2, lab(l), x));
            }
            main_of(Quan::Q2, Quan::Q2, x)
        }
        // A long spine: a definition of m parameters, called with m
        // arguments, gives one of them.
        10 => {
            let m = 1 + rng.below(24);
            let j = rng.below(m);
            let mut body = tup(Quan::Q1, var(j), unit());
            for _ in 0..m {
                body = lam(Quan::Q2, body);
            }
            defs.push(def("h", star(), body));
            let mut x = reference("h");
            for _ in 0..m {
                x = app(Quan::Q2, x, lab(some_label(rng)));
            }
            main_of(qn, ql, x)
        }
        // W6 on a chain of applications: the list split by a pair match of
        // three lambdas, with the number as its third argument.
        11 => {
            let leaf = match rng.below(3) {
                0 => tup(Quan::Q1, var(2), unit()),
                1 => tup(Quan::Q1, var(0), unit()),
                _ => app(Quan::Q1, mat(END, res("Empty"), mat(CELL, res("Cell"), efq())), var(2)),
            };
            let tree = prj(lam(Quan::Q1, lam(Quan::Q1, lam(Quan::Q1, leaf))));
            main_of(Quan::Q1, Quan::Q1, app(Quan::Q1, app(Quan::Q1, tree, var(0)), var(1)))
        }
        // E2 with a key, and with a member of the same group.
        12 => {
            let inner = main_of(qn, ql, res(some_label(rng)));
            if rng.chance(500) {
                defs.push(def("h", star(), inner));
            } else {
                // h names main in its type, so the two are one group.
                defs.push(def("h", reference("main"), inner));
            }
            reference("h")
        }
        // Deep pairs: many frames on the stack.
        _ => {
            let k = 1 + rng.below(80);
            let mut t = lab(some_label(rng));
            for _ in 0..k {
                t = tup(Quan::Q1, lab(some_label(rng)), t);
            }
            let x = if rng.chance(500) { mk(Term::Let(Quan::Q2, t, res("A"))) } else { tup(Quan::Q1, lab("A"), t) };
            main_of(qn, ql, x)
        }
    };
    defs.push(def("main", star(), main));
    Book { defs, entry: "main".to_string(), shape: SHAPES[shape] }
}

// ---------------------------------------------------------------------------
// Inputs
// ---------------------------------------------------------------------------

fn run_labels() -> RunLabels {
    RunLabels::of_labels(CELL.as_bytes(), END.as_bytes(), RECORD.as_bytes(), ZERO.as_bytes(), SUCC.as_bytes())
}

fn make_inputs(rng: &mut Rng, chaos: u32, k: usize) -> (U256, Vec<Part>, RunLabels) {
    let arg = match rng.below(20) {
        0 => U256::pow2(255).expect("2^255"),
        1 => U256::MAX,
        2 => U256::from_u128(1u128 << 64),
        3..=5 => U256::from_u128(6 + rng.below(15) as u128),
        _ => U256::from_u128(rng.below(6) as u128),
    };
    let lengths = [0usize, 1, 2, 3, 5, 8];
    // The first input of a book has no part, the next one part or more.
    let n = match k {
        0 => 0,
        1 => 1 + rng.below(2),
        _ => *rng.pick(&lengths),
    };
    let parts: Vec<Part> = (0..n)
        .map(|_| {
            let mut p = [[0u8; 32]; 3];
            for w in &mut p {
                let l = if rng.chance(100) { *rng.pick(&ODD_LABELS) } else { *rng.pick(&LABELS) };
                *w = keccak256(l.as_bytes());
            }
            p
        })
        .collect();
    let mut labels = run_labels();
    if rng.chance(chaos / 2) {
        match rng.below(5) {
            0 => labels.cell = keccak256(b"Cons"),
            1 => labels.end = keccak256(b"End"),
            2 => labels.record = keccak256(b"Item"),
            3 => labels.zero = keccak256(b"Z"),
            _ => labels.succ = keccak256(b"S"),
        }
    }
    (arg, parts, labels)
}

// ---------------------------------------------------------------------------
// Counts
// ---------------------------------------------------------------------------

#[derive(Default)]
struct Stats {
    books: u64,
    books_refused: u64,
    books_unencoded: u64,
    refusals: BTreeMap<String, u64>,
    cases: u64,
    cases_refused: u64,
    not_ended: u64,
    run: u64,
    value: u64,
    stuck: u64,
    chaotic_choices: u64,
    max_steps: u64,
    total_steps: u64,
    /// For each node kind, by quantity, at a live position of a member
    /// body: the number of run cases that hold it, and of those the number
    /// that ended Value.
    live_kinds: BTreeMap<String, (u64, u64)>,
    dead_kinds: BTreeMap<String, u64>,
    groups_per_case: BTreeMap<usize, u64>,
    /// For each shape of book: the run cases, and of those the number that
    /// ended Value.
    shapes: BTreeMap<&'static str, (u64, u64)>,
    members_per_group: BTreeMap<usize, u64>,
    parts_per_case: BTreeMap<usize, u64>,
    argument_kinds: BTreeMap<&'static str, u64>,
}

fn q_name(q: Quan) -> &'static str {
    match q {
        Quan::Q0 => "Q0",
        Quan::Q1 => "Q1",
        Quan::Q2 => "Q2",
    }
}

fn kind_name(k: &Kind) -> String {
    match k {
        Kind::Var(_) => "Var".into(),
        Kind::Key(_) => "Ref(key)".into(),
        Kind::Member(_) => "Ref(member)".into(),
        Kind::Ann => "Ann".into(),
        Kind::Let(q) => format!("Let {}", q_name(*q)),
        Kind::Typ => "Typ".into(),
        Kind::Min => "Min".into(),
        Kind::All(_) => "All".into(),
        Kind::Lam(q) => format!("Lam {}", q_name(*q)),
        Kind::App(q) => format!("App {}", q_name(*q)),
        Kind::Sig(_) => "Sig".into(),
        Kind::Tup(q) => format!("Tup {}", q_name(*q)),
        Kind::Prj => "Prj".into(),
        Kind::Enu(_) => "Enu".into(),
        Kind::Lab(_) => "Lab".into(),
        Kind::Mat(_) => "Mat".into(),
        Kind::Efq => "Efq".into(),
        Kind::Eql => "Eql".into(),
        Kind::Rfl => "Rfl".into(),
        Kind::Rwt => "Rwt".into(),
    }
}

/// The kinds of the nodes at live and at dead positions of the member
/// bodies of `groups` (`FORMAT.md`, section 7.1).
fn kinds_of(groups: &[Group]) -> (BTreeMap<String, ()>, BTreeMap<String, ()>) {
    let mut live = BTreeMap::new();
    let mut dead = BTreeMap::new();
    for g in groups {
        for m in g.members() {
            let mut stack = vec![(m.body_root, true)];
            while let Some((i, is_live)) = stack.pop() {
                let n = g.node(i);
                let name = kind_name(&n.kind);
                if is_live {
                    live.insert(name, ());
                } else {
                    dead.insert(name, ());
                }
                let qlive = |q: &Quan| *q != Quan::Q0;
                for (c, &child) in n.children().iter().enumerate() {
                    let l = is_live
                        && match &n.kind {
                            Kind::Ann => c == 0,
                            Kind::Let(q) => c == 1 || qlive(q),
                            Kind::Lam(_) | Kind::Prj | Kind::Mat(_) | Kind::Min => true,
                            Kind::App(q) => c == 0 || qlive(q),
                            Kind::Tup(q) => c == 1 || qlive(q),
                            Kind::Rwt => c != 1,
                            _ => false,
                        };
                    stack.push((child, l));
                }
            }
        }
    }
    (live, dead)
}

// ---------------------------------------------------------------------------
// The case files
// ---------------------------------------------------------------------------

fn word_u64(v: u64) -> [u8; 32] {
    let mut w = [0u8; 32];
    w[24..].copy_from_slice(&v.to_be_bytes());
    w
}

/// The ABI encoding of the case tuple, as `abi.encode` of a struct with
/// dynamic fields gives it: one offset word, then the tuple. The arguments
/// are the fields of the tuple.
#[allow(clippy::too_many_arguments)]
fn abi_case(
    labels: &RunLabels,
    entry: &Key,
    arg: &U256,
    status: u8,
    result: &Key,
    steps: u64,
    parts: &[Part],
    groups: &[Vec<u8>],
) -> Vec<u8> {
    let mut head: Vec<u8> = Vec::new();
    for w in [labels.cell, labels.end, labels.record, labels.zero, labels.succ] {
        head.extend_from_slice(&w);
    }
    head.extend_from_slice(entry);
    head.extend_from_slice(&arg.0);
    head.extend_from_slice(&word_u64(u64::from(status)));
    head.extend_from_slice(result);
    head.extend_from_slice(&word_u64(steps));
    let head_len = 12 * 32;
    // The parts.
    let mut parts_enc: Vec<u8> = Vec::new();
    parts_enc.extend_from_slice(&word_u64(parts.len() as u64));
    for p in parts {
        for w in p {
            parts_enc.extend_from_slice(w);
        }
    }
    // The groups: the count, an offset for each, then each one.
    let mut groups_enc: Vec<u8> = Vec::new();
    groups_enc.extend_from_slice(&word_u64(groups.len() as u64));
    let mut bodies: Vec<u8> = Vec::new();
    let offsets_len = 32 * groups.len();
    for g in groups {
        groups_enc.extend_from_slice(&word_u64((offsets_len + bodies.len()) as u64));
        bodies.extend_from_slice(&word_u64(g.len() as u64));
        bodies.extend_from_slice(g);
        let pad = (32 - g.len() % 32) % 32;
        bodies.extend(std::iter::repeat_n(0u8, pad));
    }
    groups_enc.extend_from_slice(&bodies);
    head.extend_from_slice(&word_u64(head_len as u64));
    head.extend_from_slice(&word_u64((head_len + parts_enc.len()) as u64));
    let mut out = word_u64(32).to_vec();
    out.extend_from_slice(&head);
    out.extend_from_slice(&parts_enc);
    out.extend_from_slice(&groups_enc);
    out
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 5 {
        eprintln!("usage: evaldiff <seed> <books> <bound> <dir>");
        std::process::exit(2);
    }
    let seed: u64 = args[1].parse().expect("a seed");
    let books: u64 = args[2].parse().expect("a number of books");
    let bound: u64 = args[3].parse().expect("a bound on steps");
    let dir = std::path::PathBuf::from(&args[4]);
    std::fs::create_dir_all(&dir).expect("the folder of the cases");
    let inputs_per_book = 3;
    // The chance, per mille, of a choice that breaks the type discipline.
    let chaos = 40;
    // The chance, per mille, that a book has one of the fixed shapes.
    let shaped = 150;

    let mut rng = Rng(seed);
    let mut stats = Stats::default();
    let mut written: u64 = 0;
    let trace = std::env::var_os("EVALDIFF_TRACE").is_some();
    for b in 0..books {
        stats.books += 1;
        if trace {
            eprintln!("book {b}: make");
        }
        let book = if rng.chance(shaped) { shaped_book(&mut rng) } else { make_book(&mut rng, chaos, &mut stats) };
        let shape = book.shape;
        if trace {
            eprintln!("book {b}: encode");
        }
        let bk = lim(book_of(&mut Meter::new(), book.defs));
        let form = match encode(&bk, &book.entry) {
            Ok(f) => f,
            Err(_) => {
                stats.books_unencoded += 1;
                stats.cases += inputs_per_book;
                stats.cases_refused += inputs_per_book;
                continue;
            }
        };
        if trace {
            eprintln!("book {b}: store");
        }
        let mut store = Stored::new();
        let mut refused = None;
        for fg in &form.groups {
            if let Err(r) = store.store(&fg.bytes) {
                refused = Some(r);
                break;
            }
        }
        stats.cases += inputs_per_book;
        if let Some(r) = refused {
            stats.books_refused += 1;
            stats.cases_refused += inputs_per_book;
            *stats.refusals.entry(r.code.name().to_string()).or_default() += 1;
            continue;
        }
        let groups: Vec<Vec<u8>> = form.groups.iter().map(|g| g.bytes.clone()).collect();
        let decoded: Vec<Group> = groups.iter().map(|b| decode(b).expect("a stored group decodes")).collect();
        let (live, dead) = kinds_of(&decoded);
        for k in 0..inputs_per_book {
            let (arg, parts, labels) = make_inputs(&mut rng, chaos, k as usize);
            if trace {
                eprintln!("book {b}: run {k}");
            }
            let mut m = Machine::begin(&store, form.entry, arg, labels, parts.clone()).expect("the entry is stored");
            m.step(bound);
            if trace {
                eprintln!("book {b}: write {k}");
            }
            if !m.is_done() {
                stats.not_ended += 1;
                continue;
            }
            let (status, result, steps) = (m.status(), m.result(), m.steps());
            stats.run += 1;
            let e = stats.shapes.entry(shape).or_default();
            e.0 += 1;
            if status == Status::Value {
                e.1 += 1;
            }
            match status {
                Status::Value => stats.value += 1,
                _ => stats.stuck += 1,
            }
            stats.max_steps = stats.max_steps.max(steps);
            stats.total_steps += steps;
            for name in live.keys() {
                let e = stats.live_kinds.entry(name.clone()).or_default();
                e.0 += 1;
                if status == Status::Value {
                    e.1 += 1;
                }
            }
            for name in dead.keys() {
                *stats.dead_kinds.entry(name.clone()).or_default() += 1;
            }
            *stats.groups_per_case.entry(groups.len()).or_default() += 1;
            for g in &decoded {
                *stats.members_per_group.entry(g.len()).or_default() += 1;
            }
            *stats.parts_per_case.entry(parts.len()).or_default() += 1;
            let ak = if arg.is_zero() {
                "0"
            } else if arg.to_u64().is_some_and(|v| v < 6) {
                "1 to 5"
            } else if arg.to_u64().is_some_and(|v| v < 64) {
                "6 to 63"
            } else {
                "2^64 or more"
            };
            *stats.argument_kinds.entry(ak).or_default() += 1;

            let bin = abi_case(&labels, &form.entry, &arg, status.code(), &result, steps, &parts, &groups);
            std::fs::write(dir.join(format!("case-{written}.bin")), bin).expect("a case file");
            let mut txt = show_all(&decoded);
            let _ = writeln!(txt, "# entry 0x{}", hex(&form.entry));
            let _ = writeln!(txt, "# argument {arg}");
            for (i, p) in parts.iter().enumerate() {
                let name = |h: &Key| {
                    LABELS
                        .iter()
                        .chain(ODD_LABELS.iter())
                        .find(|l| keccak256(l.as_bytes()) == *h)
                        .copied()
                        .unwrap_or("?")
                };
                let _ = writeln!(txt, "# part {i}: {} {} {}", name(&p[0]), name(&p[1]), name(&p[2]));
            }
            if labels != run_labels() {
                let _ = writeln!(txt, "# run labels differ from Con Nil Rec Zero Succ");
            }
            let _ = writeln!(txt, "# expected {} 0x{} in {} steps", status.name(), hex(&result), steps);
            std::fs::write(dir.join(format!("case-{written}.txt")), txt).expect("a text file");
            written += 1;
        }
    }
    std::fs::write(dir.join("count"), written.to_string()).expect("the count file");

    let mut s = String::new();
    let _ = writeln!(s, "seed {seed}, books {books}, bound {bound} steps");
    let _ = writeln!(
        s,
        "books: {} made, {} not encoded, {} refused by the store",
        stats.books, stats.books_unencoded, stats.books_refused
    );
    for (k, v) in &stats.refusals {
        let _ = writeln!(s, "  refused {k}: {v}");
    }
    let _ = writeln!(
        s,
        "cases: {} generated, {} refused by the store, {} not ended within the bound, {} run, {} Value, {} Stuck",
        stats.cases, stats.cases_refused, stats.not_ended, stats.run, stats.value, stats.stuck
    );
    let _ = writeln!(
        s,
        "steps: {} in all, {} at most in one case; choices that break the types: {}",
        stats.total_steps, stats.max_steps, stats.chaotic_choices
    );
    let _ = writeln!(s, "node kinds at live positions of member bodies (cases that hold it, of which Value):");
    for (k, (n, v)) in &stats.live_kinds {
        let _ = writeln!(s, "  {k:12} {n:7} {v:7}");
    }
    let _ = writeln!(s, "node kinds at dead positions of member bodies (cases):");
    for (k, n) in &stats.dead_kinds {
        let _ = writeln!(s, "  {k:12} {n:7}");
    }
    let _ = writeln!(s, "shapes of books (run cases, of which Value):");
    for (k, (n, v)) in &stats.shapes {
        let _ = writeln!(s, "  {k:20} {n:7} {v:7}");
    }
    let _ = writeln!(s, "groups per case: {:?}", stats.groups_per_case);
    let _ = writeln!(s, "members per group (over cases): {:?}", stats.members_per_group);
    let _ = writeln!(s, "parts per case: {:?}", stats.parts_per_case);
    let _ = writeln!(s, "arguments: {:?}", stats.argument_kinds);
    std::fs::write(dir.join("summary.txt"), &s).expect("the summary file");
    print!("{s}");
}
