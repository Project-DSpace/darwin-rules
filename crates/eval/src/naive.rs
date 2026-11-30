//! A direct reading of the relation `Eval` of `bendtt.lean` (lines 1677
//! to 1702), with `Value`, `Values`, `Data` and `Walk` (lines 1624 to
//! 1672), on kernel terms.
//!
//! This evaluator is slow: each step searches the whole term for the place
//! where a rule applies, and the inputs are full terms, not lazy values. It
//! is a second opinion on the machine in tests, on small inputs.
//!
//! `Eval` is a relation, and a term can have more than one rule that
//! applies to it: the rule `call` on a whole spine, and the rule `app_f`
//! with `call` on a shorter spine whose walk already reaches a leaf. Both
//! give the same term (the leaf of `Walk.done` is the leaf applied to the
//! rest of the spine), so [`step`] tries `call` on the whole spine first
//! and the result does not depend on the choice. Every other pair of rules
//! has premises that cannot hold together, because a value does not step
//! (`eval_value`, line 2692).
//!
//! The book holds every member of every stored group, named by its key
//! ([`form::term::key_name`]); labels are the strings of
//! [`form::term::label_name`]. The kernel compares names and labels only
//! for equality, apart from the labels `()`, `Q0`, `Q1` and `Q2`, which
//! stand for themselves.

use std::rc::Rc;

use bendtt_check::env::{book_get, book_of, env_sub};
use bendtt_check::list::List;
use bendtt_check::meter::{Meter, lim};
use bendtt_check::quan::{quan_fld, quan_live, term_qmin};
use bendtt_check::ren::term_takes;
use bendtt_check::subst::{term_inst, term_sub};
use bendtt_check::types::{Arg, Book, Def, Env, Quan, Subst, Term, Tm};
use form::term::{key_name, label_name, member_names, member_terms};
use form::{Key, Stored, keccak256, unhex};

use crate::input::{PartBytes, RunLabelBytes};
use crate::machine::Status;

/// The book of a store: every member of every stored group, named by its
/// key.
pub fn book(store: &Stored) -> Book {
    let mut defs: Vec<Def> = Vec::new();
    for g in store.groups() {
        let names = member_names(g);
        let terms = member_terms(g, &names);
        for ((name, (ty, v)), m) in names.iter().zip(terms).zip(g.members()) {
            defs.push(Def { k: name.clone(), ty, v, o: m.opaque });
        }
    }
    lim(book_of(&mut Meter::new(), defs))
}

/// The bytes of a label, from the string that stands for it: the inverse
/// of [`form::term::label_name`].
pub fn label_bytes(name: &str) -> Vec<u8> {
    match name.strip_prefix('\u{0}') {
        Some(digits) => unhex(digits).expect("label_name writes hex digits after the byte 0x00"),
        None => name.as_bytes().to_vec(),
    }
}

fn mk(t: Term) -> Tm {
    Rc::new(t)
}

fn lab(bytes: &[u8]) -> Tm {
    mk(Term::Lab(label_name(bytes)))
}

fn unit() -> Tm {
    mk(Term::Lab(Rc::from("()")))
}

fn tup(a: Tm, b: Tm) -> Tm {
    mk(Term::Tup(Quan::Q1, a, b))
}

/// `(.x, ())`: a constructor with no fields.
fn field(x: &[u8]) -> Tm {
    tup(lab(x), unit())
}

/// The term that the lazy number `m` stands for (`docs/lazy-inputs.md`,
/// section 2), built from zero up with a loop.
pub fn number_term(m: u64, labels: &RunLabelBytes) -> Tm {
    let mut t = field(&labels.zero);
    for _ in 0..m {
        t = tup(lab(&labels.succ), tup(t, unit()));
    }
    t
}

/// The term that the lazy list from index 0 stands for
/// (`docs/lazy-inputs.md`, section 2), built from the end with a loop.
pub fn list_term(labels: &RunLabelBytes, parts: &[PartBytes]) -> Tm {
    let mut t = field(&labels.end);
    for [x, y, z] in parts.iter().rev() {
        let record = tup(lab(&labels.record), tup(field(x), tup(field(y), tup(field(z), unit()))));
        t = tup(lab(&labels.cell), tup(record, tup(t, unit())));
    }
    t
}

/// The term where a run starts (`MACHINE.md`, section 5.4):
/// `App Q1 (App Q1 (Ref entry) N) L`.
pub fn initial_term(entry: &Key, argument: u64, labels: &RunLabelBytes, parts: &[PartBytes]) -> Tm {
    let r = mk(Term::Ref(Rc::from(key_name(entry).as_str())));
    let inner = mk(Term::App(Quan::Q1, r, number_term(argument, labels)));
    mk(Term::App(Quan::Q1, inner, list_term(labels, parts)))
}

fn is_lab(t: &Term, k: &str) -> bool {
    matches!(t, Term::Lab(l) if &**l == k)
}

fn is_quantity_label(t: &Term) -> bool {
    matches!(t, Term::Lab(l) if matches!(&**l, "Q0" | "Q1" | "Q2"))
}

/// `Data` (lines 1624 to 1627). A loop along the second fields, recursion
/// on the first fields.
pub fn is_data(t: &Tm) -> bool {
    let mut t = t;
    loop {
        match &**t {
            Term::Lab(_) | Term::Rfl => return true,
            Term::Tup(q, a, b) => {
                if quan_live(*q) && !is_data(a) {
                    return false;
                }
                t = b;
            }
            _ => return false,
        }
    }
}

/// `Value` (lines 1652 to 1666). A loop along the second fields of pairs.
pub fn is_value(bk: &Book, m: &mut Meter, t: &Tm) -> bool {
    let mut t = t.clone();
    loop {
        let next = match &*t {
            Term::Lam(..)
            | Term::Prj(_)
            | Term::Mat(..)
            | Term::Efq
            | Term::Lab(_)
            | Term::Rfl
            | Term::Typ(_)
            | Term::All(..)
            | Term::Sig(..)
            | Term::Enu(_)
            | Term::Eql(..) => return true,
            Term::Tup(q, a, b) => {
                if quan_live(*q) && !is_value(bk, m, a) {
                    return false;
                }
                b.clone()
            }
            _ => return is_call_value(bk, m, &t),
        };
        t = next;
    }
}

/// `Values` (lines 1669 to 1672): every live argument is a value.
fn values(bk: &Book, m: &mut Meter, xs: &[Arg]) -> bool {
    xs.iter().all(|(q, x)| !quan_live(*q) || is_value(bk, m, x))
}

/// `Value.call` (line 1665): `Term.spine (Ref k) xs`, whose live arguments
/// are values, and whose walk needs more arguments.
fn is_call_value(bk: &Book, m: &mut Meter, t: &Tm) -> bool {
    let (head, xs) = unspine(t);
    let Term::Ref(k) = &*head else { return false };
    let Some(d) = book_get(bk, k) else { return false };
    values(bk, m, &xs) && matches!(walk(m, &d.v, &List::nil(), xs), Walked::Need)
}

/// The head of an application and its arguments, with the first argument
/// last (so the next argument of a walk is the last element).
fn unspine(t: &Tm) -> (Tm, Vec<Arg>) {
    let mut t = t.clone();
    let mut xs: Vec<Arg> = Vec::new();
    loop {
        let next = match &*t {
            Term::App(q, f, x) => {
                xs.push((*q, x.clone()));
                Some(f.clone())
            }
            _ => None,
        };
        match next {
            Some(f) => t = f,
            None => return (t, xs),
        }
    }
}

/// `Term.spine` (line 273) with the arguments of [`unspine`]'s order.
fn spine(t: Tm, xs: &[Arg]) -> Tm {
    let mut t = t;
    for (q, x) in xs.iter().rev() {
        t = mk(Term::App(*q, t, x.clone()));
    }
    t
}

/// The variable of a match node `App q f (Var v)` (`Term.node`, lines 299
/// to 301), when `f` has a case tree node as its head.
fn match_var(f: &Tm, x: &Tm) -> Option<u64> {
    let Term::Var(v) = &**x else { return None };
    let mut h = f;
    while let Term::App(_, g, _) = &**h {
        h = g;
    }
    if term_takes(h) { Some(*v) } else { None }
}

/// The answer of `Walk`: no rule applies, the walk needs more arguments
/// (`none`), or a leaf (`some t`).
enum Walked {
    Fail,
    Need,
    Leaf(Tm),
}

/// `Walk` (lines 1633 to 1648): a case tree `t` walked on the spine `xs`
/// (first argument last), with the environment `e`.
fn walk(m: &mut Meter, t: &Tm, e: &Env, xs: Vec<Arg>) -> Walked {
    let mut t = t.clone();
    let mut e = e.clone();
    let mut xs = xs;
    loop {
        let cur = t.clone();
        // `app`
        if let Term::App(q, f, x) = &*cur
            && let Some(v) = match_var(f, x)
        {
            let a = lim(env_sub(m, &e, v));
            xs.push((*q, a));
            t = f.clone();
            continue;
        }
        let first = xs.last().cloned();
        match (&*cur, first) {
            // `lam`
            (Term::Lam(p, f), Some((q, x))) => {
                if quan_live(*p) != quan_live(q) || (*p == Quan::Q2 && !is_data(&x)) {
                    return Walked::Fail;
                }
                xs.pop();
                e = lim(List::cons(m, x, &e));
                t = f.clone();
            }
            // `prj`
            (Term::Prj(h), Some((q, x))) => {
                let Term::Tup(r, a, b) = &*x else { return Walked::Fail };
                if !quan_live(q) {
                    return Walked::Fail;
                }
                xs.pop();
                xs.push((q, b.clone()));
                xs.push((quan_fld(*r, q), a.clone()));
                t = h.clone();
            }
            // `hit` and `miss`
            (Term::Mat(k, h, mm), Some((q, x))) => {
                let Term::Lab(j) = &*x else { return Walked::Fail };
                if !quan_live(q) {
                    return Walked::Fail;
                }
                if j == k {
                    xs.pop();
                    t = h.clone();
                } else {
                    t = mm.clone();
                }
            }
            // No rule walks `Efq` on an argument.
            (Term::Efq, Some(_)) => return Walked::Fail,
            // `need`
            (Term::Lam(..) | Term::Prj(_) | Term::Mat(..) | Term::Efq, None) => return Walked::Need,
            // `done`
            _ => {
                let s = lim(term_sub(m, &Subst::Env(e.clone()), &cur));
                return Walked::Leaf(spine(s, &xs));
            }
        }
    }
}

/// The rule `call` (line 1690) on the whole of `t`.
fn call(bk: &Book, m: &mut Meter, t: &Tm) -> Option<Tm> {
    let (head, xs) = unspine(t);
    let Term::Ref(k) = &*head else { return None };
    let d = book_get(bk, k)?;
    if !values(bk, m, &xs) {
        return None;
    }
    match walk(m, &d.v, &List::nil(), xs) {
        Walked::Leaf(u) => Some(u),
        _ => None,
    }
}

/// One step of `Eval` from `t`, or `None` when no rule applies.
pub fn step(bk: &Book, m: &mut Meter, t: &Tm) -> Option<Tm> {
    if let Some(u) = call(bk, m, t) {
        return Some(u);
    }
    match &**t {
        // `ann`
        Term::Ann(x, _) => Some(x.clone()),
        Term::App(q, f, x) => step_app(bk, m, *q, f, x),
        // `lett`, `unlet`
        Term::Let(q, v, f) => {
            if quan_live(*q)
                && let Some(v2) = step(bk, m, v)
            {
                return Some(mk(Term::Let(*q, v2, f.clone())));
            }
            let ok = (!quan_live(*q) || is_value(bk, m, v)) && (*q != Quan::Q2 || is_data(v));
            if ok { Some(lim(term_inst(m, f, v))) } else { None }
        }
        // `tup_a`, `tup_b`
        Term::Tup(q, a, b) => {
            if quan_live(*q)
                && let Some(a2) = step(bk, m, a)
            {
                return Some(mk(Term::Tup(*q, a2, b.clone())));
            }
            if (!quan_live(*q) || is_value(bk, m, a))
                && let Some(b2) = step(bk, m, b)
            {
                return Some(mk(Term::Tup(*q, a.clone(), b2)));
            }
            None
        }
        // `rwt`, `cast`
        Term::Rwt(e, p, f) => {
            if let Some(e2) = step(bk, m, e) {
                return Some(mk(Term::Rwt(e2, p.clone(), f.clone())));
            }
            if matches!(&**e, Term::Rfl) { Some(f.clone()) } else { None }
        }
        // `min_a`, `min_b`, `meet`
        Term::Min(a, b) => {
            if let Some(a2) = step(bk, m, a) {
                return Some(mk(Term::Min(a2, b.clone())));
            }
            if is_value(bk, m, a)
                && let Some(b2) = step(bk, m, b)
            {
                return Some(mk(Term::Min(a.clone(), b2)));
            }
            if is_quantity_label(a) && is_quantity_label(b) { Some(lim(term_qmin(m, a, b))) } else { None }
        }
        _ => None,
    }
}

/// The rules of an application other than `call`: `app_f`, `app_x`,
/// `beta`, `split`, `hit` and `miss`.
fn step_app(bk: &Book, m: &mut Meter, q: Quan, f: &Tm, x: &Tm) -> Option<Tm> {
    if let Some(f2) = step(bk, m, f) {
        return Some(mk(Term::App(q, f2, x.clone())));
    }
    if quan_live(q)
        && is_value(bk, m, f)
        && let Some(x2) = step(bk, m, x)
    {
        return Some(mk(Term::App(q, f.clone(), x2)));
    }
    match &**f {
        Term::Lam(p, body) => {
            let ok = quan_live(*p) == quan_live(q)
                && (!quan_live(q) || is_value(bk, m, x))
                && (*p != Quan::Q2 || is_data(x));
            if ok { Some(lim(term_inst(m, body, x))) } else { None }
        }
        Term::Prj(h) => {
            let Term::Tup(r, a, b) = &**x else { return None };
            if !quan_live(q) || !is_value(bk, m, x) {
                return None;
            }
            let inner = mk(Term::App(quan_fld(*r, q), h.clone(), a.clone()));
            Some(mk(Term::App(q, inner, b.clone())))
        }
        Term::Mat(k, h, mm) => {
            let Term::Lab(j) = &**x else { return None };
            if !quan_live(q) {
                return None;
            }
            if j == k { Some(h.clone()) } else { Some(mk(Term::App(q, mm.clone(), x.clone()))) }
        }
        _ => None,
    }
}

/// Runs `Eval` from `t` until no rule applies. Returns the last term and
/// the number of `Eval` steps. Every run on stored definitions finishes
/// (`halts`, line 3986), so this sets no limit.
pub fn eval(bk: &Book, t: &Tm) -> (Tm, u64) {
    let m = &mut Meter::new();
    let mut t = t.clone();
    let mut n: u64 = 0;
    while let Some(u) = step(bk, m, &t) {
        t = u;
        n += 1;
    }
    (t, n)
}

/// The status and result of a last term, as `MACHINE.md` section 8 gives
/// them: Value with the label hash of `k` when the term is
/// `Tup Q1 (Lab k) (Lab "()")`, and Stuck otherwise.
pub fn answer(t: &Tm) -> (Status, Key) {
    if let Term::Tup(Quan::Q1, a, b) = &**t
        && let Term::Lab(k) = &**a
        && is_lab(b, "()")
    {
        return (Status::Value, keccak256(&label_bytes(k)));
    }
    (Status::Stuck, [0; 32])
}

/// The answer of the naive evaluator on one run.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NaiveRun {
    pub status: Status,
    pub result: Key,
    /// The number of `Eval` steps.
    pub steps: u64,
}

/// Runs the naive evaluator from the term where a run with these inputs
/// starts. The argument is a `u64`, since the term of a number is as large
/// as the number.
pub fn run(store: &Stored, entry: &Key, argument: u64, labels: &RunLabelBytes, parts: &[PartBytes]) -> NaiveRun {
    let bk = book(store);
    let t = initial_term(entry, argument, labels, parts);
    let (last, steps) = eval(&bk, &t);
    let (status, result) = answer(&last);
    NaiveRun { status, result, steps }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn labels() -> RunLabelBytes {
        RunLabelBytes::new(b"Cons", b"Nil", b"Item", b"Zero", b"Succ")
    }

    #[test]
    fn label_strings_back_to_bytes() {
        let all: [&[u8]; 5] = [b"Color.Red", b"()", b"", &[0xff, 0x00], &[0x00, 0x41]];
        for bytes in all {
            assert_eq!(label_bytes(&label_name(bytes)), bytes.to_vec());
        }
    }

    #[test]
    fn input_terms_are_data_and_values() {
        let bk = lim(book_of(&mut Meter::new(), vec![]));
        let m = &mut Meter::new();
        let parts: Vec<PartBytes> = vec![[b"Red".to_vec(), b"Green".to_vec(), b"Blue".to_vec()]; 3];
        for t in [
            number_term(0, &labels()),
            number_term(5, &labels()),
            list_term(&labels(), &[]),
            list_term(&labels(), &parts),
        ] {
            assert!(is_data(&t));
            assert!(is_value(&bk, m, &t));
            assert!(step(&bk, m, &t).is_none());
        }
        assert_eq!(answer(&number_term(0, &labels())), (Status::Value, keccak256(b"Zero")));
        assert_eq!(answer(&number_term(1, &labels())).0, Status::Stuck);
        assert_eq!(answer(&list_term(&labels(), &[])), (Status::Value, keccak256(b"Nil")));
        assert_eq!(answer(&list_term(&labels(), &parts)).0, Status::Stuck);
    }

    #[test]
    fn rules_on_closed_terms() {
        let bk = lim(book_of(&mut Meter::new(), vec![]));
        let m = &mut Meter::new();
        // `meet`: (.Q2 <&> .Q1) goes to .Q1 in one step.
        let t = mk(Term::Min(lab(b"Q2"), lab(b"Q1")));
        let (last, n) = eval(&bk, &t);
        assert_eq!(n, 1);
        assert!(is_lab(&last, "Q1"));
        // `meet` does not apply to other labels: no step.
        assert!(step(&bk, m, &mk(Term::Min(lab(b"A"), lab(b"Q1")))).is_none());
        // `cast` on Rfl, `ann`.
        let t = mk(Term::Rwt(mk(Term::Rfl), unit(), mk(Term::Ann(field(b"A"), unit()))));
        let (last, n) = eval(&bk, &t);
        assert_eq!(n, 2);
        assert_eq!(answer(&last), (Status::Value, keccak256(b"A")));
        // `beta` with the data check: a quantity-2 lambda refuses a lambda.
        let id = mk(Term::Lam(Quan::Q2, mk(Term::Var(0))));
        let t = mk(Term::App(Quan::Q2, id.clone(), id.clone()));
        assert!(step(&bk, m, &t).is_none());
        let t = mk(Term::App(Quan::Q2, id.clone(), field(b"A")));
        let (last, n) = eval(&bk, &t);
        assert_eq!(n, 1);
        assert_eq!(answer(&last), (Status::Value, keccak256(b"A")));
        // `beta` refuses a quantity mismatch: a Q1 lambda at Q0.
        let k = mk(Term::Lam(Quan::Q1, field(b"A")));
        assert!(step(&bk, m, &mk(Term::App(Quan::Q0, k, field(b"B")))).is_none());
        // `split`, then `beta` on the first field. A Q1 pair used at Q1
        // gives its second field at Q1, and the second lambda is at Q0, so
        // no rule applies after that.
        let fst = mk(Term::Prj(mk(Term::Lam(Quan::Q1, mk(Term::Lam(Quan::Q0, mk(Term::Var(1))))))));
        let t = mk(Term::App(Quan::Q1, fst, mk(Term::Tup(Quan::Q1, field(b"A"), unit()))));
        let (last, n) = eval(&bk, &t);
        assert_eq!(n, 2);
        assert!(matches!(&*last, Term::App(Quan::Q1, f, _) if matches!(&**f, Term::Lam(Quan::Q0, _))));
    }
}
