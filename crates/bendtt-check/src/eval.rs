//! Evaluator (bendtt.lean:857-958): `Term.wnf`, `Term.run`, `Term.fire`,
//! `Term.val` (one mutual block, 870-955) and `Ctx.wnf`.
//!
//! # Fuel
//!
//! Each function takes the threaded budget `n` and returns what is left,
//! as Lean does; a caller goes on with `min m n` (comment at 860-865).
//! `Ctx.wnf` starts a fresh [`FUEL`] and throws away what is left (958).
//! In this module and in `equal`, a Lean fuel result named `m` is called
//! `mf`, because `m` is the meter.
//!
//! # Depth, and the tail calls that are loops
//!
//! Each function enters the depth count once when it is called and leaves
//! it when it returns. A call of a function to itself in tail position is
//! a loop in the port and does not count as depth, because it is a jump in
//! the Lean binary: Lean 4.34.0's C emitter writes a function's tail call
//! to itself as `goto _start` (`isTailCall` and `emitTailCall`,
//! src/lean/Lean/Compiler/LCNF/EmitC.lean), and the kernel binary's
//! generated C (`bendtt.c` beside the binary, SHA-256 `83c98a7b...`) has
//! those jumps in `l_Term_wnf` and `l_Term_run` and calls everywhere else
//! (FACTS.md, fact 6). So the Lean binary runs a chain of such steps, up to
//! FUEL long, in one stack frame, and the port does too. Each loop says
//! which Lean calls it stands for. Every other call between these
//! functions is an ordinary call and is counted.

use core::cmp::min;

use crate::env::{book_get, ctx_zeta, env_sub};
use crate::fuel::FUEL;
use crate::list::List;
use crate::meter::{Lim, Meter};
use crate::quan::{quan_fld, term_qmin};
use crate::ren::{term_spine, term_takes, term_unspine};
use crate::subst::{term_inst, term_sub};
use crate::types::{Arg, Book, Ctx, Env, Quan, Step, Subst, Term, Tm};

/// `Term.wnf` (bendtt.lean:872-899): reduces a head on a spine; returns
/// the weak head and the fuel left. The arms, in order:
/// `0, t, xs => (Term.spine t xs, 0)`;
/// `n + 1, Ann x _, xs`; `n + 1, Let q v f, xs`; `n + 1, App q f x, xs`;
/// `n + 1, Rwt e P f, xs`; `n + 1, Min a b, xs`; `n + 1, Ref k, xs`;
/// `n + 1, t, xs` (fires a λ or a λ-match).
///
/// The self tail calls (Ann, Let, App, Rwt on `Rfl`, Ref when the run
/// gives a leaf, and a fired step) are the loop's next round.
#[allow(non_snake_case)]
pub fn term_wnf(m: &mut Meter, ck: &Book, cl: bool, n: u64, t: &Tm, xs: &List<Arg>) -> Lim<(Tm, u64)> {
    use Term::*;
    m.enter()?;
    let mut n = n;
    let mut t = t.clone();
    let mut xs = xs.clone();
    let out = loop {
        // `| 0, t, xs => (Term.spine t xs, 0)`
        if n == 0 {
            break (term_spine(m, &t, &xs)?, 0);
        }
        // `n + 1, ...`: from here `n` is Lean's `n`, the predecessor.
        let n1 = n - 1;
        let cur = t.clone();
        match &*cur {
            // `| n + 1, Ann x _, xs => Term.wnf ck cl n x xs`
            Ann(x, _) => {
                n = n1;
                t = x.clone();
            }
            // `| n + 1, Let q v f, xs =>
            //    let (v, m) := Term.val ck cl n q v
            //    Term.wnf ck cl (min m n) (Term.inst f v) xs`
            Let(q, v, f) => {
                let (v, mf) = term_val(m, ck, cl, n1, *q, v)?;
                let t2 = term_inst(m, f, &v)?;
                n = min(mf, n1);
                t = t2;
            }
            // `| n + 1, App q f x, xs => Term.wnf ck cl n f ((q, x) :: xs)`
            App(q, f, x) => {
                xs = List::cons(m, (*q, x.clone()), &xs)?;
                n = n1;
                t = f.clone();
            }
            // `| n + 1, Rwt e P f, xs =>
            //    match Term.wnf ck cl n e [] with
            //    | (Rfl, m) => Term.wnf ck cl (min m n) f xs
            //    | (e, m)   => (Term.spine (Rwt e P f) xs, m)`
            Rwt(e, P, f) => {
                let (e, mf) = term_wnf(m, ck, cl, n1, e, &List::nil())?;
                match &*e {
                    Rfl => {
                        n = min(mf, n1);
                        t = f.clone();
                    }
                    _ => {
                        let r = m.mk(Rwt(e.clone(), P.clone(), f.clone()))?;
                        break (term_spine(m, &r, &xs)?, mf);
                    }
                }
            }
            // `| n + 1, Min a b, xs =>
            //    let (a, m) := Term.wnf ck cl n a []
            //    let (b, m) := Term.wnf ck cl (min m n) b []
            //    (Term.spine (Term.qmin a b) xs, m)`
            Min(a, b) => {
                let (a, mf) = term_wnf(m, ck, cl, n1, a, &List::nil())?;
                let (b, mf) = term_wnf(m, ck, cl, min(mf, n1), b, &List::nil())?;
                let q = term_qmin(m, &a, &b)?;
                break (term_spine(m, &q, &xs)?, mf);
            }
            // `| n + 1, Ref k, xs =>
            //    match ck.get k with
            //    | some ⟨_, _, v, false⟩ =>
            //      match Term.run ck cl n v [] xs with
            //      | (some t, m) => Term.wnf ck cl (min m n) t []
            //      | (none, m)   => (Term.spine (Ref k) xs, m)
            //    | _ => (Term.spine (Ref k) xs, n)`
            Ref(k) => match book_get(ck, k) {
                Some(d) if !d.o => {
                    let (r, mf) = term_run(m, ck, cl, n1, &d.v, &List::nil(), &xs)?;
                    match r {
                        Some(t2) => {
                            n = min(mf, n1);
                            t = t2;
                            xs = List::nil();
                        }
                        None => {
                            let r = m.mk(Ref(k.clone()))?;
                            break (term_spine(m, &r, &xs)?, mf);
                        }
                    }
                }
                _ => {
                    let r = m.mk(Ref(k.clone()))?;
                    break (term_spine(m, &r, &xs)?, n1);
                }
            },
            // `| n + 1, t, xs =>
            //    match Term.fire ck cl n t [] xs with
            //    | (some (t, e, xs), m) =>
            //      let t := Term.sub (Env.sub e) t
            //      Term.wnf ck cl (min m n) t xs
            //    | (none, m) => (Term.spine t xs, m)`
            _ => {
                let (s, mf) = term_fire(m, ck, cl, n1, &cur, &List::nil(), &xs)?;
                match s {
                    Some((t2, e, xs2)) => {
                        let t2 = term_sub(m, &Subst::Env(e), &t2)?;
                        n = min(mf, n1);
                        t = t2;
                        xs = xs2;
                    }
                    None => break (term_spine(m, &cur, &xs)?, mf),
                }
            }
        }
    };
    m.leave();
    Ok(out)
}

/// `Term.run` (bendtt.lean:903-921): walks a def's case tree on a spine,
/// binding its variables in the environment `e`; some leaf when the walk
/// leaves the tree. The arms, in order:
/// `0, _, _, _ => (none, 0)`; `n + 1, App q f (Var v), e, xs`;
/// `n + 1, t, e, xs`.
///
/// The self tail calls (the App arm when its head takes an argument, and a
/// fired step) are the loop's next round.
pub fn term_run(m: &mut Meter, ck: &Book, cl: bool, n: u64, t: &Tm, e: &Env, xs: &List<Arg>) -> Lim<(Option<Tm>, u64)> {
    m.enter()?;
    let mut n = n;
    let mut t = t.clone();
    let mut e = e.clone();
    let mut xs = xs.clone();
    let out = loop {
        // `| 0, _, _, _ => (none, 0)`
        if n == 0 {
            break (None, 0);
        }
        let n1 = n - 1;
        let cur = t.clone();
        // `| n + 1, App q f (Var v), e, xs =>
        //    if Term.takes (Term.unspine f []).1 then
        //      Term.run ck cl n f e ((q, Env.sub e v) :: xs)
        //    else
        //      let t := Term.sub (Env.sub e) (App q f (Var v))
        //      let t := Term.spine t xs
        //      (some t, n)`
        if let Term::App(q, f, x) = &*cur
            && let Term::Var(v) = &**x
        {
            let (h, _) = term_unspine(m, f, &List::nil())?;
            if term_takes(&h) {
                let a = env_sub(m, &e, *v)?;
                xs = List::cons(m, (*q, a), &xs)?;
                n = n1;
                t = f.clone();
                continue;
            } else {
                let t2 = term_sub(m, &Subst::Env(e.clone()), &cur)?;
                let t2 = term_spine(m, &t2, &xs)?;
                break (Some(t2), n1);
            }
        }
        // `| n + 1, t, e, xs =>
        //    match Term.fire ck cl n t e xs with
        //    | (some (t, e, xs), m) => Term.run ck cl (min m n) t e xs
        //    | (none, m) =>
        //      if Term.takes t then
        //        (none, m)
        //      else
        //        let t := Term.sub (Env.sub e) t
        //        let t := Term.spine t xs
        //        (some t, m)`
        let (s, mf) = term_fire(m, ck, cl, n1, &cur, &e, &xs)?;
        match s {
            Some((t2, e2, xs2)) => {
                n = min(mf, n1);
                t = t2;
                e = e2;
                xs = xs2;
            }
            None => {
                if term_takes(&cur) {
                    break (None, mf);
                } else {
                    let t2 = term_sub(m, &Subst::Env(e.clone()), &cur)?;
                    let t2 = term_spine(m, &t2, &xs)?;
                    break (Some(t2), mf);
                }
            }
        }
    };
    m.leave();
    Ok(out)
}

/// `Term.fire` (bendtt.lean:924-942): fires a λ or a λ-match on its next
/// argument; a λ binds it in `e`. The arms, in order:
/// `n + 1, Lam q f, e, (_, x) :: xs`; `n + 1, Prj h, e, (q, x) :: xs`;
/// `n + 1, Mat k h m, e, (q, x) :: xs`; `n, _, _, _ => (none, n)`.
pub fn term_fire(
    m: &mut Meter,
    ck: &Book,
    cl: bool,
    n: u64,
    t: &Tm,
    e: &Env,
    xs: &List<Arg>,
) -> Lim<(Option<Step>, u64)> {
    use Term::*;
    m.enter()?;
    let out = match (n, &**t, xs.uncons()) {
        // `| n + 1, Lam q f, e, (_, x) :: xs =>
        //    let (x, m) := Term.val ck cl n q x
        //    (some (f, x :: e, xs), m)`
        (1.., Lam(q, f), Some(((_, x), xs))) => {
            let (x, mf) = term_val(m, ck, cl, n - 1, *q, x)?;
            let e = List::cons(m, x, e)?;
            (Some((f.clone(), e, xs.clone())), mf)
        }
        // `| n + 1, Prj h, e, (q, x) :: xs =>
        //    match Term.wnf ck cl n x [] with
        //    | (Tup r a b, n) =>
        //      let xs := (Quan.fld r q, a) :: (q, b) :: xs
        //      (some (h, e, xs), n)
        //    | (_, n)         => (none, n)`
        (1.., Prj(h), Some(((q, x), xs))) => {
            let (w, n2) = term_wnf(m, ck, cl, n - 1, x, &List::nil())?;
            match &*w {
                Tup(r, a, b) => {
                    let xs = List::cons(m, (*q, b.clone()), xs)?;
                    let xs = List::cons(m, (quan_fld(*r, *q), a.clone()), &xs)?;
                    (Some((h.clone(), e.clone(), xs)), n2)
                }
                _ => (None, n2),
            }
        }
        // `| n + 1, Mat k h m, e, (q, x) :: xs =>
        //    match Term.wnf ck cl n x [] with
        //    | (Lab j, n) =>
        //      if j == k then
        //        (some (h, e, xs), n)
        //      else
        //        (some (m, e, (q, Lab j) :: xs), n)
        //    | (_, n)     => (none, n)`
        (1.., Mat(k, h, mm), Some(((q, x), xs))) => {
            let (w, n2) = term_wnf(m, ck, cl, n - 1, x, &List::nil())?;
            match &*w {
                Lab(j) => {
                    if j == k {
                        (Some((h.clone(), e.clone(), xs.clone())), n2)
                    } else {
                        let l = m.mk(Lab(j.clone()))?;
                        let xs = List::cons(m, (*q, l), xs)?;
                        (Some((mm.clone(), e.clone(), xs)), n2)
                    }
                }
                _ => (None, n2),
            }
        }
        // `| n, _, _, _ => (none, n)`
        _ => (None, n),
    };
    m.leave();
    Ok(out)
}

/// `Term.val` (bendtt.lean:945-953): a value bound at `q`; on a closed
/// term, a q=2 one goes to normal form. The arms, in order:
/// `true, n + 1, Q2, t => ...`; `_, n, _, t => (t, n)`.
pub fn term_val(m: &mut Meter, ck: &Book, cl: bool, n: u64, q: Quan, t: &Tm) -> Lim<(Tm, u64)> {
    m.enter()?;
    let out = match (cl, n, q) {
        // `| true, n + 1, Q2, t =>
        //    match Term.wnf ck true n t [] with
        //    | (Tup q a b, m) =>
        //      let (a, m) := Term.val ck true (min m n) (Quan.fld q Q2) a
        //      let (b, m) := Term.val ck true (min m n) Q2 b
        //      (Tup q a b, m)
        //    | r => r`
        (true, 1.., Quan::Q2) => {
            let n1 = n - 1;
            let (w, mf) = term_wnf(m, ck, true, n1, t, &List::nil())?;
            match &*w {
                Term::Tup(q, a, b) => {
                    let (a, mf) = term_val(m, ck, true, min(mf, n1), quan_fld(*q, Quan::Q2), a)?;
                    let (b, mf) = term_val(m, ck, true, min(mf, n1), Quan::Q2, b)?;
                    (m.mk(Term::Tup(*q, a, b))?, mf)
                }
                _ => (w.clone(), mf),
            }
        }
        // `| _, n, _, t => (t, n)`
        _ => (t.clone(), n),
    };
    m.leave();
    Ok(out)
}

/// `Ctx.wnf` (bendtt.lean:957-958):
/// `(Term.wnf ck c.isEmpty FUEL (Ctx.zeta c t) []).1`, a fresh [`FUEL`].
pub fn ctx_wnf(m: &mut Meter, ck: &Book, c: &Ctx, t: &Tm) -> Lim<Tm> {
    let z = ctx_zeta(m, c, t)?;
    let (w, _) = term_wnf(m, ck, c.is_empty(), FUEL, &z, &List::nil())?;
    Ok(w)
}
