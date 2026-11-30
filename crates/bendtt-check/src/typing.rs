//! Checker (bendtt.lean:1031-1239): `Res.need`, `Ctx.fail`, `Ctx.need`,
//! `Ctx.fit`, and the mutual block of `Term.infer` and `Term.check`.
//!
//! # Fuel
//!
//! `Term.infer` and `Term.check` take a depth budget `n`, pass `n - 1` to
//! every call they make to each other, and get nothing back; at zero they
//! throw `out of fuel` (1071, 1154). `Ctx.fit` (1051) and the `Rfl` rule's
//! `conv` (1216) start a fresh [`FUEL`] for equality, as `Ctx.wnf` does for
//! the evaluator.
//!
//! # Depth, and the tail calls that are loops
//!
//! Each function enters the depth count once when it is called and leaves
//! it when it returns, as in the other modules. `Term.check` calls itself
//! in tail position in eight arms (the last call of the Let, λ, Σ, pair,
//! pair-match, label-match, rewrite and elimination rules), and the Lean
//! binary's generated C has exactly eight `goto _start` jumps in
//! `l_Term_check` (FACTS.md, fact 7). The port writes each of them as the
//! next round of a loop, which does not count as depth. `Term.infer` has no
//! self tail call: each of its calls of `Term.check` is a call to another
//! function, counted.
//!
//! # Evaluation order
//!
//! The order of the Lean text is kept, including the work Lean does
//! eagerly: the printed expectation of `Ctx.fit` and of the `Rfl` rule
//! (an argument of `Ctx.need`) and the message of `Res.need` are made
//! before the test, whether or not it fails, as the generated C does
//! (`l_Term_show` is called before `l_Ctx_need` and `l_Res_need`).

use alloc::rc::Rc;
use alloc::string::String;

use crate::env::{book_get, ctx_zeta};
use crate::equal::{term_conv, term_fits};
use crate::eval::ctx_wnf;
use crate::fuel::FUEL;
use crate::list::List;
use crate::meter::{Meter, units_for_bytes};
use crate::quan::{qs, quan_fld, quan_live, t1, t2, term_kindof};
use crate::ren::{term_arg, term_ren, term_takes, term_unspine};
use crate::show::term_show;
use crate::subst::{term_inst, term_sub};
use crate::types::{Book, Ctx, Fail, Name, Quan, Ren, Res, Subst, Term, Tm};

/// A message the kernel throws, made from parts: Lean's `++`. The string
/// is counted as an allocation.
fn concat(m: &mut Meter, parts: &[&str]) -> Res<String> {
    let mut s = String::new();
    for p in parts {
        s.push_str(p);
    }
    m.alloc(units_for_bytes(s.len()))?;
    Ok(s)
}

/// A literal message: `throw "<text>"`.
fn fail<T>(e: &str) -> Res<T> {
    Err(Fail::Msg(String::from(e)))
}

/// `Res.need` (bendtt.lean:1034-1035):
/// `if ok then pure () else throw e`.
pub fn res_need(ok: bool, e: &str) -> Res<()> {
    if ok { Ok(()) } else { fail(e) }
}

/// `Ctx.fail` (bendtt.lean:1037-1039):
/// `let o := Term.show (Ctx.zeta c o) c.length;
/// throw ("expected: " ++ x ++ "\nobserved: " ++ o)`.
pub fn ctx_fail<T>(m: &mut Meter, c: &Ctx, x: &str, o: &Tm) -> Res<T> {
    let z = ctx_zeta(m, c, o)?;
    let o = term_show(m, &z, c.len())?;
    let e = concat(m, &["expected: ", x, "\nobserved: ", &o])?;
    Err(Fail::Msg(e))
}

/// `Ctx.need` (bendtt.lean:1042-1046): passes when r holds; else fails as
/// out of fuel, or on the mismatch. The arms, in order:
/// `(true, _) => pure ()`; `(_, 0) => throw "out of fuel"`;
/// `_ => Ctx.fail c x o`.
pub fn ctx_need(m: &mut Meter, c: &Ctx, r: (bool, u64), x: &str, o: &Tm) -> Res<()> {
    match r {
        (true, _) => Ok(()),
        (_, 0) => fail("out of fuel"),
        _ => ctx_fail(m, c, x, o),
    }
}

/// `Ctx.fit` (bendtt.lean:1048-1051):
/// `let U := Ctx.zeta c U; let T := Ctx.zeta c T;
/// Ctx.need c (Term.fits ck c.isEmpty FUEL U T) (Term.show T c.length) U`.
/// A fresh [`FUEL`].
#[allow(non_snake_case)]
pub fn ctx_fit(m: &mut Meter, ck: &Book, c: &Ctx, U: &Tm, T: &Tm) -> Res<()> {
    let U = ctx_zeta(m, c, U)?;
    let T = ctx_zeta(m, c, T)?;
    let r = term_fits(m, ck, c.is_empty(), FUEL, &U, &T)?;
    let x = term_show(m, &T, c.len())?;
    ctx_need(m, c, r, &x, &U)
}

/// `Enu QS`: the type of quantities.
fn enu_qs(m: &mut Meter) -> Res<Tm> {
    let ks = qs(m)?;
    Ok(m.mk(Term::Enu(ks))?)
}

/// `"a label of " ++ Term.show (Enu ks) 0`, where `e` is the term `Enu ks`.
fn label_of(m: &mut Meter, e: &Tm) -> Res<String> {
    let s = term_show(m, e, 0)?;
    concat(m, &["a label of ", &s])
}

/// Lean's `ks.contains k` on a list of strings.
fn contains(ks: &[Name], k: &Name) -> bool {
    ks.iter().any(|l| **l == **k)
}

/// Lean's `ks.erase k`: the list without the first copy of k. One unit for
/// the list and one for each label.
fn erase(m: &mut Meter, ks: &[Name], k: &Name) -> Res<Rc<[Name]>> {
    m.alloc(1 + ks.len() as u64)?;
    let mut out: alloc::vec::Vec<Name> = alloc::vec::Vec::with_capacity(ks.len());
    let mut gone = false;
    for l in ks {
        if !gone && **l == **k {
            gone = true;
        } else {
            out.push(l.clone());
        }
    }
    Ok(Rc::from(out))
}

/// `Term.infer` (bendtt.lean:1070-1109): the type of a term that carries
/// its own. The arms, in order: `0, _, _ => throw "out of fuel"`; `Var i`;
/// `Ref k`; `Ann x T`; `Typ q`; `Min a b`; `All q A B`; `App q f x`;
/// `Enu _`; `Eql a b T`; `t => Ctx.fail c "an annotated term" t`.
#[allow(non_snake_case)]
pub fn term_infer(m: &mut Meter, ck: &Book, n: u64, c: &Ctx, t: &Tm) -> Res<Tm> {
    use Term::*;
    m.enter()?;
    // `| 0, _, _ => throw "out of fuel"`
    if n == 0 {
        return fail("out of fuel");
    }
    let n = n - 1;
    let out: Tm = match &**t {
        // `| _ + 1, c, Var i =>
        //    match c[i]? with
        //    | some (A, _) => pure (Term.ren (· + (i + 1)) A)
        //    | none        => throw "unbound variable"`
        Var(i) => match c.get(*i) {
            Some((A, _)) => term_ren(m, &Ren::Add(*i + 1), A)?,
            None => return fail("unbound variable"),
        },
        // `| _ + 1, _, Ref k =>
        //    match ck.get k with
        //    | some d => pure d.T
        //    | none   => throw ("unknown def: " ++ k)`
        Ref(k) => match book_get(ck, k) {
            Some(d) => d.ty,
            None => return Err(Fail::Msg(concat(m, &["unknown def: ", &**k])?)),
        },
        // `| n + 1, c, Ann x T => do
        //    Term.check ck n c T T1
        //    Term.check ck n c x T
        //    pure T`
        Ann(x, T) => {
            let k = t1(m)?;
            term_check(m, ck, n, c, T, &k)?;
            term_check(m, ck, n, c, x, T)?;
            T.clone()
        }
        // `| n + 1, c, Typ q => do
        //    Term.check ck n c q (Enu QS)
        //    pure T1`
        Typ(q) => {
            let e = enu_qs(m)?;
            term_check(m, ck, n, c, q, &e)?;
            t1(m)?
        }
        // `| n + 1, c, Min a b => do
        //    Term.check ck n c a (Enu QS)
        //    Term.check ck n c b (Enu QS)
        //    pure (Enu QS)`
        Min(a, b) => {
            let e = enu_qs(m)?;
            term_check(m, ck, n, c, a, &e)?;
            let e = enu_qs(m)?;
            term_check(m, ck, n, c, b, &e)?;
            enu_qs(m)?
        }
        // `| n + 1, c, All q A B => do
        //    Term.check ck n c A (Term.kindof q T1)
        //    Term.check ck n ((A, none) :: c) B T1
        //    pure T1`
        All(q, A, B) => {
            let k = t1(m)?;
            let k = term_kindof(m, *q, &k)?;
            term_check(m, ck, n, c, A, &k)?;
            let c2 = List::cons(m, (A.clone(), None), c)?;
            let k = t1(m)?;
            term_check(m, ck, n, &c2, B, &k)?;
            t1(m)?
        }
        // `| n + 1, c, App q f x => do
        //    let F ← Term.infer ck n c f
        //    match Ctx.wnf ck c F with
        //    | All p A B => do
        //      Res.need (p == q) "an argument of its binder's quantity"
        //      Term.check ck n c x A
        //      pure (Term.inst B (Term.arg x A))
        //    | F => Ctx.fail c "a function" F`
        App(q, f, x) => {
            let F = term_infer(m, ck, n, c, f)?;
            let W = ctx_wnf(m, ck, c, &F)?;
            match &*W {
                All(p, A, B) => {
                    res_need(p == q, "an argument of its binder's quantity")?;
                    term_check(m, ck, n, c, x, A)?;
                    let a = term_arg(m, x, A)?;
                    term_inst(m, B, &a)?
                }
                _ => return ctx_fail(m, c, "a function", &W),
            }
        }
        // `| _ + 1, _, Enu _ => pure T2`
        Enu(_) => t2(m)?,
        // `| n + 1, c, Eql a b T => do
        //    Term.check ck n c T T1
        //    Term.check ck n c a T
        //    Term.check ck n c b T
        //    pure T2`
        Eql(a, b, T) => {
            let k = t1(m)?;
            term_check(m, ck, n, c, T, &k)?;
            term_check(m, ck, n, c, a, T)?;
            term_check(m, ck, n, c, b, T)?;
            t2(m)?
        }
        // `| _ + 1, c, t => Ctx.fail c "an annotated term" t`
        _ => return ctx_fail(m, c, "an annotated term", t),
    };
    m.leave();
    Ok(out)
}

/// `Term.check` (bendtt.lean:1153-1237): `t` has type `T`. The arms, in
/// order: `0, _, _, _ => throw "out of fuel"`; `Let q v f, T`;
/// `Lam q f, T`; `Sig q A B, T`; `Tup q a b, T`; `Lab k, T`; `Prj h, T`;
/// `Mat k h m, T`; `Efq, T`; `Rfl, T`; `Rwt e P f, T`;
/// `App q f (Var i), T`; `t, T`.
///
/// The eight self tail calls are the loop's next round: the loop takes the
/// new context, term and type, and `n` for `n + 1`.
#[allow(non_snake_case)]
pub fn term_check(m: &mut Meter, ck: &Book, n: u64, c: &Ctx, t: &Tm, T: &Tm) -> Res<()> {
    use Term::*;
    m.enter()?;
    let mut n = n;
    let mut c = c.clone();
    let mut t = t.clone();
    let mut T = T.clone();
    loop {
        // `| 0, _, _, _ => throw "out of fuel"`
        if n == 0 {
            return fail("out of fuel");
        }
        let n1 = n - 1;
        // The arguments of the self tail call, for the arms that end in one;
        // the others leave the loop.
        let next: (Ctx, Tm, Tm) = match &*t {
            // `| n + 1, c, Let q v f, T => do
            //    let V := Ctx.wnf ck c (← Term.infer ck n c v)
            //    if q == Q2 then
            //      Term.check ck n c V T2
            //    Term.check ck n ((V, some v) :: c) f (Term.ren Nat.succ T)`
            Let(q, v, f) => {
                let I = term_infer(m, ck, n1, &c, v)?;
                let V = ctx_wnf(m, ck, &c, &I)?;
                if *q == Quan::Q2 {
                    let k = t2(m)?;
                    term_check(m, ck, n1, &c, &V, &k)?;
                }
                let c2 = List::cons(m, (V, Some(v.clone())), &c)?;
                let T2 = term_ren(m, &Ren::Succ, &T)?;
                (c2, f.clone(), T2)
            }
            // `| n + 1, c, Lam q f, T =>
            //    match Ctx.wnf ck c T with
            //    | All p A B => do
            //      let A := Ctx.wnf ck c A
            //      Res.need (Quan.live p == Quan.live q) "a λ of its binder's liveness"
            //      if q == Q2 then
            //        Term.check ck n c A T2
            //      Term.check ck n ((A, none) :: c) f B
            //    | T => Ctx.fail c "a function type" T`
            Lam(q, f) => {
                let W = ctx_wnf(m, ck, &c, &T)?;
                match &*W {
                    All(p, A, B) => {
                        let A = ctx_wnf(m, ck, &c, A)?;
                        res_need(quan_live(*p) == quan_live(*q), "a λ of its binder's liveness")?;
                        if *q == Quan::Q2 {
                            let k = t2(m)?;
                            term_check(m, ck, n1, &c, &A, &k)?;
                        }
                        let c2 = List::cons(m, (A, None), &c)?;
                        (c2, f.clone(), B.clone())
                    }
                    _ => return ctx_fail(m, &c, "a function type", &W),
                }
            }
            // `| n + 1, c, Sig q A B, T =>
            //    match Ctx.wnf ck c T with
            //    | Typ g => do
            //      Term.check ck n c A (Term.kindof q (Typ g))
            //      Term.check ck n ((A, none) :: c) B (Typ (Term.ren Nat.succ g))
            //    | T => Ctx.fail c "a kind" T`
            Sig(q, A, B) => {
                let W = ctx_wnf(m, ck, &c, &T)?;
                match &*W {
                    Typ(g) => {
                        // `Typ g` is the weak head itself.
                        let k = term_kindof(m, *q, &W)?;
                        term_check(m, ck, n1, &c, A, &k)?;
                        let c2 = List::cons(m, (A.clone(), None), &c)?;
                        let g2 = term_ren(m, &Ren::Succ, g)?;
                        let k2 = m.mk(Typ(g2))?;
                        (c2, B.clone(), k2)
                    }
                    _ => return ctx_fail(m, &c, "a kind", &W),
                }
            }
            // `| n + 1, c, Tup q a b, T =>
            //    match Ctx.wnf ck c T with
            //    | Sig p A B => do
            //      Res.need (p == q) "a field of its Σ's quantity"
            //      Term.check ck n c a A
            //      Term.check ck n c b (Term.inst B a)
            //    | T => Ctx.fail c "a Σ type" T`
            Tup(q, a, b) => {
                let W = ctx_wnf(m, ck, &c, &T)?;
                match &*W {
                    Sig(p, A, B) => {
                        res_need(p == q, "a field of its Σ's quantity")?;
                        term_check(m, ck, n1, &c, a, A)?;
                        let Bi = term_inst(m, B, a)?;
                        (c.clone(), b.clone(), Bi)
                    }
                    _ => return ctx_fail(m, &c, "a Σ type", &W),
                }
            }
            // `| _ + 1, c, Lab k, T =>
            //    match Ctx.wnf ck c T with
            //    | Enu ks => Res.need (ks.contains k) ("a label of " ++ Term.show (Enu ks) 0)
            //    | T      => Ctx.fail c "an enum" T`
            Lab(k) => {
                let W = ctx_wnf(m, ck, &c, &T)?;
                match &*W {
                    Enu(ks) => {
                        let e = label_of(m, &W)?;
                        res_need(contains(ks, k), &e)?;
                        break;
                    }
                    _ => return ctx_fail(m, &c, "an enum", &W),
                }
            }
            // `| n + 1, c, Prj h, T =>
            //    match Ctx.wnf ck c T with
            //    | All q D P =>
            //      match Ctx.wnf ck c D with
            //      | Sig r A B => do
            //        Res.need (Quan.live q) "a live scrutinee"
            //        let P := Term.sub (Subst.tup r) P
            //        Term.check ck n c h (All (Quan.fld r q) A (All q B P))
            //      | D => Ctx.fail c "a Σ type" D
            //    | T => Ctx.fail c "a function type" T`
            Prj(h) => {
                let W = ctx_wnf(m, ck, &c, &T)?;
                match &*W {
                    All(q, D, P) => {
                        let Dw = ctx_wnf(m, ck, &c, D)?;
                        match &*Dw {
                            Sig(r, A, B) => {
                                res_need(quan_live(*q), "a live scrutinee")?;
                                let P = term_sub(m, &Subst::Tup(*r), P)?;
                                let inner = m.mk(All(*q, B.clone(), P))?;
                                let outer = m.mk(All(quan_fld(*r, *q), A.clone(), inner))?;
                                (c.clone(), h.clone(), outer)
                            }
                            _ => return ctx_fail(m, &c, "a Σ type", &Dw),
                        }
                    }
                    _ => return ctx_fail(m, &c, "a function type", &W),
                }
            }
            // `| n + 1, c, Mat k h m, T =>
            //    match Ctx.wnf ck c T with
            //    | All q D P =>
            //      match Ctx.wnf ck c D with
            //      | Enu ks => do
            //        Res.need (Quan.live q) "a live scrutinee"
            //        Res.need (ks.contains k) ("a label of " ++ Term.show (Enu ks) 0)
            //        Term.check ck n c h (Term.inst P (Lab k))
            //        Term.check ck n c m (All q (Enu (ks.erase k)) P)
            //      | D => Ctx.fail c "an enum" D
            //    | T => Ctx.fail c "a function type" T`
            Mat(k, h, mm) => {
                let W = ctx_wnf(m, ck, &c, &T)?;
                match &*W {
                    All(q, D, P) => {
                        let Dw = ctx_wnf(m, ck, &c, D)?;
                        match &*Dw {
                            Enu(ks) => {
                                res_need(quan_live(*q), "a live scrutinee")?;
                                let e = label_of(m, &Dw)?;
                                res_need(contains(ks, k), &e)?;
                                let lab = m.mk(Lab(k.clone()))?;
                                let Ph = term_inst(m, P, &lab)?;
                                term_check(m, ck, n1, &c, h, &Ph)?;
                                let ks2 = erase(m, ks, k)?;
                                let en = m.mk(Enu(ks2))?;
                                let rest = m.mk(All(*q, en, P.clone()))?;
                                (c.clone(), mm.clone(), rest)
                            }
                            _ => return ctx_fail(m, &c, "an enum", &Dw),
                        }
                    }
                    _ => return ctx_fail(m, &c, "a function type", &W),
                }
            }
            // `| _ + 1, c, Efq, T =>
            //    match Ctx.wnf ck c T with
            //    | All q D _ =>
            //      match Ctx.wnf ck c D with
            //      | Enu [] => Res.need (Quan.live q) "a live scrutinee"
            //      | D      => Ctx.fail c "an empty enum" D
            //    | T => Ctx.fail c "a function type" T`
            Efq => {
                let W = ctx_wnf(m, ck, &c, &T)?;
                match &*W {
                    All(q, D, _) => {
                        let Dw = ctx_wnf(m, ck, &c, D)?;
                        match &*Dw {
                            Enu(ks) if ks.is_empty() => {
                                res_need(quan_live(*q), "a live scrutinee")?;
                                break;
                            }
                            _ => return ctx_fail(m, &c, "an empty enum", &Dw),
                        }
                    }
                    _ => return ctx_fail(m, &c, "a function type", &W),
                }
            }
            // `| _ + 1, c, Rfl, T =>
            //    match Ctx.wnf ck c T with
            //    | Eql a b _ => Ctx.need c (Term.conv ck c.isEmpty FUEL a b) (Term.show a c.length) b
            //    | T => Ctx.fail c "an equation" T`
            Rfl => {
                let W = ctx_wnf(m, ck, &c, &T)?;
                match &*W {
                    Eql(a, b, _) => {
                        let r = term_conv(m, ck, c.is_empty(), FUEL, a, b)?;
                        let x = term_show(m, a, c.len())?;
                        ctx_need(m, &c, r, &x, b)?;
                        break;
                    }
                    _ => return ctx_fail(m, &c, "an equation", &W),
                }
            }
            // `| n + 1, c, Rwt e P f, T => do
            //    let E ← Term.infer ck n c e
            //    match Ctx.wnf ck c E with
            //    | Eql a b A => do
            //      let E := Eql (Term.ren Nat.succ a) (Var 0) (Term.ren Nat.succ A)
            //      Term.check ck n ((E, none) :: (A, none) :: c) P T1
            //      Ctx.fit ck c (Term.inst (Term.inst P (Term.ren Nat.succ e)) b) T
            //      Term.check ck n c f (Term.inst (Term.inst P Rfl) a)
            //    | E => Ctx.fail c "an equation" E`
            Rwt(e, P, f) => {
                let E = term_infer(m, ck, n1, &c, e)?;
                let W = ctx_wnf(m, ck, &c, &E)?;
                match &*W {
                    Eql(a, b, A) => {
                        let ra = term_ren(m, &Ren::Succ, a)?;
                        let v0 = m.mk(Var(0))?;
                        let rA = term_ren(m, &Ren::Succ, A)?;
                        let E = m.mk(Eql(ra, v0, rA))?;
                        let c1 = List::cons(m, (A.clone(), None), &c)?;
                        let c2 = List::cons(m, (E, None), &c1)?;
                        let k = t1(m)?;
                        term_check(m, ck, n1, &c2, P, &k)?;
                        let re = term_ren(m, &Ren::Succ, e)?;
                        let i1 = term_inst(m, P, &re)?;
                        let i2 = term_inst(m, &i1, b)?;
                        ctx_fit(m, ck, &c, &i2, &T)?;
                        let rfl = m.mk(Rfl)?;
                        let j1 = term_inst(m, P, &rfl)?;
                        let j2 = term_inst(m, &j1, a)?;
                        (c.clone(), f.clone(), j2)
                    }
                    _ => return ctx_fail(m, &c, "an equation", &W),
                }
            }
            // `| n + 1, c, App q f (Var i), T =>
            //    if Term.takes (Term.unspine f []).1 then do
            //      let A ← Term.infer ck n c (Var i)
            //      let P := Term.ren (Ren.pick i) T
            //      Term.check ck n c f (All q A P)
            //    else do
            //      let U ← Term.infer ck n c (App q f (Var i))
            //      Ctx.fit ck c U T`
            // `Var i` and `App q f (Var i)` are the terms at hand.
            App(q, f, x) if matches!(&**x, Var(_)) => {
                let i = match &**x {
                    Var(i) => *i,
                    _ => unreachable!(),
                };
                let (hd, _) = term_unspine(m, f, &List::nil())?;
                if term_takes(&hd) {
                    let A = term_infer(m, ck, n1, &c, x)?;
                    let P = term_ren(m, &Ren::Pick(i), &T)?;
                    let all = m.mk(All(*q, A, P))?;
                    (c.clone(), f.clone(), all)
                } else {
                    let U = term_infer(m, ck, n1, &c, &t)?;
                    ctx_fit(m, ck, &c, &U, &T)?;
                    break;
                }
            }
            // `| n + 1, c, t, T => do
            //    let U ← Term.infer ck n c t
            //    Ctx.fit ck c U T`
            _ => {
                let U = term_infer(m, ck, n1, &c, &t)?;
                ctx_fit(m, ck, &c, &U, &T)?;
                break;
            }
        };
        c = next.0;
        t = next.1;
        T = next.2;
        n = n1;
    }
    m.leave();
    Ok(())
}
