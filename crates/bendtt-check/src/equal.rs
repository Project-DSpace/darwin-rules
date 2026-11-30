//! Equality (bendtt.lean:960-1029): `Term.parts`, `Term.conv`, `Term.qge`
//! and `Term.fits`.
//!
//! Fuel and depth as in the `eval` module: each function takes the threaded
//! budget and returns what is left (a Lean fuel result `m` is `mf` here);
//! each enters the depth count once per call. The self tail calls of
//! `Term.qge` and `Term.fits` are loops, because they are jumps in the
//! Lean binary (FACTS.md, fact 6: `goto _start` in `l_Term_qge` and
//! `l_Term_fits`). `Term.conv` has no self tail call; its `List.foldl` is a
//! loop in Lean (a jump in `l_List_foldl___at___00Term_conv_spec__0`) and
//! a `for` loop here, and each `Term.conv` it calls is counted.

use alloc::vec::Vec;
use core::cmp::min;

use crate::eval::term_wnf;
use crate::list::List;
use crate::meter::{Lim, Meter};
use crate::quan::quan_lin;
use crate::ren::term_binds;
use crate::types::{Book, Term, Tm, term_eq};

/// Lean's `t == Lab k` on a term (by the derived `DecidableEq`): true
/// exactly when `t` is the label `k`. The same answer as
/// `term_eq(t, Lab k)`, which compares the constructor and then the name.
fn is_lab(t: &Term, k: &str) -> bool {
    matches!(t, Term::Lab(l) if &**l == k)
}

/// `Term.parts` (bendtt.lean:965-977): the parts two weak heads must match
/// on: the children of one former, as pairs, in order; `None` when the
/// heads differ. A λ+ matches a λ. Lean's list is a `Vec` here (it is
/// only folded over, from the first pair).
#[allow(non_snake_case)]
pub fn term_parts(m: &mut Meter, a: &Tm, b: &Tm) -> Lim<Option<Vec<(Tm, Tm)>>> {
    use Term::*;
    let ps: Option<Vec<(Tm, Tm)>> = match (&**a, &**b) {
        // `| All q A B, All p C D => if q = p then some [(A, C), (B, D)] else none`
        (All(q, A, B), All(p, C, D)) => {
            if q == p {
                Some(vec_of(m, &[(A, C), (B, D)])?)
            } else {
                None
            }
        }
        // `| Lam q f, Lam p g => if q.lin = p.lin then some [(f, g)] else none`
        (Lam(q, f), Lam(p, g)) => {
            if quan_lin(*q) == quan_lin(*p) {
                Some(vec_of(m, &[(f, g)])?)
            } else {
                None
            }
        }
        // `| App q f x, App p g y => if q = p then some [(f, g), (x, y)] else none`
        (App(q, f, x), App(p, g, y)) => {
            if q == p {
                Some(vec_of(m, &[(f, g), (x, y)])?)
            } else {
                None
            }
        }
        // `| Sig q A B, Sig p C D => if q = p then some [(A, C), (B, D)] else none`
        (Sig(q, A, B), Sig(p, C, D)) => {
            if q == p {
                Some(vec_of(m, &[(A, C), (B, D)])?)
            } else {
                None
            }
        }
        // `| Tup q a b, Tup p c d => if q = p then some [(a, c), (b, d)] else none`
        (Tup(q, a1, b1), Tup(p, c, d)) => {
            if q == p {
                Some(vec_of(m, &[(a1, c), (b1, d)])?)
            } else {
                None
            }
        }
        // `| Prj h, Prj g => some [(h, g)]`
        (Prj(h), Prj(g)) => Some(vec_of(m, &[(h, g)])?),
        // `| Typ q, Typ p => some [(q, p)]`
        (Typ(q), Typ(p)) => Some(vec_of(m, &[(q, p)])?),
        // `| Min a b, Min c d => some [(a, c), (b, d)]`
        (Min(a1, b1), Min(c, d)) => Some(vec_of(m, &[(a1, c), (b1, d)])?),
        // `| Mat k h m, Mat j g n => if k = j then some [(h, g), (m, n)] else none`
        (Mat(k, h, mm), Mat(j, g, nn)) => {
            if k == j {
                Some(vec_of(m, &[(h, g), (mm, nn)])?)
            } else {
                None
            }
        }
        // `| Eql a b T, Eql c d U => some [(a, c), (b, d), (T, U)]`
        (Eql(a1, b1, T), Eql(c, d, U)) => Some(vec_of(m, &[(a1, c), (b1, d), (T, U)])?),
        // `| Rwt e P f, Rwt d Q g => some [(e, d), (P, Q), (f, g)]`
        (Rwt(e, P, f), Rwt(d, Q, g)) => Some(vec_of(m, &[(e, d), (P, Q), (f, g)])?),
        // `| a, b => if a = b then some [] else none`
        _ => {
            if term_eq(m, a, b)? {
                Some(Vec::new())
            } else {
                None
            }
        }
    };
    Ok(ps)
}

/// Lean's list of pairs: one allocation unit a pair, counted first.
fn vec_of(m: &mut Meter, ps: &[(&Tm, &Tm)]) -> Lim<Vec<(Tm, Tm)>> {
    m.alloc(ps.len() as u64)?;
    Ok(ps.iter().map(|(x, y)| ((*x).clone(), (*y).clone())).collect())
}

/// `Term.conv` (bendtt.lean:982-995): `a` and `b` convert, lazily: they are
/// equal, or their weak heads match and each pair of parts converts, in
/// turn. Returns the fuel left: 0 when it ran out. The arms, in order:
/// `0, _, _ => (false, 0)`; `n + 1, a, b => ...`.
pub fn term_conv(m: &mut Meter, ck: &Book, cl: bool, n: u64, a: &Tm, b: &Tm) -> Lim<(bool, u64)> {
    m.enter()?;
    let out = if n == 0 {
        // `| 0, _, _ => (false, 0)`
        (false, 0)
    } else {
        // `| n + 1, a, b =>
        //    if a = b then
        //      (true, n)
        //    else
        //      let (a, m) := Term.wnf ck cl n a []
        //      let (b, m) := Term.wnf ck cl (min m n) b []
        //      match Term.parts a b with
        //      | some ps =>
        //        let go := fun (r : Bool × Nat) (p : Term × Term) =>
        //          if r.1 then Term.conv ck (cl && !Term.binds a) (min r.2 n) p.1 p.2 else r
        //        ps.foldl go (true, min m n)
        //      | none => (false, m)`
        let n1 = n - 1;
        if term_eq(m, a, b)? {
            (true, n1)
        } else {
            let (a, mf) = term_wnf(m, ck, cl, n1, a, &List::nil())?;
            let (b, mf) = term_wnf(m, ck, cl, min(mf, n1), b, &List::nil())?;
            match term_parts(m, &a, &b)? {
                Some(ps) => {
                    let cl2 = cl && !term_binds(&a);
                    let mut r: (bool, u64) = (true, min(mf, n1));
                    for (x, y) in ps.iter() {
                        if r.0 {
                            r = term_conv(m, ck, cl2, min(r.1, n1), x, y)?;
                        }
                    }
                    r
                }
                None => (false, mf),
            }
        }
    };
    m.leave();
    Ok(out)
}

/// `Term.qge` (bendtt.lean:1000-1013): `g` is at least `h`, in the
/// quantity order, and the fuel left. The arms, in order:
/// `0, _, _ => (false, 0)`; `n + 1, g, h => ...`, whose inner match has
/// `Min a b, h`; `g, Min a b`; `g, h`.
///
/// The two self tail calls (the second side of a meet) are the loop's
/// next round.
pub fn term_qge(m: &mut Meter, ck: &Book, cl: bool, n: u64, g: &Tm, h: &Tm) -> Lim<(bool, u64)> {
    use Term::*;
    m.enter()?;
    let mut n = n;
    let mut g = g.clone();
    let mut h = h.clone();
    let out = loop {
        // `| 0, _, _ => (false, 0)`
        if n == 0 {
            break (false, 0);
        }
        // `| n + 1, g, h =>
        //    let (g, m) := Term.wnf ck cl n g []
        //    let (h, m) := Term.wnf ck cl (min m n) h []`
        let n1 = n - 1;
        let (g2, mf) = term_wnf(m, ck, cl, n1, &g, &List::nil())?;
        let (h2, mf) = term_wnf(m, ck, cl, min(mf, n1), &h, &List::nil())?;
        match (&*g2, &*h2) {
            // `| Min a b, h =>
            //    let r := Term.qge ck cl (min m n) a h
            //    if r.1 then Term.qge ck cl (min r.2 n) b h else r`
            (Min(a, b), _) => {
                let r = term_qge(m, ck, cl, min(mf, n1), a, &h2)?;
                if r.0 {
                    n = min(r.1, n1);
                    g = b.clone();
                    h = h2.clone();
                } else {
                    break r;
                }
            }
            // `| g, Min a b =>
            //    let r := Term.qge ck cl (min m n) g a
            //    if r.1 then r else Term.qge ck cl (min r.2 n) g b`
            (_, Min(a, b)) => {
                let r = term_qge(m, ck, cl, min(mf, n1), &g2, a)?;
                if r.0 {
                    break r;
                } else {
                    n = min(r.1, n1);
                    g = g2.clone();
                    h = b.clone();
                }
            }
            // `| g, h =>
            //    if g == Lab "Q2" || h == Lab "Q0" || h == Lab "Q1" then (true, m)
            //    else Term.conv ck cl (min m n) g h`
            _ => {
                if is_lab(&g2, "Q2") || is_lab(&h2, "Q0") || is_lab(&h2, "Q1") {
                    break (true, mf);
                } else {
                    break term_conv(m, ck, cl, min(mf, n1), &g2, &h2)?;
                }
            }
        }
    };
    m.leave();
    Ok(out)
}

/// `Term.fits` (bendtt.lean:1018-1029): `U` fits `T`, and the fuel left.
/// The arms, in order: `0, _, _ => (false, 0)`; `n + 1, U, T => ...`,
/// whose inner match has `Typ g, Typ h`; `Enu ks, Enu js`;
/// `All q A B, All p C D`; `U, T`.
///
/// The self tail call (the codomains of two ∀s, with `cl` false) is the
/// loop's next round.
#[allow(non_snake_case)]
pub fn term_fits(m: &mut Meter, ck: &Book, cl: bool, n: u64, U: &Tm, T: &Tm) -> Lim<(bool, u64)> {
    use Term::*;
    m.enter()?;
    let mut cl = cl;
    let mut n = n;
    let mut U = U.clone();
    let mut T = T.clone();
    let out = loop {
        // `| 0, _, _ => (false, 0)`
        if n == 0 {
            break (false, 0);
        }
        // `| n + 1, U, T =>
        //    let (U, m) := Term.wnf ck cl n U []
        //    let (T, m) := Term.wnf ck cl (min m n) T []`
        let n1 = n - 1;
        let (U2, mf) = term_wnf(m, ck, cl, n1, &U, &List::nil())?;
        let (T2, mf) = term_wnf(m, ck, cl, min(mf, n1), &T, &List::nil())?;
        match (&*U2, &*T2) {
            // `| Typ g, Typ h => Term.qge ck cl (min m n) g h`
            (Typ(g), Typ(h)) => break term_qge(m, ck, cl, min(mf, n1), g, h)?,
            // `| Enu ks, Enu js => (ks.all js.contains, m)`
            (Enu(ks), Enu(js)) => break (ks.iter().all(|k| js.contains(k)), mf),
            // `| All q A B, All p C D =>
            //    let r := if q == p then Term.fits ck cl (min m n) C A else (false, m)
            //    if r.1 then Term.fits ck false (min r.2 n) B D else r`
            (All(q, A, B), All(p, C, D)) => {
                let r = if q == p { term_fits(m, ck, cl, min(mf, n1), C, A)? } else { (false, mf) };
                if r.0 {
                    cl = false;
                    n = min(r.1, n1);
                    U = B.clone();
                    T = D.clone();
                } else {
                    break r;
                }
            }
            // `| U, T => Term.conv ck cl (min m n) U T`
            _ => break term_conv(m, ck, cl, min(mf, n1), &U2, &T2)?,
        }
    };
    m.leave();
    Ok(out)
}
