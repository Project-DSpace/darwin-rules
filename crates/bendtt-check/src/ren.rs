//! Ren and Term (bendtt.lean:205-301).

use crate::list::List;
use crate::meter::{Lim, Meter};
use crate::types::{Arg, Ren, Term, Tm};

/// Applies a renaming: the Lean function value `r i`. Not a Lean
/// definition: Lean calls the function, the port names the four
/// renamings the kernel builds (see [`Ren`]).
pub fn ren_apply(m: &mut Meter, r: &Ren<'_>, i: u64) -> Lim<u64> {
    match r {
        Ren::Succ => Ok(i + 1),
        Ren::Add(d) => Ok(i + d),
        Ren::Pick(v) => Ok(ren_pick(*v, i)),
        Ren::Up(r) => ren_up(m, r, i),
    }
}

/// `Ren.up` (bendtt.lean:208-210).
pub fn ren_up(m: &mut Meter, r: &Ren<'_>, i: u64) -> Lim<u64> {
    m.enter()?;
    let out = match i {
        0 => 0,
        i => ren_apply(m, r, i - 1)? + 1,
    };
    m.leave();
    Ok(out)
}

/// `Ren.pick` (bendtt.lean:213-214): moves variable v to index 0, under a
/// new binder.
pub fn ren_pick(v: u64, i: u64) -> u64 {
    if i == v { 0 } else { i + 1 }
}

/// `Term.ren` (bendtt.lean:219-271).
#[allow(non_snake_case)]
pub fn term_ren(m: &mut Meter, r: &Ren<'_>, t: &Tm) -> Lim<Tm> {
    use Term::*;
    m.enter()?;
    let out = match &**t {
        Var(i) => {
            let i = ren_apply(m, r, *i)?;
            m.mk(Var(i))?
        }
        Ref(k) => m.mk(Ref(k.clone()))?,
        Ann(x, T) => {
            let x = term_ren(m, r, x)?;
            let T = term_ren(m, r, T)?;
            m.mk(Ann(x, T))?
        }
        Let(q, v, f) => {
            let v = term_ren(m, r, v)?;
            let f = term_ren(m, &Ren::Up(r), f)?;
            m.mk(Let(*q, v, f))?
        }
        Typ(q) => {
            let q = term_ren(m, r, q)?;
            m.mk(Typ(q))?
        }
        Min(a, b) => {
            let a = term_ren(m, r, a)?;
            let b = term_ren(m, r, b)?;
            m.mk(Min(a, b))?
        }
        All(q, A, B) => {
            let A = term_ren(m, r, A)?;
            let B = term_ren(m, &Ren::Up(r), B)?;
            m.mk(All(*q, A, B))?
        }
        Lam(q, f) => {
            let f = term_ren(m, &Ren::Up(r), f)?;
            m.mk(Lam(*q, f))?
        }
        App(q, f, x) => {
            let f = term_ren(m, r, f)?;
            let x = term_ren(m, r, x)?;
            m.mk(App(*q, f, x))?
        }
        Sig(q, A, B) => {
            let A = term_ren(m, r, A)?;
            let B = term_ren(m, &Ren::Up(r), B)?;
            m.mk(Sig(*q, A, B))?
        }
        Tup(q, a, b) => {
            let a = term_ren(m, r, a)?;
            let b = term_ren(m, r, b)?;
            m.mk(Tup(*q, a, b))?
        }
        Prj(h) => {
            let h = term_ren(m, r, h)?;
            m.mk(Prj(h))?
        }
        Enu(ks) => m.mk(Enu(ks.clone()))?,
        Lab(k) => m.mk(Lab(k.clone()))?,
        Mat(k, h, mm) => {
            let h = term_ren(m, r, h)?;
            let mm = term_ren(m, r, mm)?;
            m.mk(Mat(k.clone(), h, mm))?
        }
        Efq => m.mk(Efq)?,
        Eql(a, b, T) => {
            let a = term_ren(m, r, a)?;
            let b = term_ren(m, r, b)?;
            let T = term_ren(m, r, T)?;
            m.mk(Eql(a, b, T))?
        }
        Rfl => m.mk(Rfl)?,
        Rwt(e, P, f) => {
            let e = term_ren(m, r, e)?;
            let up = Ren::Up(r);
            let P = term_ren(m, &Ren::Up(&up), P)?;
            let f = term_ren(m, r, f)?;
            m.mk(Rwt(e, P, f))?
        }
    };
    m.leave();
    Ok(out)
}

/// `Term.spine` (bendtt.lean:273-275): `t` applied to the arguments `xs`,
/// first argument innermost. Lean's recursion walks the list (a tail
/// call); the port's loop takes the same steps.
pub fn term_spine(m: &mut Meter, t: &Tm, xs: &List<Arg>) -> Lim<Tm> {
    let mut t = t.clone();
    for (q, x) in xs.iter() {
        t = m.mk(Term::App(*q, t, x.clone()))?;
    }
    Ok(t)
}

/// `Term.unspine` (bendtt.lean:277-279): the head of an application and
/// its arguments, pushed onto `xs`. Lean's recursion walks the spine (a
/// tail call); the port's loop takes the same steps.
pub fn term_unspine(m: &mut Meter, t: &Tm, xs: &List<Arg>) -> Lim<(Tm, List<Arg>)> {
    let mut t = t.clone();
    let mut xs = xs.clone();
    loop {
        let next = match &*t {
            Term::App(q, f, x) => {
                xs = List::cons(m, (*q, x.clone()), &xs)?;
                f.clone()
            }
            _ => return Ok((t, xs)),
        };
        t = next;
    }
}

/// `Term.takes` (bendtt.lean:282-287): a λ or a λ-match, a node of a case
/// tree, which takes an argument.
pub fn term_takes(t: &Term) -> bool {
    matches!(t, Term::Lam(..) | Term::Prj(..) | Term::Mat(..) | Term::Efq)
}

/// `Term.arg` (bendtt.lean:290-291): an argument as it enters a type; a λ
/// goes annotated, so its calls infer.
#[allow(non_snake_case)]
pub fn term_arg(m: &mut Meter, x: &Tm, A: &Tm) -> Lim<Tm> {
    if term_takes(x) { m.mk(Term::Ann(x.clone(), A.clone())) } else { Ok(x.clone()) }
}

/// `Term.binds` (bendtt.lean:294-296): a former whose parts may bind a
/// variable.
pub fn term_binds(t: &Term) -> bool {
    matches!(t, Term::All(..) | Term::Lam(..) | Term::Sig(..) | Term::Rwt(..))
}

// `Term.node` (bendtt.lean:299-301) is not ported: no running code calls
// it (only the proofs in the file's later sections use it).
