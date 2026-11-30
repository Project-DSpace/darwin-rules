//! Subst (bendtt.lean:303-454).
//!
//! `Subst.up` (306-308) and `Term.sub` (310-362) are not ported. The
//! compiled kernel runs `Term.sub` as `Term.subz` by the `@[csimp]` theorem
//! `sub_subz : @Term.sub = @Term.subz` (bendtt.lean:441-442), and
//! `Term.subz s t = Term.subk s 0 t` (426-427). So [`term_sub`] is
//! `term_subk(s, 0, t)`, which is what the Lean binary executes. The four
//! theorems at 429-442 are proofs and are not ported.

use crate::env::{ctx_sub, env_sub};
use crate::meter::{Lim, Meter};
use crate::ren::term_ren;
use crate::types::{Quan, Ren, Subst, Term, Tm};

/// Applies a substitution: the Lean function value `s i`. Not a Lean
/// definition: Lean calls the function, the port names the four
/// substitutions the kernel builds (see [`Subst`]).
pub fn subst_apply(m: &mut Meter, s: &Subst, i: u64) -> Lim<Tm> {
    match s {
        Subst::One(v) => subst_one(m, v, i),
        Subst::Tup(q) => subst_tup(m, *q, i),
        Subst::Env(e) => env_sub(m, e, i),
        Subst::Ctx(c) => ctx_sub(m, c, i),
    }
}

/// `Subst.lift` (bendtt.lean:369-370): s under d binders.
/// `if i < d then Var i else if d = 0 then s i else Term.ren (· + d) (s (i - d))`
pub fn subst_lift(m: &mut Meter, s: &Subst, d: u64, i: u64) -> Lim<Tm> {
    if i < d {
        m.mk(Term::Var(i))
    } else if d == 0 {
        subst_apply(m, s, i)
    } else {
        let v = subst_apply(m, s, i - d)?;
        term_ren(m, &Ren::Add(d), &v)
    }
}

/// `Term.subk` (bendtt.lean:372-424).
#[allow(non_snake_case)]
pub fn term_subk(m: &mut Meter, s: &Subst, d: u64, t: &Tm) -> Lim<Tm> {
    use Term::*;
    m.enter()?;
    let out = match &**t {
        Var(i) => subst_lift(m, s, d, *i)?,
        Ref(k) => m.mk(Ref(k.clone()))?,
        Ann(x, T) => {
            let x = term_subk(m, s, d, x)?;
            let T = term_subk(m, s, d, T)?;
            m.mk(Ann(x, T))?
        }
        Let(q, v, f) => {
            let v = term_subk(m, s, d, v)?;
            let f = term_subk(m, s, d + 1, f)?;
            m.mk(Let(*q, v, f))?
        }
        Typ(q) => {
            let q = term_subk(m, s, d, q)?;
            m.mk(Typ(q))?
        }
        Min(a, b) => {
            let a = term_subk(m, s, d, a)?;
            let b = term_subk(m, s, d, b)?;
            m.mk(Min(a, b))?
        }
        All(q, A, B) => {
            let A = term_subk(m, s, d, A)?;
            let B = term_subk(m, s, d + 1, B)?;
            m.mk(All(*q, A, B))?
        }
        Lam(q, f) => {
            let f = term_subk(m, s, d + 1, f)?;
            m.mk(Lam(*q, f))?
        }
        App(q, f, x) => {
            let f = term_subk(m, s, d, f)?;
            let x = term_subk(m, s, d, x)?;
            m.mk(App(*q, f, x))?
        }
        Sig(q, A, B) => {
            let A = term_subk(m, s, d, A)?;
            let B = term_subk(m, s, d + 1, B)?;
            m.mk(Sig(*q, A, B))?
        }
        Tup(q, a, b) => {
            let a = term_subk(m, s, d, a)?;
            let b = term_subk(m, s, d, b)?;
            m.mk(Tup(*q, a, b))?
        }
        Prj(h) => {
            let h = term_subk(m, s, d, h)?;
            m.mk(Prj(h))?
        }
        Enu(ks) => m.mk(Enu(ks.clone()))?,
        Lab(k) => m.mk(Lab(k.clone()))?,
        Mat(k, h, mm) => {
            let h = term_subk(m, s, d, h)?;
            let mm = term_subk(m, s, d, mm)?;
            m.mk(Mat(k.clone(), h, mm))?
        }
        Efq => m.mk(Efq)?,
        Eql(a, b, T) => {
            let a = term_subk(m, s, d, a)?;
            let b = term_subk(m, s, d, b)?;
            let T = term_subk(m, s, d, T)?;
            m.mk(Eql(a, b, T))?
        }
        Rfl => m.mk(Rfl)?,
        Rwt(e, P, f) => {
            let e = term_subk(m, s, d, e)?;
            let P = term_subk(m, s, d + 2, P)?;
            let f = term_subk(m, s, d, f)?;
            m.mk(Rwt(e, P, f))?
        }
    };
    m.leave();
    Ok(out)
}

/// `Term.subz` (bendtt.lean:426-427): `Term.subk s 0 t`.
pub fn term_subz(m: &mut Meter, s: &Subst, t: &Tm) -> Lim<Tm> {
    term_subk(m, s, 0, t)
}

/// `Term.sub` as the compiled kernel runs it: `Term.subz`, by the
/// `@[csimp]` theorem `sub_subz` (bendtt.lean:441-442).
pub fn term_sub(m: &mut Meter, s: &Subst, t: &Tm) -> Lim<Tm> {
    term_subz(m, s, t)
}

/// `Subst.one` (bendtt.lean:444-446).
pub fn subst_one(m: &mut Meter, v: &Tm, i: u64) -> Lim<Tm> {
    match i {
        0 => Ok(v.clone()),
        i => m.mk(Term::Var(i - 1)),
    }
}

/// `Subst.tup` (bendtt.lean:449-451): a pair match's motive, at the pair
/// of its two new variables.
pub fn subst_tup(m: &mut Meter, q: Quan, i: u64) -> Lim<Tm> {
    match i {
        0 => {
            let a = m.mk(Term::Var(1))?;
            let b = m.mk(Term::Var(0))?;
            m.mk(Term::Tup(q, a, b))
        }
        i => m.mk(Term::Var(i - 1 + 2)),
    }
}

/// `Term.inst` (bendtt.lean:453-454): `Term.sub (Subst.one v) f`.
pub fn term_inst(m: &mut Meter, f: &Tm, v: &Tm) -> Lim<Tm> {
    term_sub(m, &Subst::One(v.clone()), f)
}
