//! Quan (bendtt.lean:159-203).

use alloc::rc::Rc;

use crate::meter::{Lim, Meter};
use crate::types::{Name, Quan, Term, Tm};

/// `Quan.live` (bendtt.lean:162-164).
pub fn quan_live(q: Quan) -> bool {
    !matches!(q, Quan::Q0)
}

/// `Quan.lin` (bendtt.lean:168-170): a λ+ converts as a λ.
pub fn quan_lin(q: Quan) -> Quan {
    match q {
        Quan::Q2 => Quan::Q1,
        q => q,
    }
}

/// `Quan.fld` (bendtt.lean:173-176): the quantity of a pair's first field,
/// when the pair is used at q.
pub fn quan_fld(p: Quan, q: Quan) -> Quan {
    match (p, q) {
        (Quan::Q0, _) => Quan::Q0,
        (Quan::Q1, q) => q,
        (Quan::Q2, _) => Quan::Q2,
    }
}

/// `abbrev T1 : Term := Typ (Lab "Q1")` (bendtt.lean:179): Type.
pub fn t1(m: &mut Meter) -> Lim<Tm> {
    let l = m.mk(Term::Lab(Rc::from("Q1")))?;
    m.mk(Term::Typ(l))
}

/// `abbrev T2 : Term := Typ (Lab "Q2")` (bendtt.lean:180): Data.
pub fn t2(m: &mut Meter) -> Lim<Tm> {
    let l = m.mk(Term::Lab(Rc::from("Q2")))?;
    m.mk(Term::Typ(l))
}

/// `Term.kindof` (bendtt.lean:183-186): the kind a q binder's domain
/// needs, inside a type of kind K.
#[allow(non_snake_case)]
pub fn term_kindof(m: &mut Meter, q: Quan, K: &Tm) -> Lim<Tm> {
    match q {
        Quan::Q0 => t1(m),
        Quan::Q1 => Ok(K.clone()),
        Quan::Q2 => t2(m),
    }
}

/// `QS : List String := ["Q0", "Q1", "Q2"]` (bendtt.lean:189).
pub const QS: [&str; 3] = ["Q0", "Q1", "Q2"];

/// `QS` as the labels of an `Enu`, as the kernel uses it (`Enu QS`).
pub fn qs(m: &mut Meter) -> Lim<Rc<[Name]>> {
    m.alloc(1 + QS.len() as u64)?;
    Ok(QS.iter().map(|k| Rc::<str>::from(*k)).collect())
}

fn is_lab(t: &Term, k: &str) -> bool {
    matches!(t, Term::Lab(l) if &**l == k)
}

/// `Term.qmin` (bendtt.lean:193-197): the meet of two quantities, as far
/// as they are known. The arms, in order:
/// `Lab "Q2", b | b, Lab "Q2" => b`; `Lab "Q0", _ | _, Lab "Q0" => Lab "Q0"`;
/// `Lab "Q1", Lab "Q1" => Lab "Q1"`; `a, b => Min a b`.
pub fn term_qmin(m: &mut Meter, a: &Tm, b: &Tm) -> Lim<Tm> {
    if is_lab(a, "Q2") {
        return Ok(b.clone());
    }
    if is_lab(b, "Q2") {
        return Ok(a.clone());
    }
    if is_lab(a, "Q0") || is_lab(b, "Q0") {
        return m.mk(Term::Lab(Rc::from("Q0")));
    }
    if is_lab(a, "Q1") && is_lab(b, "Q1") {
        return m.mk(Term::Lab(Rc::from("Q1")));
    }
    m.mk(Term::Min(a.clone(), b.clone()))
}

/// `Quan.allows` (bendtt.lean:200-203): a q binder allows n live uses.
pub fn quan_allows(q: Quan, n: u64) -> bool {
    match q {
        Quan::Q0 => n == 0,
        Quan::Q1 => n <= 1,
        Quan::Q2 => true,
    }
}
