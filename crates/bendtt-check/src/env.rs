//! Env, Book, Ctx and Guard (bendtt.lean:456-506).

use alloc::collections::BTreeMap;
use alloc::rc::Rc;
use alloc::vec::Vec;

use crate::list::List;
use crate::meter::{Lim, Meter};
use crate::ren::term_ren;
use crate::subst::term_sub;
use crate::types::{Book, Ctx, Def, Env, Guard, Name, Ren, Subst, Tag, Term, Tm};

/// `Env.sub` (bendtt.lean:459-462). The arms: `[], i => Var i`;
/// `x :: _, 0 => x`; `_ :: e, i + 1 => Env.sub e i`. Lean's recursion walks
/// the list (a tail call); the port's loop takes the same steps.
pub fn env_sub(m: &mut Meter, e: &Env, i: u64) -> Lim<Tm> {
    let mut e = e;
    let mut i = i;
    loop {
        match e.uncons() {
            None => return m.mk(Term::Var(i)),
            Some((x, _)) if i == 0 => return Ok(x.clone()),
            Some((_, rest)) => {
                e = rest;
                i -= 1;
            }
        }
    }
}

/// `Book.table` (bendtt.lean:108-110): each def at its index, from n on;
/// a def's first copy wins. Lean's arms are `_, [] => {}` and
/// `n, d :: ds => (Book.table (n + 1) ds).insert d.k (n, d)`: the table of
/// the rest is built first, then each def is inserted over it, so the
/// earliest copy of a name is the one that stays. The port's loop inserts
/// from the last def to the first, which builds the same table.
pub fn book_table(m: &mut Meter, n: u64, ds: &[Def]) -> Lim<BTreeMap<Name, (u64, Def)>> {
    let mut lib: BTreeMap<Name, (u64, Def)> = BTreeMap::new();
    for (j, d) in ds.iter().enumerate().rev() {
        m.alloc(1)?;
        lib.insert(d.k.clone(), (n + j as u64, d.clone()));
    }
    Ok(lib)
}

/// `Book.get` (bendtt.lean:467-468).
pub fn book_get(bk: &Book, k: &str) -> Option<Def> {
    bk.lib.get(k).map(|e| e.1.clone())
}

/// `Book.index` (bendtt.lean:470-471).
pub fn book_index(bk: &Book, k: &str) -> Option<u64> {
    bk.lib.get(k).map(|e| e.0)
}

// `Book.length` (bendtt.lean:473-474) is not ported: no running code calls
// it (only the proofs in the file's later sections use it).

/// `Book.of` (bendtt.lean:476-477): `⟨ds, Book.table 0 ds, rfl⟩`.
pub fn book_of(m: &mut Meter, ds: Vec<Def>) -> Lim<Book> {
    let lib = book_table(m, 0, &ds)?;
    Ok(Book { defs: ds, lib })
}

/// `Ctx.sub` (bendtt.lean:483-487): replaces each let variable by its
/// value; every index stays. The arms, in order:
/// `[], i => Var i`;
/// `(_, some v) :: c, 0 => Term.ren Nat.succ (Term.sub (Ctx.sub c) v)`;
/// `(_, none) :: _, 0 => Var 0`;
/// `_ :: c, i + 1 => Term.ren Nat.succ (Ctx.sub c i)`.
pub fn ctx_sub(m: &mut Meter, c: &Ctx, i: u64) -> Lim<Tm> {
    m.enter()?;
    let out = match c.uncons() {
        None => m.mk(Term::Var(i))?,
        Some(((_, Some(v)), c)) if i == 0 => {
            let t = term_sub(m, &Subst::Ctx(c.clone()), v)?;
            term_ren(m, &Ren::Succ, &t)?
        }
        Some(((_, None), _)) if i == 0 => m.mk(Term::Var(0))?,
        Some((_, c)) => {
            let t = ctx_sub(m, c, i - 1)?;
            term_ren(m, &Ren::Succ, &t)?
        }
    };
    m.leave();
    Ok(out)
}

/// `Ctx.zeta` (bendtt.lean:490-491):
/// `if c.any (·.2.isSome) then Term.sub (Ctx.sub c) t else t`.
pub fn ctx_zeta(m: &mut Meter, c: &Ctx, t: &Tm) -> Lim<Tm> {
    if c.iter().any(|e| e.1.is_some()) { term_sub(m, &Subst::Ctx(c.clone()), t) } else { Ok(t.clone()) }
}

/// `Guard.bind` (bendtt.lean:496-497): `{ g with tags := o :: g.tags }`.
pub fn guard_bind<'a>(m: &mut Meter, g: &Guard<'a>, o: Tag) -> Lim<Guard<'a>> {
    let tags = List::cons(m, o, &g.tags)?;
    Ok(Guard { tags, ..g.clone() })
}

/// `Guard.next` (bendtt.lean:501-506): the tag of the next argument of a
/// case tree: a pending piece, or a new column of the given liveness.
/// The arms: `p :: ps, _ => (p, g, ps)`; and for `[], l`:
/// `p := some (g.cols.length, [])`, `g := { g with cols := g.cols ++ [l] }`,
/// `(p, g, [])`.
pub fn guard_next<'a>(m: &mut Meter, g: &Guard<'a>, ps: &List<Tag>, l: bool) -> Lim<(Tag, Guard<'a>, List<Tag>)> {
    match ps.uncons() {
        Some((p, ps)) => Ok((p.clone(), g.clone(), ps.clone())),
        None => {
            let p: Tag = Some((g.cols.len() as u64, List::nil()));
            m.alloc(1 + g.cols.len() as u64 / 8)?;
            let mut cols: Vec<bool> = Vec::with_capacity(g.cols.len() + 1);
            cols.extend_from_slice(&g.cols);
            cols.push(l);
            let g = Guard { cols: Rc::new(cols), ..g.clone() };
            Ok((p, g, List::nil()))
        }
    }
}
