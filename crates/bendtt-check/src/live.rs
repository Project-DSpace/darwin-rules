//! Termination (bendtt.lean:1241-1442): the live check. `Term.uses`, `Pat`,
//! `Pat.ins`, `Guard.pat`, `Guard.at`, the mutual block of `Pat.cmp`,
//! `Pat.fields` and `Pat.visit`, `Arg.cmp`, `Arg.descend`, `Term.called`,
//! `Term.live` and `Term.tree`.
//!
//! # Depth, the tail calls that are loops, and evaluation order
//!
//! Each recursive function enters the depth count once when it is called
//! and leaves it when it returns. These functions are pure and total, so
//! the order in which their `let`s are evaluated changes no answer; it
//! changes only how much work is done, and so the depth and allocation
//! counts. The port follows the Lean binary's generated C (`bendtt.c`
//! beside the kernel binary; FACTS.md, fact 7), where Lean's `&&` and `||`
//! (macro-inlined into a branch) skip their right side, and a call in tail
//! position of a function to itself is a `goto _start`:
//!
//! - `Term.uses` jumps for `Ann`, `Lam` and `Prj` (three jumps).
//! - `Term.live` jumps for `Ann`, `Prj`, and for the last part of `Lam`,
//!   `Tup`, `Mat`, `Rwt` and `Min`, each after the earlier part held; the
//!   `App` and `Let` arms evaluate all their parts, then combine them.
//! - `Term.tree` jumps for `Lam` (after its count holds), `Prj`, the second
//!   side of `Mat` (after the first holds) and the case-tree `App`.
//! - `Pat.visit` jumps for its second side; `Arg.descend` is a loop.
//!
//! The port writes each jump as the next round of a loop, which does not
//! count as depth, and skips what the binary skips.

use alloc::rc::Rc;
use alloc::vec::Vec;
use core::cmp::Ordering;
use core::mem;

use crate::env::{book_index, guard_bind, guard_next};
use crate::list::List;
use crate::meter::{Lim, Meter};
use crate::quan::{quan_allows, quan_live};
use crate::ren::{term_takes, term_unspine};
use crate::types::{Arg, Guard, Tag, Term, Tm};

/// `Term.uses` (bendtt.lean:1256-1285): the live uses of variable i in t.
/// The arms, in order: `Var j`; `Ann x _`; `Let q v f`; `Lam _ f`;
/// `App q f x`; `Tup q a b`; `Prj h`; `Mat _ h m`; `Rwt e _ f`; `Min a b`;
/// `_, _ => 0`.
pub fn term_uses(m: &mut Meter, t: &Tm, i: u64) -> Lim<u64> {
    use Term::*;
    m.enter()?;
    let mut t = t.clone();
    let mut i = i;
    let out = loop {
        let cur = t.clone();
        match &*cur {
            // `| Var j, i => if i == j then 1 else 0`
            Var(j) => break if i == *j { 1 } else { 0 },
            // `| Ann x _, i => Term.uses x i`
            Ann(x, _) => t = x.clone(),
            // `| Let q v f, i =>
            //    let v := if Quan.live q then Term.uses v i else 0
            //    let f := Term.uses f (i + 1)
            //    v + f`
            Let(q, v, f) => {
                let v = if quan_live(*q) { term_uses(m, v, i)? } else { 0 };
                let f = term_uses(m, f, i + 1)?;
                break v + f;
            }
            // `| Lam _ f, i => Term.uses f (i + 1)`
            Lam(_, f) => {
                t = f.clone();
                i += 1;
            }
            // `| App q f x, i =>
            //    let f := Term.uses f i
            //    let x := if Quan.live q then Term.uses x i else 0
            //    f + x`
            App(q, f, x) => {
                let f = term_uses(m, f, i)?;
                let x = if quan_live(*q) { term_uses(m, x, i)? } else { 0 };
                break f + x;
            }
            // `| Tup q a b, i =>
            //    let a := if Quan.live q then Term.uses a i else 0
            //    let b := Term.uses b i
            //    a + b`
            Tup(q, a, b) => {
                let a = if quan_live(*q) { term_uses(m, a, i)? } else { 0 };
                let b = term_uses(m, b, i)?;
                break a + b;
            }
            // `| Prj h, i => Term.uses h i`
            Prj(h) => t = h.clone(),
            // `| Mat _ h m, i => let h := Term.uses h i; let m := Term.uses m i; h + m`
            Mat(_, h, mm) => {
                let h = term_uses(m, h, i)?;
                let mm = term_uses(m, mm, i)?;
                break h + mm;
            }
            // `| Rwt e _ f, i => let e := Term.uses e i; let f := Term.uses f i; e + f`
            Rwt(e, _, f) => {
                let e = term_uses(m, e, i)?;
                let f = term_uses(m, f, i)?;
                break e + f;
            }
            // `| Min a b, i => let a := Term.uses a i; let b := Term.uses b i; a + b`
            Min(a, b) => {
                let a = term_uses(m, a, i)?;
                let b = term_uses(m, b, i)?;
                break a + b;
            }
            // `| _, _ => 0`
            _ => break 0,
        }
    };
    m.leave();
    Ok(out)
}

/// `Pat` (bendtt.lean:1289-1291): a column's pattern, the pieces the def's
/// case tree split open, each a pair of its parts, and holes for the rest.
pub enum Pat {
    Hole,
    Pair(Rc<Pat>, Rc<Pat>),
}

// Dropping a pattern is iterative, as for terms (types.rs): a child that
// only this pattern holds is moved to a work list, and a shared hole is
// left in its place.
fn pat_detach(p: &mut Pat, work: &mut Vec<Pat>, hole: &mut Option<Rc<Pat>>) {
    if let Pat::Pair(a, b) = p {
        for c in [a, b] {
            if matches!(**c, Pat::Pair(..)) && Rc::strong_count(c) == 1 && Rc::weak_count(c) == 0 {
                let h = hole.get_or_insert_with(|| Rc::new(Pat::Hole)).clone();
                let old = mem::replace(c, h);
                if let Ok(inner) = Rc::try_unwrap(old) {
                    work.push(inner);
                }
            }
        }
    }
}

impl Drop for Pat {
    fn drop(&mut self) {
        let mut work: Vec<Pat> = Vec::new();
        let mut hole: Option<Rc<Pat>> = None;
        pat_detach(self, &mut work, &mut hole);
        while let Some(mut p) = work.pop() {
            pat_detach(&mut p, &mut work, &mut hole);
        }
    }
}

/// A pattern node, counting one unit.
fn mk_pat(m: &mut Meter, p: Pat) -> Lim<Rc<Pat>> {
    m.alloc(1)?;
    Ok(Rc::new(p))
}

/// Lean's `==` on `List Bool`, element by element.
fn path_eq(a: &List<bool>, b: &List<bool>) -> bool {
    let mut x = a.iter();
    let mut y = b.iter();
    loop {
        match (x.next(), y.next()) {
            (None, None) => return true,
            (Some(p), Some(q)) if p == q => {}
            _ => return false,
        }
    }
}

/// Lean's `List.reverse`, one unit a cell.
fn path_reverse(m: &mut Meter, a: &List<bool>) -> Lim<List<bool>> {
    let mut out = List::nil();
    for b in a.iter() {
        out = List::cons(m, *b, &out)?;
    }
    Ok(out)
}

/// `Pat.ins` (bendtt.lean:1294-1298): p, split open down to the piece at π
/// (outermost step first). The arms, in order: `[], p => p`;
/// `b :: π, p => let (x, y) := match p with | .pair x y => (x, y)
/// | .hole => (.hole, .hole); if b then .pair x (Pat.ins π y)
/// else .pair (Pat.ins π x) y`.
pub fn pat_ins(m: &mut Meter, pi: &List<bool>, p: &Rc<Pat>) -> Lim<Rc<Pat>> {
    m.enter()?;
    let out = match pi.uncons() {
        None => p.clone(),
        Some((b, rest)) => {
            let (x, y) = match &**p {
                Pat::Pair(x, y) => (x.clone(), y.clone()),
                Pat::Hole => (mk_pat(m, Pat::Hole)?, mk_pat(m, Pat::Hole)?),
            };
            if *b {
                let y = pat_ins(m, rest, &y)?;
                mk_pat(m, Pat::Pair(x, y))?
            } else {
                let x = pat_ins(m, rest, &x)?;
                mk_pat(m, Pat::Pair(x, y))?
            }
        }
    };
    m.leave();
    Ok(out)
}

/// `Guard.pat` (bendtt.lean:1302-1305): column j's pattern, split down to
/// every variable the case tree bound in it and every label a match hit.
/// `let ps := (g.tags.filterMap id ++ g.hits.map (·.1)).filterMap fun (c, π)
/// => if c == j then some π else none;
/// ps.foldl (fun p π => Pat.ins π.reverse p) .hole`.
/// The port walks the tags, then the hits, in list order, and inserts each
/// path of column j as it comes: the same paths in the same order.
pub fn guard_pat(m: &mut Meter, g: &Guard<'_>, j: u64) -> Lim<Rc<Pat>> {
    let mut p = mk_pat(m, Pat::Hole)?;
    for (c, pi) in g.tags.iter().flatten() {
        if *c == j {
            let r = path_reverse(m, pi)?;
            p = pat_ins(m, &r, &p)?;
        }
    }
    for ((c, pi), _) in g.hits.iter() {
        if *c == j {
            let r = path_reverse(m, pi)?;
            p = pat_ins(m, &r, &p)?;
        }
    }
    Ok(p)
}

/// `Guard.at` (bendtt.lean:1309-1312): x is the piece at π of column j as
/// the case tree saw it. The arms: `Var v => g.tags[v]? == some (some (j, π))`;
/// `Lab k => g.hits.contains ((j, π), k)`; `_ => false`.
pub fn guard_at(g: &Guard<'_>, j: u64, pi: &List<bool>, x: &Term) -> bool {
    match x {
        Term::Var(v) => match g.tags.get(*v) {
            Some(Some((c, rho))) => *c == j && path_eq(rho, pi),
            _ => false,
        },
        Term::Lab(k) => g.hits.iter().any(|((c, rho), l)| *c == j && path_eq(rho, pi) && **l == **k),
        _ => false,
    }
}

/// Lean's `Ordering.then`: `a.then b` is `b` when a is `.eq`, else a.
fn ord_then(a: Ordering, b: Ordering) -> Ordering {
    match a {
        Ordering::Equal => b,
        a => a,
    }
}

/// `Pat.cmp` (bendtt.lean:1318-1324): how x compares to the piece at π of
/// column j, whose pattern is p.
/// `match Pat.fields g j p π x with | .ok o => o | .error bad => match p with
/// | .pair _ b => if Pat.visit g j bad b (true :: π) x then .lt else .gt
/// | .hole => .gt`.
pub fn pat_cmp(m: &mut Meter, g: &Guard<'_>, j: u64, p: &Rc<Pat>, pi: &List<bool>, x: &Tm) -> Lim<Ordering> {
    m.enter()?;
    let out = match pat_fields(m, g, j, p, pi, x)? {
        Ok(o) => o,
        Err(bad) => match &**p {
            Pat::Pair(_, b) => {
                let tp = List::cons(m, true, pi)?;
                if pat_visit(m, g, j, &bad, b, &tp, x)? { Ordering::Less } else { Ordering::Greater }
            }
            Pat::Hole => Ordering::Greater,
        },
    };
    m.leave();
    Ok(out)
}

/// `Pat.fields` (bendtt.lean:1331-1342): x against the piece at π, whose
/// pattern is p: `.ok` with how they compare, or `.error` with the path of
/// the first field that may be bigger.
/// `if g.at j π x then .ok .eq else match p, x with
/// | .pair a b, Tup q x y =>
///   let o := if Quan.live q then Pat.cmp g j a (false :: π) x
///     else if g.at j (false :: π) x then .eq else .gt
///   match o with
///   | .gt => .error (false :: π)
///   | o => (Pat.fields g j b (true :: π) y).map o.then
/// | _, _ => .error π`.
pub fn pat_fields(
    m: &mut Meter,
    g: &Guard<'_>,
    j: u64,
    p: &Rc<Pat>,
    pi: &List<bool>,
    x: &Tm,
) -> Lim<Result<Ordering, List<bool>>> {
    m.enter()?;
    let out = if guard_at(g, j, pi, x) {
        Ok(Ordering::Equal)
    } else {
        match (&**p, &**x) {
            (Pat::Pair(a, b), Term::Tup(q, x1, y1)) => {
                let fp = List::cons(m, false, pi)?;
                let o = if quan_live(*q) {
                    pat_cmp(m, g, j, a, &fp, x1)?
                } else if guard_at(g, j, &fp, x1) {
                    Ordering::Equal
                } else {
                    Ordering::Greater
                };
                match o {
                    Ordering::Greater => Err(fp),
                    o => {
                        let tp = List::cons(m, true, pi)?;
                        pat_fields(m, g, j, b, &tp, y1)?.map(|v| ord_then(o, v))
                    }
                }
            }
            _ => Err(pi.clone()),
        }
    };
    m.leave();
    Ok(out)
}

/// `Pat.visit` (bendtt.lean:1347-1353): x is no bigger than a field on the
/// chain q at ρ, other than the one that failed.
/// `match q with | .pair a b => (bad != false :: ρ && Pat.cmp g j a (false :: ρ) x != .gt)
/// || Pat.visit g j bad b (true :: ρ) x | .hole => false`.
/// The second side of `||` is the loop's next round.
pub fn pat_visit(
    m: &mut Meter,
    g: &Guard<'_>,
    j: u64,
    bad: &List<bool>,
    q: &Rc<Pat>,
    rho: &List<bool>,
    x: &Tm,
) -> Lim<bool> {
    m.enter()?;
    let mut q = q.clone();
    let mut rho = rho.clone();
    let out = loop {
        let cur = q.clone();
        match &*cur {
            Pat::Pair(a, b) => {
                let fp = List::cons(m, false, &rho)?;
                if !path_eq(bad, &fp) && pat_cmp(m, g, j, a, &fp, x)? != Ordering::Greater {
                    break true;
                }
                rho = List::cons(m, true, &rho)?;
                q = b.clone();
            }
            Pat::Hole => break false,
        }
    };
    m.leave();
    Ok(out)
}

/// `Arg.cmp` (bendtt.lean:1356-1363).
/// `| (q, x) => if g.cols[j]? != some (Quan.live q) then .gt
/// else if Quan.live q then Pat.cmp g j (g.pat j) [] x else .eq`.
pub fn arg_cmp(m: &mut Meter, g: &Guard<'_>, j: u64, a: &Arg) -> Lim<Ordering> {
    let (q, x) = a;
    let col = usize::try_from(j).ok().and_then(|j| g.cols.get(j)).copied();
    if col != Some(quan_live(*q)) {
        Ok(Ordering::Greater)
    } else if quan_live(*q) {
        let p = guard_pat(m, g, j)?;
        pat_cmp(m, g, j, &p, &List::nil(), x)
    } else {
        Ok(Ordering::Equal)
    }
}

/// `Arg.descend` (bendtt.lean:1365-1370). The arms: `_, [] => .eq`;
/// `j, x :: xs => match Arg.cmp g j x with | .eq => Arg.descend g (j + 1) xs
/// | o => o`. Lean's recursion walks the list (a tail call, a jump in the
/// binary); the port's loop takes the same steps.
pub fn arg_descend(m: &mut Meter, g: &Guard<'_>, j: u64, xs: &List<Arg>) -> Lim<Ordering> {
    let mut j = j;
    for x in xs.iter() {
        match arg_cmp(m, g, j, x)? {
            Ordering::Equal => j += 1,
            o => return Ok(o),
        }
    }
    Ok(Ordering::Equal)
}

/// `Term.called` (bendtt.lean:1373-1379): a live call names an earlier
/// def, or its own def on a descent.
/// `match Term.unspine t [] with
/// | (Ref k, xs) => match Book.index g.book k with
///   | some j => j < g.self || (j == g.self && Arg.descend g 0 xs == .lt)
///   | none => false
/// | _ => true`.
pub fn term_called(m: &mut Meter, g: &Guard<'_>, t: &Tm) -> Lim<bool> {
    let (h, xs) = term_unspine(m, t, &List::nil())?;
    Ok(match &*h {
        Term::Ref(k) => match book_index(g.book, k) {
            Some(j) => j < g.self_ || (j == g.self_ && arg_descend(m, g, 0, &xs)? == Ordering::Less),
            None => false,
        },
        _ => true,
    })
}

/// `Term.live` (bendtt.lean:1382-1416): the live check of a term; top is
/// false on the head of an App. The arms, in order: `top, App q f x`;
/// `top, Ref k`; `Ann x _`; `Let q v f`; `Lam q f`; `Tup q a b`; `Prj h`;
/// `Mat _ h m`; `Rwt e _ f`; `Min a b`; `_, _ => true`.
pub fn term_live(m: &mut Meter, g: &Guard<'_>, top: bool, t: &Tm) -> Lim<bool> {
    use Term::*;
    m.enter()?;
    let mut g = g.clone();
    let mut top = top;
    let mut t = t.clone();
    let out = loop {
        let cur = t.clone();
        match &*cur {
            // `| top, App q f x =>
            //    let s := !top || Term.called g (App q f x)
            //    let f := Term.live g false f
            //    let x := !Quan.live q || Term.live g true x
            //    s && f && x`
            App(q, f, x) => {
                let s = !top || term_called(m, &g, &cur)?;
                let f = term_live(m, &g, false, f)?;
                let x = !quan_live(*q) || term_live(m, &g, true, x)?;
                break s && f && x;
            }
            // `| top, Ref k => !top || Term.called g (Ref k)`
            Ref(_) => break !top || term_called(m, &g, &cur)?,
            // `| _, Ann x _ => Term.live g true x`
            Ann(x, _) => {
                top = true;
                t = x.clone();
            }
            // `| _, Let q v f =>
            //    let a := Quan.allows q (Term.uses f 0)
            //    let v := !Quan.live q || Term.live g true v
            //    let f := Term.live (Guard.bind g none) true f
            //    a && v && f`
            Let(q, v, f) => {
                let a = quan_allows(*q, term_uses(m, f, 0)?);
                let v = !quan_live(*q) || term_live(m, &g, true, v)?;
                let gb = guard_bind(m, &g, None)?;
                let f = term_live(m, &gb, true, f)?;
                break a && v && f;
            }
            // `| _, Lam q f =>
            //    let a := Quan.allows q (Term.uses f 0)
            //    let f := Term.live (Guard.bind g none) true f
            //    a && f`
            Lam(q, f) => {
                if !quan_allows(*q, term_uses(m, f, 0)?) {
                    break false;
                }
                g = guard_bind(m, &g, None)?;
                top = true;
                t = f.clone();
            }
            // `| _, Tup q a b =>
            //    let a := !Quan.live q || Term.live g true a
            //    let b := Term.live g true b
            //    a && b`
            Tup(q, a, b) => {
                if !(!quan_live(*q) || term_live(m, &g, true, a)?) {
                    break false;
                }
                top = true;
                t = b.clone();
            }
            // `| _, Prj h => Term.live g true h`
            Prj(h) => {
                top = true;
                t = h.clone();
            }
            // `| _, Mat _ h m => let h := Term.live g true h;
            //    let m := Term.live g true m; h && m`
            Mat(_, h, mm) => {
                if !term_live(m, &g, true, h)? {
                    break false;
                }
                top = true;
                t = mm.clone();
            }
            // `| _, Rwt e _ f => let e := Term.live g true e;
            //    let f := Term.live g true f; e && f`
            Rwt(e, _, f) => {
                if !term_live(m, &g, true, e)? {
                    break false;
                }
                top = true;
                t = f.clone();
            }
            // `| _, Min a b => let a := Term.live g true a;
            //    let b := Term.live g true b; a && b`
            Min(a, b) => {
                if !term_live(m, &g, true, a)? {
                    break false;
                }
                top = true;
                t = b.clone();
            }
            // `| _, _ => true`
            _ => break true,
        }
    };
    m.leave();
    Ok(out)
}

/// `Term.tree` (bendtt.lean:1419-1442): the live check of a def's case
/// tree; ps are the pending arguments. The arms, in order: `Lam q f`;
/// `Prj h`; `Mat k h m`; `Efq`; `App q f (Var v)`; `t`.
pub fn term_tree(m: &mut Meter, g: &Guard<'_>, ps: &List<Tag>, t: &Tm) -> Lim<bool> {
    use Term::*;
    m.enter()?;
    let mut g = g.clone();
    let mut ps = ps.clone();
    let mut t = t.clone();
    let out = loop {
        let cur = t.clone();
        match &*cur {
            // `| Lam q f =>
            //    let (p, g, ps) := Guard.next g ps (Quan.live q)
            //    let a := Quan.allows q (Term.uses f 0)
            //    let f := Term.tree (Guard.bind g p) ps f
            //    a && f`
            Lam(q, f) => {
                let (p, g2, ps2) = guard_next(m, &g, &ps, quan_live(*q))?;
                if !quan_allows(*q, term_uses(m, f, 0)?) {
                    break false;
                }
                g = guard_bind(m, &g2, p)?;
                ps = ps2;
                t = f.clone();
            }
            // `| Prj h =>
            //    let (p, g, ps) := Guard.next g ps true
            //    let a := p.map (fun (j, π) => (j, false :: π))
            //    let b := p.map (fun (j, π) => (j, true :: π))
            //    Term.tree g (a :: b :: ps) h`
            Prj(h) => {
                let (p, g2, ps2) = guard_next(m, &g, &ps, true)?;
                let a: Tag = match &p {
                    Some((j, pi)) => Some((*j, List::cons(m, false, pi)?)),
                    None => None,
                };
                let b: Tag = match &p {
                    Some((j, pi)) => Some((*j, List::cons(m, true, pi)?)),
                    None => None,
                };
                let l1 = List::cons(m, b, &ps2)?;
                ps = List::cons(m, a, &l1)?;
                g = g2;
                t = h.clone();
            }
            // `| Mat k h m =>
            //    let (p, g, ps) := Guard.next g ps true
            //    let hits := p.toList.map (·, k) ++ g.hits
            //    let h := Term.tree { g with hits := hits } ps h
            //    let m := Term.tree g (p :: ps) m
            //    h && m`
            Mat(k, h, mm) => {
                let (p, g2, ps2) = guard_next(m, &g, &ps, true)?;
                let hits = match &p {
                    Some(jp) => List::cons(m, (jp.clone(), k.clone()), &g2.hits)?,
                    None => g2.hits.clone(),
                };
                let gh = Guard { hits, ..g2.clone() };
                if !term_tree(m, &gh, &ps2, h)? {
                    break false;
                }
                ps = List::cons(m, p, &ps2)?;
                g = g2;
                t = mm.clone();
            }
            // `| Efq => true`
            Efq => break true,
            // `| App q f (Var v) =>
            //    if Term.takes (Term.unspine f []).1 then
            //      Term.tree g ((g.tags[v]?).join :: ps) f
            //    else
            //      Term.live g true (App q f (Var v))`
            App(_, f, x) if matches!(&**x, Var(_)) => {
                let v = match &**x {
                    Var(v) => *v,
                    _ => unreachable!(),
                };
                let (hd, _) = term_unspine(m, f, &List::nil())?;
                if term_takes(&hd) {
                    let tag: Tag = g.tags.get(v).cloned().flatten();
                    ps = List::cons(m, tag, &ps)?;
                    t = f.clone();
                } else {
                    break term_live(m, &g, true, &cur)?;
                }
            }
            // `| t => Term.live g true t`
            _ => break term_live(m, &g, true, &cur)?,
        }
    };
    m.leave();
    Ok(out)
}
