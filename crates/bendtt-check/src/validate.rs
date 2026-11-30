//! Validator (bendtt.lean:1444-1464): `Def.check`, `Book.check_from` and
//! `Book.check`.

use alloc::rc::Rc;
use alloc::string::String;
use alloc::vec::Vec;

use crate::env::{book_index, book_of};
use crate::fuel::FUEL;
use crate::list::List;
use crate::live::term_tree;
use crate::meter::{Meter, units_for_bytes};
use crate::quan::t1;
use crate::ren::term_ren;
use crate::types::{Book, Def, Fail, Guard, Ren, Res, term_eq};
use crate::typing::{res_need, term_check};

/// `Def.check` (bendtt.lean:1447-1454):
/// ```text
/// let ck := if d.o then ls.2 else ls.1
/// Res.need (Book.index bk d.k == some i) "a fresh name"
/// Term.check ck FUEL [] d.T T1
/// Term.check ck FUEL [] d.v d.T
/// Res.need (Term.ren Nat.succ d.v == d.v) "a closed def"
/// let g : Guard := ⟨bk, i, [], [], []⟩
/// Res.need (Term.tree g [] d.v) "affine live code, calls that descend"
/// ```
/// Each `Term.check` starts a fresh [`FUEL`].
pub fn def_check(m: &mut Meter, bk: &Book, ls: (&Book, &Book), i: u64, d: &Def) -> Res<()> {
    let ck = if d.o { ls.1 } else { ls.0 };
    res_need(book_index(bk, &d.k) == Some(i), "a fresh name")?;
    let k = t1(m)?;
    term_check(m, ck, FUEL, &List::nil(), &d.ty, &k)?;
    term_check(m, ck, FUEL, &List::nil(), &d.v, &d.ty)?;
    let r = term_ren(m, &Ren::Succ, &d.v)?;
    res_need(term_eq(m, &r, &d.v)?, "a closed def")?;
    let g = Guard { book: bk, self_: i, cols: Rc::new(Vec::new()), tags: List::nil(), hits: List::nil() };
    res_need(term_tree(m, &g, &List::nil(), &d.v)?, "affine live code, calls that descend")
}

/// `Book.check_from` (bendtt.lean:1457-1461): ls holds bk, and bk with
/// every def transparent. The arms: `_, [] => pure ()`;
/// `i, d :: ds => do (Def.check bk ls i d).mapError (fun e => "In " ++ d.k
/// ++ ":\n" ++ e); Book.check_from bk ls (i + 1) ds`.
/// Lean's recursion walks the list (a tail call); the port's loop checks
/// the defs in the same order and stops at the same first failure.
pub fn book_check_from(m: &mut Meter, bk: &Book, ls: (&Book, &Book), i: u64, ds: &[Def]) -> Res<()> {
    for (i, d) in (i..).zip(ds.iter()) {
        if let Err(Fail::Msg(e)) = def_check(m, bk, ls, i, d) {
            let mut s = String::from("In ");
            s.push_str(&d.k);
            s.push_str(":\n");
            s.push_str(&e);
            m.alloc(units_for_bytes(s.len()))?;
            return Err(Fail::Msg(s));
        }
    }
    Ok(())
}

/// `Book.check` (bendtt.lean:1463-1464):
/// `Book.check_from bk (bk, Book.of (bk.defs.map ({ · with o := false }))) 0 bk.defs`.
pub fn book_check(m: &mut Meter, bk: &Book) -> Res<()> {
    m.alloc(1 + bk.defs.len() as u64)?;
    let ds: Vec<Def> = bk.defs.iter().map(|d| Def { o: false, ..d.clone() }).collect();
    let tb = book_of(m, ds)?;
    book_check_from(m, bk, (bk, &tb), 0, &bk.defs)
}
