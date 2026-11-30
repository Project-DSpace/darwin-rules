//! Bend's type check on stored definitions.
//!
//! A store does not run the type check (FORMAT.md section 12.1), but the
//! types are stored and are part of each key, so any tool can say whether a
//! stored definition passes Bend's type check. This module runs the
//! kernel's `Def.check` (bendtt.lean:1447-1454) of the BendTT port on each
//! member of a group, with Bend's own step budget `FUEL` for each check, as
//! Bend runs it. Its answer is Bend's answer.
//!
//! The book of the check holds, in this order: every group that the group
//! names, directly or through other groups, each after the groups that it
//! names (an order in which a store can hold them), then the members of the
//! group in position order. Names and labels are the strings of
//! [`crate::term`].

use std::collections::BTreeSet;
use std::fmt;

use bendtt_check::env::book_of;
use bendtt_check::meter::{Meter, lim};
use bendtt_check::types::{Def, Fail};
use bendtt_check::validate::def_check;

use crate::group::{Group, Key, Stored};
use crate::term::{member_names, member_terms};

/// Why a group does not pass the type check.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TypeFail {
    /// The group names this key, directly or through another group, and
    /// the stored set does not hold it.
    Missing(Key),
    /// The kernel refused the member at `position` with this message.
    Kernel { position: u32, message: String },
}

impl fmt::Display for TypeFail {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TypeFail::Missing(k) => write!(f, "the key 0x{} is not in the stored groups", crate::hex(k)),
            TypeFail::Kernel { position, message } => {
                write!(f, "the member at position {position} does not pass the type check:\n{message}")
            }
        }
    }
}

impl std::error::Error for TypeFail {}

/// The groups that `group` names, directly or through other groups, each
/// after the groups that it names. A walk with an explicit stack.
fn dependencies<'s>(group: &Group, stored: &'s Stored) -> Result<Vec<&'s Group>, TypeFail> {
    let mut order: Vec<&'s Group> = Vec::new();
    let mut seen: BTreeSet<Key> = BTreeSet::new();
    // Each entry: a group and whether its dependencies are already on the
    // stack.
    let mut work: Vec<(&'s Group, bool)> = Vec::new();
    for k in group.named_keys() {
        let (g, _) = stored.find(&k).ok_or(TypeFail::Missing(k))?;
        work.push((g, false));
    }
    while let Some((g, expanded)) = work.pop() {
        if expanded {
            order.push(g);
            continue;
        }
        if !seen.insert(g.hash()) {
            continue;
        }
        work.push((g, true));
        for k in g.named_keys() {
            let (d, _) = stored.find(&k).ok_or(TypeFail::Missing(k))?;
            if !seen.contains(&d.hash()) {
                work.push((d, false));
            }
        }
    }
    Ok(order)
}

/// The definitions of a group, named by their keys.
fn defs_of(group: &Group) -> Vec<Def> {
    let names = member_names(group);
    let terms = member_terms(group, &names);
    terms.into_iter().zip(group.members()).zip(names).map(|(((ty, v), m), k)| Def { k, ty, v, o: m.opaque }).collect()
}

/// Runs Bend's type check on each member of `group`, in position order,
/// with the definitions of `stored` that it names. The first member that
/// fails gives the answer.
pub fn typecheck(group: &Group, stored: &Stored) -> Result<(), TypeFail> {
    let deps = dependencies(group, stored)?;
    let mut defs: Vec<Def> = Vec::new();
    for g in &deps {
        defs.extend(defs_of(g));
    }
    let base = defs.len() as u64;
    let own = defs_of(group);
    defs.extend(own.iter().cloned());
    let m = &mut Meter::new();
    let transparent: Vec<Def> = defs.iter().map(|d| Def { o: false, ..d.clone() }).collect();
    let book = lim(book_of(m, defs));
    let open = lim(book_of(m, transparent));
    for (p, d) in own.iter().enumerate() {
        if let Err(Fail::Msg(message)) = def_check(m, &book, (&book, &open), base + p as u64, d) {
            return Err(TypeFail::Kernel { position: p as u32, message });
        }
    }
    Ok(())
}

/// Runs [`typecheck`] on each group of a form, in order, each group with
/// the groups before it as the stored set. On a failure, gives the index of
/// the group in `groups`.
pub fn typecheck_form(groups: &[Group]) -> Result<(), (usize, TypeFail)> {
    let mut stored = Stored::new();
    for (i, g) in groups.iter().enumerate() {
        typecheck(g, &stored).map_err(|e| (i, e))?;
        stored.add(g.clone());
    }
    Ok(())
}
