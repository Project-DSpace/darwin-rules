//! The store's checks (FORMAT.md section 12.1), in their order:
//!
//! 1. decode ([`crate::decode::decode`]), code 1, `at` an offset;
//! 2. opaque, code 5, `at` a position;
//! 3. unknown key, code 2, `at` an offset;
//! 4. not closed, code 3, `at` a position;
//! 5. one component, code 6 (not canonical), `at` a position;
//! 6. canonical order, code 6 (not canonical) or 7 (tied), `at` a position;
//! 7. not live, code 4, `at` a position.
//!
//! The first check that fails gives the refusal. Every check walks the
//! nodes with loops and no recursion, so a group of any depth is checked on
//! any thread. Check 7 follows the work method of FORMAT.md section 12.2
//! ([`crate::live`]). [`check_live_kernel`] gives the same answer with the
//! kernel's functions of the BendTT port, as Lean writes them; it is the
//! reference that the tests compare with.

use std::collections::BTreeSet;
use std::rc::Rc;

use bendtt_check::env::book_of;
use bendtt_check::list::List;
use bendtt_check::live::term_tree;
use bendtt_check::meter::{Meter, lim};
use bendtt_check::types::{Def, Guard, Name, Term};

use crate::decode::decode;
use crate::group::{Code, Group, Key, Kind, Refusal};
use crate::live::{child_live, first_not_live};
use crate::term::{key_name, member_names, member_terms};

/// Runs every check of FORMAT.md section 12.1 on the bytes of a group.
/// `stored` says whether a key is the key of a member of a stored group.
/// `Ok` when the store accepts the group.
pub fn check(group: &[u8], stored: &dyn Fn(&Key) -> bool) -> Result<(), Refusal> {
    let g = decode(group)?;
    check_decoded(&g, stored)
}

/// Runs checks 2 to 7 on a group that decoding accepted.
pub fn check_decoded(g: &Group, stored: &dyn Fn(&Key) -> bool) -> Result<(), Refusal> {
    check_opaque(g)?;
    check_keys(g, stored)?;
    check_closed(g)?;
    check_component(g)?;
    check_order(g)?;
    check_live(g)
}

/// Check 2: the first member, in position order, with the opaque flag.
pub fn check_opaque(g: &Group) -> Result<(), Refusal> {
    match g.members().iter().position(|m| m.opaque) {
        Some(p) => Err(Refusal::new(Code::Opaque, p as u64)),
        None => Ok(()),
    }
}

/// Check 3: the first tag 0x01 node, in offset order, whose key is not
/// stored. `at` is its offset.
pub fn check_keys(g: &Group, stored: &dyn Fn(&Key) -> bool) -> Result<(), Refusal> {
    for n in g.nodes() {
        if let Kind::Key(k) = &n.kind
            && !stored(k)
        {
            return Err(Refusal::new(Code::UnknownKey, n.offset as u64));
        }
    }
    Ok(())
}

/// The binders that a path from a node into each of its children passes:
/// one into f of `Let`, B of `All`, f of `Lam` and B of `Sig`, two into P
/// of `Rwt`, none elsewhere (FORMAT.md section 12.1, check 4).
fn binders(kind: &Kind) -> [u64; 3] {
    match kind {
        Kind::Let(_) | Kind::All(_) | Kind::Sig(_) => [0, 1, 0],
        Kind::Lam(_) => [1, 0, 0],
        Kind::Rwt => [0, 2, 0],
        _ => [0, 0, 0],
    }
}

/// Check 4: the first member, in position order, whose body has a free
/// variable. The type is not checked.
pub fn check_closed(g: &Group) -> Result<(), Refusal> {
    let mut depth = vec![0u64; g.nodes().len()];
    for (p, m) in g.members().iter().enumerate() {
        // From the body root down: a parent has a larger index than its
        // children, so its depth is known before theirs.
        depth[m.body_root] = 0;
        for i in m.body_nodes().rev() {
            let n = g.node(i);
            let d = depth[i];
            if let Kind::Var(v) = n.kind
                && u64::from(v) >= d
            {
                return Err(Refusal::new(Code::NotClosed, p as u64));
            }
            let b = binders(&n.kind);
            for (j, &c) in n.children().iter().enumerate() {
                depth[c] = d + b[j];
            }
        }
    }
    Ok(())
}

/// The callees of member `p` (FORMAT.md section 7.2): the positions `q`,
/// other than `p`, of the tag 0x13 nodes at live positions in its body, in
/// increasing order, each once.
pub fn callees(g: &Group, p: usize) -> Vec<u32> {
    let m = &g.members()[p];
    let base = m.type_root + 1;
    let mut live = vec![false; m.body_root + 1 - base];
    live[m.body_root - base] = true;
    let mut out = BTreeSet::new();
    for i in m.body_nodes().rev() {
        let n = g.node(i);
        let l = live[i - base];
        if !l {
            continue;
        }
        if let Kind::Member(q) = n.kind
            && q as usize != p
        {
            out.insert(q);
        }
        for (j, &c) in n.children().iter().enumerate() {
            live[c - base] = child_live(&n.kind, j);
        }
    }
    out.into_iter().collect()
}

/// The edges of the reference graph from member `p` (FORMAT.md section
/// 7.3): the positions of the tag 0x13 nodes in its type and body.
fn references(g: &Group, p: usize) -> BTreeSet<usize> {
    let mut out = BTreeSet::new();
    for i in g.members()[p].nodes() {
        if let Kind::Member(q) = g.node(i).kind {
            out.insert(q as usize);
        }
    }
    out
}

/// The members reachable from member 0 along the edges `adj`.
fn reach(adj: &[BTreeSet<usize>]) -> Vec<bool> {
    let mut seen = vec![false; adj.len()];
    let mut work = vec![0usize];
    seen[0] = true;
    while let Some(v) = work.pop() {
        for &w in &adj[v] {
            if !seen[w] {
                seen[w] = true;
                work.push(w);
            }
        }
    }
    seen
}

/// Check 5: the smallest position `p` such that member `p` is not
/// reachable from member 0, or member 0 is not reachable from member `p`.
pub fn check_component(g: &Group) -> Result<(), Refusal> {
    let k = g.len();
    let fwd: Vec<BTreeSet<usize>> = (0..k).map(|p| references(g, p)).collect();
    let mut rev: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); k];
    for (p, out) in fwd.iter().enumerate() {
        for &q in out {
            rev[q].insert(p);
        }
    }
    let from0 = reach(&fwd);
    let to0 = reach(&rev);
    match (0..k).find(|&p| !from0[p] || !to0[p]) {
        Some(p) => Err(Refusal::new(Code::NotCanonical, p as u64)),
        None => Ok(()),
    }
}

/// The placeholder encoding of member `p` (FORMAT.md section 8.2): its
/// flags byte, then the bytes of its range with the four position bytes of
/// each tag 0x13 node written as zeros.
pub fn placeholder(g: &Group, p: usize) -> Vec<u8> {
    let m = &g.members()[p];
    let mut out = Vec::with_capacity(1 + m.range.len());
    out.push(u8::from(m.opaque));
    out.extend_from_slice(&g.bytes()[m.range.clone()]);
    for i in m.nodes() {
        let n = g.node(i);
        if let Kind::Member(_) = n.kind {
            let at = 1 + n.offset + 1 - m.range.start;
            out[at..at + 4].fill(0);
        }
    }
    out
}

/// Check 6: the check of a given order (FORMAT.md section 8.4).
pub fn check_order(g: &Group) -> Result<(), Refusal> {
    let k = g.len();
    let calls: Vec<Vec<u32>> = (0..k).map(|p| callees(g, p)).collect();
    let marks: Vec<Vec<u8>> = (0..k).map(|p| placeholder(g, p)).collect();
    for i in 0..k {
        if calls[i].iter().any(|&q| q as usize >= i) {
            return Err(Refusal::new(Code::NotCanonical, i as u64));
        }
        let mut tied = false;
        for j in i + 1..k {
            if calls[j].iter().all(|&q| (q as usize) < i) {
                if marks[j] < marks[i] {
                    return Err(Refusal::new(Code::NotCanonical, i as u64));
                }
                if marks[j] == marks[i] {
                    tied = true;
                }
            }
        }
        if tied {
            return Err(Refusal::new(Code::Tied, i as u64));
        }
    }
    Ok(())
}

/// Check 7: the first member `p`, in position order, whose body fails the
/// kernel's live check, `Term.tree` with the guard `⟨book, p, [], [], []⟩`
/// (bendtt.lean:1453-1454), with the index of a callee as FORMAT.md section
/// 12.1, check 7, gives it. The work is that of section 12.2: one walk for
/// the use counts, and a `Pat.cmp` table for each evaluation of
/// `Term.called`. No recursion.
pub fn check_live(g: &Group) -> Result<(), Refusal> {
    match first_not_live(g) {
        Some(p) => Err(Refusal::new(Code::NotLive, p as u64)),
        None => Ok(()),
    }
}

/// Check 7 with the kernel's functions of the BendTT port, as Lean writes
/// them: the same answer as [`check_live`], with much more work on some
/// groups (FORMAT.md section 12.2), and recursion on the native stack as
/// the Lean kernel has it. The tests compare the two. In the book, every
/// key the group names comes before the members, so a live call to it is
/// always allowed; the members follow in position order, so a member's
/// index is its position after those keys (`docs/live-order.md` section 4).
pub fn check_live_kernel(g: &Group) -> Result<(), Refusal> {
    let m = &mut Meter::new();
    let names = member_names(g);
    let terms = member_terms(g, &names);
    let outside = g.named_keys();
    let mut defs: Vec<Def> = Vec::with_capacity(outside.len() + g.len());
    for k in &outside {
        // The live check reads only the index of a name outside the
        // group, never its definition.
        let e = Rc::new(Term::Efq);
        defs.push(Def { k: Rc::from(key_name(k).as_str()), ty: e.clone(), v: e, o: false });
    }
    for (p, (ty, v)) in terms.iter().enumerate() {
        let name: Name = names[p].clone();
        defs.push(Def { k: name, ty: ty.clone(), v: v.clone(), o: false });
    }
    let book = lim(book_of(m, defs));
    let base = outside.len() as u64;
    for (p, (_, v)) in terms.iter().enumerate() {
        let guard = Guard {
            book: &book,
            self_: base + p as u64,
            cols: Rc::new(Vec::new()),
            tags: List::nil(),
            hits: List::nil(),
        };
        if !lim(term_tree(m, &guard, &List::nil(), v)) {
            return Err(Refusal::new(Code::NotLive, p as u64));
        }
    }
    Ok(())
}
