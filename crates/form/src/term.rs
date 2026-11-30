//! From stored nodes to the kernel's terms, as `docs/live-order.md`
//! section 2 builds "the book of the store".
//!
//! - The name of a member is a string that stands for its key, one string
//!   for each key: [`key_name`]. A tag 0x01 reference is `Ref` of the name
//!   of its key; a tag 0x13 reference with position `q` is `Ref` of the
//!   name of the key of member `q` of the same group.
//! - A label is a string that stands for its bytes, one string for each
//!   label: [`label_name`]. The labels `Q0`, `Q1`, `Q2` and `()` stand for
//!   those same strings, which the kernel reads.
//!
//! The kernel compares names and labels only for equality (apart from the
//! three quantity labels), so these strings give the kernel's answers.
//!
//! The conversion is one loop over the nodes, with no recursion: a node's
//! children come before it, so each term is made from terms already made.

use std::rc::Rc;

use bendtt_check::types::{Name, Term, Tm};

use crate::group::{Group, Key, Kind};
use crate::hex;

/// The name that stands for a key: `k` followed by the 64 lowercase hex
/// digits of the key. It is a valid BendTT name, so the text view
/// ([`crate::show`]) can be read back by Bend's parser.
pub fn key_name(key: &Key) -> String {
    let mut s = String::with_capacity(65);
    s.push('k');
    s.push_str(&hex(key));
    s
}

/// The string that stands for a label. A label whose bytes are valid
/// UTF-8 and do not start with the byte 0x00 stands for itself; any other
/// label stands for the byte 0x00 followed by the hex digits of its bytes.
/// Different labels give different strings.
pub fn label_name(bytes: &[u8]) -> Name {
    match std::str::from_utf8(bytes) {
        Ok(s) if !s.starts_with('\u{0}') => Rc::from(s),
        _ => {
            let mut s = String::with_capacity(1 + 2 * bytes.len());
            s.push('\u{0}');
            s.push_str(&hex(bytes));
            Rc::from(s.as_str())
        }
    }
}

fn take(built: &mut [Option<Tm>], i: usize) -> Tm {
    built[i].take().expect("each node is the child of one node, and comes after it")
}

/// The type and the body of each member of `group`, as kernel terms, in
/// position order. `names[q]` is the name of member `q`.
pub fn member_terms(group: &Group, names: &[Name]) -> Vec<(Tm, Tm)> {
    let nodes = group.nodes();
    let mut built: Vec<Option<Tm>> = vec![None; nodes.len()];
    for (i, n) in nodes.iter().enumerate() {
        let c = n.children();
        let t = match &n.kind {
            Kind::Var(v) => Term::Var(u64::from(*v)),
            Kind::Key(k) => Term::Ref(Rc::from(key_name(k).as_str())),
            Kind::Member(q) => Term::Ref(names[*q as usize].clone()),
            Kind::Ann => {
                let x = take(&mut built, c[0]);
                Term::Ann(x, take(&mut built, c[1]))
            }
            Kind::Let(q) => {
                let v = take(&mut built, c[0]);
                Term::Let(*q, v, take(&mut built, c[1]))
            }
            Kind::Typ => Term::Typ(take(&mut built, c[0])),
            Kind::Min => {
                let a = take(&mut built, c[0]);
                Term::Min(a, take(&mut built, c[1]))
            }
            Kind::All(q) => {
                let a = take(&mut built, c[0]);
                Term::All(*q, a, take(&mut built, c[1]))
            }
            Kind::Lam(q) => Term::Lam(*q, take(&mut built, c[0])),
            Kind::App(q) => {
                let f = take(&mut built, c[0]);
                Term::App(*q, f, take(&mut built, c[1]))
            }
            Kind::Sig(q) => {
                let a = take(&mut built, c[0]);
                Term::Sig(*q, a, take(&mut built, c[1]))
            }
            Kind::Tup(q) => {
                let a = take(&mut built, c[0]);
                Term::Tup(*q, a, take(&mut built, c[1]))
            }
            Kind::Prj => Term::Prj(take(&mut built, c[0])),
            Kind::Enu(ls) => {
                let ks: Vec<Name> = ls.iter().map(|r| label_name(group.label(r))).collect();
                Term::Enu(ks.into())
            }
            Kind::Lab(r) => Term::Lab(label_name(group.label(r))),
            Kind::Mat(r) => {
                let h = take(&mut built, c[0]);
                let m = take(&mut built, c[1]);
                Term::Mat(label_name(group.label(r)), h, m)
            }
            Kind::Efq => Term::Efq,
            Kind::Eql => {
                let a = take(&mut built, c[0]);
                let b = take(&mut built, c[1]);
                Term::Eql(a, b, take(&mut built, c[2]))
            }
            Kind::Rfl => Term::Rfl,
            Kind::Rwt => {
                let e = take(&mut built, c[0]);
                let p = take(&mut built, c[1]);
                Term::Rwt(e, p, take(&mut built, c[2]))
            }
        };
        built[i] = Some(Rc::new(t));
    }
    group.members().iter().map(|m| (take(&mut built, m.type_root), take(&mut built, m.body_root))).collect()
}

/// The names of the members of `group`, in position order: the name of
/// each member's key.
pub fn member_names(group: &Group) -> Vec<Name> {
    group.keys().iter().map(|k| Rc::from(key_name(k).as_str())).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn label_strings_are_one_to_one() {
        assert_eq!(&*label_name(b"Q2"), "Q2");
        assert_eq!(&*label_name(b"()"), "()");
        assert_eq!(&*label_name(b""), "");
        assert_eq!(&*label_name(&[0xff]), "\u{0}ff");
        assert_eq!(&*label_name(&[0x00, 0x41]), "\u{0}0041");
        // A label whose text is the marked form of another stays apart.
        assert_ne!(label_name("\u{0}ff".as_bytes()), label_name(&[0xff]));
    }

    #[test]
    fn key_names() {
        let k = [0xabu8; 32];
        let n = key_name(&k);
        assert_eq!(n.len(), 65);
        assert!(n.starts_with("kabab"));
    }
}
