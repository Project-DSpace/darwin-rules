//! A text view of groups, in BendTT syntax.
//!
//! Each member is one line, `<name> : <type> = <body>`, with `opaque`
//! before the name when the member has the opaque flag. The name of a
//! member is the name of its key ([`crate::term::key_name`]), and a
//! reference by key or to a member prints that name. A line `# group ...`
//! (a BendTT comment) comes before the members of each group. Bound
//! variables are named `x0`, `x1`, ... by their depth, as the kernel prints
//! them (bendtt.lean:508-575). So the view of every group of a form, in
//! order, is BendTT text that Bend's parser reads back to the same
//! definitions.
//!
//! The format can hold what BendTT text cannot express (FORMAT.md section
//! 3). The view marks these cases with `$`, which is not part of BendTT's
//! syntax, so Bend's parser refuses a view that holds one:
//!
//! - a label that is not `()` and is not a non-empty string of the bytes of
//!   a BendTT name (letters, digits, `_` and `.`) is shown as `$[` followed
//!   by the hex digits of its bytes and `]`; for example the empty label is
//!   `$[]`;
//! - a label that an `Enu` node holds a second time is shown in the same
//!   way;
//! - a variable whose index is not less than the number of binders above it
//!   is shown as `$free[n]`, where `n` is the index minus that number.
//!
//! The view is made with a loop and an explicit stack, so a term of any
//! depth can be shown.

use bendtt_check::Quan;
use bendtt_check::parse::char_is_name;

use crate::group::{Group, Kind};
use crate::hex;
use crate::term::key_name;

/// The text view of one group.
pub fn show(group: &Group) -> String {
    let names: Vec<String> = group.keys().iter().map(key_name).collect();
    let mut out = String::new();
    out.push_str("# group ");
    out.push_str(&hex(&group.hash()));
    out.push_str(&format!(", {} member{}\n", group.len(), if group.len() == 1 { "" } else { "s" }));
    for (p, m) in group.members().iter().enumerate() {
        if m.opaque {
            out.push_str("opaque ");
        }
        out.push_str(&names[p]);
        out.push_str(" : ");
        term_text(group, &names, m.type_root, &mut out);
        out.push_str(" = ");
        term_text(group, &names, m.body_root, &mut out);
        out.push('\n');
    }
    out
}

/// The text view of several groups, in order, for example the groups of a
/// form.
pub fn show_all(groups: &[Group]) -> String {
    let mut out = String::new();
    for g in groups {
        out.push_str(&show(g));
    }
    out
}

/// The mark of a quantity before a binder or an argument (bendtt.lean:511-514).
fn mark(q: Quan) -> &'static str {
    match q {
        Quan::Q0 => "-",
        Quan::Q1 => "",
        Quan::Q2 => "+",
    }
}

/// Whether BendTT text can write this label: `()`, or a non-empty string
/// of name bytes.
fn expressible(label: &[u8]) -> bool {
    label == b"()" || (!label.is_empty() && label.iter().all(|&b| char_is_name(b)))
}

fn marked(label: &[u8]) -> String {
    format!("$[{}]", hex(label))
}

/// A label as the label of an `Enu`, or marked.
fn enum_label(label: &[u8], seen: &[&[u8]]) -> String {
    if expressible(label) && !seen.contains(&label) {
        String::from_utf8_lossy(label).into_owned()
    } else {
        marked(label)
    }
}

/// A label as BendTT writes it in `Lab` and `Mat`: `()`, or `.` and the
/// label, or marked.
fn key_label(label: &[u8]) -> String {
    if label == b"()" {
        String::from("()")
    } else if expressible(label) {
        format!(".{}", String::from_utf8_lossy(label))
    } else {
        marked(label)
    }
}

/// One piece of the text still to write.
enum Piece {
    /// The term whose root is this node, under this many binders.
    Node(usize, u64),
    Text(&'static str),
    Owned(String),
}

fn var_name(d: u64) -> String {
    format!("x{d}")
}

/// Writes the term whose root is node `root` at the end of `out`.
fn term_text(g: &Group, names: &[String], root: usize, out: &mut String) {
    use Piece::{Node, Owned, Text};
    let mut work: Vec<Piece> = vec![Node(root, 0)];
    while let Some(piece) = work.pop() {
        let (i, d) = match piece {
            Text(s) => {
                out.push_str(s);
                continue;
            }
            Owned(s) => {
                out.push_str(&s);
                continue;
            }
            Node(i, d) => (i, d),
        };
        let n = g.node(i);
        let c = n.children();
        let seq: Vec<Piece> = match &n.kind {
            Kind::Var(v) => {
                let v = u64::from(*v);
                if v < d { vec![Owned(var_name(d - v - 1))] } else { vec![Owned(format!("$free[{}]", v - d))] }
            }
            Kind::Key(k) => vec![Owned(key_name(k))],
            Kind::Member(q) => vec![Owned(names[*q as usize].clone())],
            Kind::Ann => vec![Text("{"), Node(c[0], d), Text(" : "), Node(c[1], d), Text("}")],
            Kind::Let(q) => {
                vec![Owned(format!("!{}{} = ", mark(*q), var_name(d))), Node(c[0], d), Text("; "), Node(c[1], d + 1)]
            }
            Kind::Typ => {
                let star = match &g.node(c[0]).kind {
                    Kind::Lab(r) if g.label(r) == b"Q1" => Some("*1"),
                    Kind::Lab(r) if g.label(r) == b"Q2" => Some("*2"),
                    _ => None,
                };
                match star {
                    Some(s) => vec![Text(s)],
                    None => vec![Text("*("), Node(c[0], d), Text(")")],
                }
            }
            Kind::Min => vec![Text("("), Node(c[0], d), Text(" <&> "), Node(c[1], d), Text(")")],
            Kind::All(q) => {
                vec![Owned(format!("∀{}{} : ", mark(*q), var_name(d))), Node(c[0], d), Text(" -> "), Node(c[1], d + 1)]
            }
            Kind::Lam(q) => vec![Owned(format!("λ{}{} => ", mark(*q), var_name(d))), Node(c[0], d + 1)],
            Kind::App(q) => vec![Text("("), Node(c[0], d), Owned(format!(" {}", mark(*q))), Node(c[1], d), Text(")")],
            Kind::Sig(q) => {
                vec![Owned(format!("Σ{}{} : ", mark(*q), var_name(d))), Node(c[0], d), Text(" -> "), Node(c[1], d + 1)]
            }
            Kind::Tup(q) => vec![Owned(format!("({}", mark(*q))), Node(c[0], d), Text(", "), Node(c[1], d), Text(")")],
            Kind::Prj => vec![Text("λ{(,): "), Node(c[0], d), Text("}")],
            Kind::Enu(ls) => {
                let mut s = String::from("<");
                let mut seen: Vec<&[u8]> = Vec::new();
                for (j, r) in ls.iter().enumerate() {
                    if j > 0 {
                        s.push_str(", ");
                    }
                    let l = g.label(r);
                    s.push_str(&enum_label(l, &seen));
                    seen.push(l);
                }
                s.push('>');
                vec![Owned(s)]
            }
            Kind::Lab(r) => vec![Owned(key_label(g.label(r)))],
            Kind::Mat(r) => vec![
                Owned(format!("λ{{{}: ", key_label(g.label(r)))),
                Node(c[0], d),
                Text("; "),
                Node(c[1], d),
                Text("}"),
            ],
            Kind::Efq => vec![Text("λ{}")],
            Kind::Eql => {
                vec![Text("{"), Node(c[0], d), Text(" == "), Node(c[1], d), Text(" : "), Node(c[2], d), Text("}")]
            }
            Kind::Rfl => vec![Text("{==}")],
            Kind::Rwt => vec![
                Text("%"),
                Node(c[0], d),
                Owned(format!(" : {}, {} => ", var_name(d), var_name(d + 1))),
                Node(c[1], d + 2),
                Text("; "),
                Node(c[2], d),
            ],
        };
        work.extend(seq.into_iter().rev());
    }
}
