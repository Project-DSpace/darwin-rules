//! Unit tests of the third region of the port (bendtt.lean:1031-1483):
//! typing (`Term.infer`, `Term.check`, `Ctx.fit`), the live check
//! (`Term.uses`, `Pat.*`, `Arg.descend`, `Term.called`, `Term.live`,
//! `Term.tree`), the validator (`Def.check`, `Book.check`) and `main`,
//! with the crate's entry points. Generic texts only.
//!
//! Each text in `tests/texts/` has the Lean kernel binary's answer beside
//! it: its standard output in `<name>.lean-out` and its exit code in
//! `<name>.lean-exit`, recorded by `facts/lean-texts.sh`.
//! `run_main` must give the same bytes and code.

use std::fs;
use std::path::PathBuf;

use bendtt_check::list::List;
use bendtt_check::live::term_tree;
use bendtt_check::meter::Meter;
use bendtt_check::run::run_main_with;
use bendtt_check::types::{Guard, Term};
use bendtt_check::typing::term_check;
use bendtt_check::{ParseError, check_book, parse_book, run_main};

fn texts() -> Vec<(String, Vec<u8>, Vec<u8>, i32)> {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests").join("texts");
    let mut out = Vec::new();
    for e in fs::read_dir(&dir).unwrap() {
        let p = e.unwrap().path();
        if p.extension().and_then(|x| x.to_str()) != Some("bendtt") {
            continue;
        }
        let name = p.file_stem().unwrap().to_str().unwrap().to_string();
        let input = fs::read(&p).unwrap();
        let lean_out = fs::read(p.with_extension("lean-out")).unwrap_or_else(|_| panic!("{name}: no .lean-out"));
        let exit =
            fs::read_to_string(p.with_extension("lean-exit")).unwrap_or_else(|_| panic!("{name}: no .lean-exit"));
        out.push((name, input, lean_out, exit.trim().parse().unwrap()));
    }
    out.sort();
    out
}

#[test]
fn run_main_agrees_with_the_lean_binary_on_every_text() {
    let ts = texts();
    assert!(ts.len() >= 40, "only {} texts", ts.len());
    let mut bad = Vec::new();
    for (name, input, lean_out, lean_exit) in &ts {
        let (out, code) = run_main(input);
        if out != *lean_out || code != *lean_exit {
            bad.push(format!(
                "{name}: port {code} {:?}, Lean {lean_exit} {:?}",
                String::from_utf8_lossy(&out),
                String::from_utf8_lossy(lean_out)
            ));
        }
    }
    assert!(bad.is_empty(), "{} of {} differ:\n{}", bad.len(), ts.len(), bad.join("\n"));
}

#[test]
fn interfaces() {
    assert_eq!(parse_book(b"# \xff\nA : *1 = *1\n").err(), Some(ParseError::NotUtf8));
    assert_eq!(
        parse_book(b"A : *1 = ").err(),
        Some(ParseError::Msg(String::from("parse error: expected a name at ''")))
    );
    let bk = parse_book(b"A : *1 = *1\nA : *1 = *1\n").unwrap();
    assert_eq!(check_book(&bk), Err(String::from("In A:\na fresh name")));
    let bk = parse_book("Id : ∀-A : *1 -> ∀x : A -> A = λ-A => λx => x\n".as_bytes()).unwrap();
    assert_eq!(check_book(&bk), Ok(()));
}

#[test]
fn the_meter_counts_and_refuses_nothing() {
    let text = "Id : ∀-A : *1 -> ∀x : A -> A = λ-A => λx => x\n".as_bytes();
    let mut m = Meter::new();
    let (out, code) = run_main_with(&mut m, text);
    assert_eq!((String::from_utf8(out).unwrap().as_str(), code), ("ALL PROOFS CHECK\n", 0));
    assert_eq!(m.depth(), 0);
    assert!(m.peak_depth() > 4, "peak {}", m.peak_depth());
    assert!(m.allocated() > 40, "allocated {}", m.allocated());
    let bk = parse_book(text).unwrap();
    let mut m = Meter::new();
    assert_eq!(bendtt_check::run::check_book_with(&mut m, &bk), Ok(()));
}

/// A def of n curried binders: `∀x1 : <U> -> ... -> <U>`, with the body
/// `λx1 => ... => .U`.
fn curried(n: usize) -> String {
    let mut s = String::from("F : ");
    for i in 0..n {
        s.push_str(&format!("∀-x{i} : <U> -> "));
    }
    s.push_str("<U> = ");
    for i in 0..n {
        s.push_str(&format!("λ-x{i} => "));
    }
    s.push_str(".U\n");
    s
}

#[test]
fn the_self_tail_calls_of_check_and_tree_take_no_depth() {
    // The λ rule of `Term.check` and the λ arm of `Term.tree` and
    // `Term.uses` are jumps in the Lean binary (FACTS.md, fact 7), so a
    // body of 3,000 nested λs checks with fewer than 40 calls in progress.
    let n = 3000;
    let text = curried(n);
    let bk = parse_book(text.as_bytes()).unwrap();
    assert_eq!(check_book(&bk), Ok(()));
    let d = &bk.defs[0];
    let mut m = Meter::new();
    term_check(&mut m, &bk, bendtt_check::fuel::FUEL, &List::nil(), &d.v, &d.ty).unwrap();
    assert!(m.peak_depth() < 40, "peak {}", m.peak_depth());
    let g = Guard { book: &bk, self_: 0, cols: std::rc::Rc::new(Vec::new()), tags: List::nil(), hits: List::nil() };
    let mut m = Meter::new();
    assert!(term_tree(&mut m, &g, &List::nil(), &d.v).unwrap());
    assert!(m.peak_depth() < 40, "peak {}", m.peak_depth());
    // Its type is not a tail chain: `Term.infer` of a ∀ calls
    // `Term.check` of its body, a call to another function, so the type's
    // check counts depth for each binder. It checks, with no limit.
    let t1 = std::rc::Rc::new(Term::Typ(std::rc::Rc::new(Term::Lab(std::rc::Rc::from("Q1")))));
    let mut m = Meter::new();
    let r = term_check(&mut m, &bk, bendtt_check::fuel::FUEL, &List::nil(), &d.ty, &t1);
    assert_eq!(r, Ok(()));
    assert!(m.peak_depth() >= n as u64, "peak {}", m.peak_depth());
}

#[test]
fn out_of_fuel_at_zero() {
    let bk = parse_book(b"A : *1 = *1\n").unwrap();
    let d = &bk.defs[0];
    let mut m = Meter::new();
    let r = term_check(&mut m, &bk, 0, &List::nil(), &d.v, &d.ty);
    assert_eq!(r, Err(bendtt_check::Fail::Msg(String::from("out of fuel"))));
    // `*1 : *1` takes a check, then an infer of `Typ q`, then a check of
    // its label against `Enu QS`: three levels.
    let mut m = Meter::new();
    let r = term_check(&mut m, &bk, 2, &List::nil(), &d.v, &d.ty);
    assert_eq!(r, Err(bendtt_check::Fail::Msg(String::from("out of fuel"))));
    let mut m = Meter::new();
    assert_eq!(term_check(&mut m, &bk, 3, &List::nil(), &d.v, &d.ty), Ok(()));
}
