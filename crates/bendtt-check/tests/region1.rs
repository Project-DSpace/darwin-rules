//! Unit tests of the first region of the port (bendtt.lean:67-855): types,
//! quantities, renaming, substitution, environment and context, printing
//! and the parser, and the meter's two counts. Generic texts only.
//!
//! Where a test gives the Lean kernel's own answer, it was taken from the
//! Bend 2.0.39 kernel binary (FACTS.md, fact 5).

use std::rc::Rc;

use bendtt_check::env::{book_get, book_index, book_of, ctx_sub, ctx_zeta, env_sub, guard_bind, guard_next};
use bendtt_check::fuel::{FUEL, NATIVE_STACK_BYTES};
use bendtt_check::list::List;
use bendtt_check::meter::Meter;
use bendtt_check::parse::{
    book_parse, char_is_alphanum, char_is_name, char_is_whitespace, parse_next, string_from_utf8,
};
use bendtt_check::quan::{quan_allows, quan_fld, quan_lin, quan_live, term_kindof, term_qmin};
use bendtt_check::ren::{term_arg, term_binds, term_ren, term_spine, term_takes, term_unspine};
use bendtt_check::show::term_show;
use bendtt_check::subst::{term_inst, term_sub};
use bendtt_check::types::{Book, Ctx, Def, Env, Fail, Guard, Quan, Ren, Subst, Term, Tm, term_eq};

fn parse(s: &[u8]) -> Result<Book, Fail> {
    let mut m = Meter::new();
    book_parse(&mut m, s)
}

fn msg(s: &[u8]) -> String {
    match parse(s) {
        Err(Fail::Msg(e)) => e,
        Ok(_) => panic!("parsed"),
    }
}

/// Parses `k : T = *1` and returns T, printed at depth 0.
fn show_type(text: &str) -> String {
    let src = format!("K : {text} = *1\n");
    let bk = parse(src.as_bytes()).unwrap_or_else(|e| panic!("{text}: {e:?}"));
    let mut m = Meter::new();
    term_show(&mut m, &bk.defs[0].ty, 0).unwrap()
}

fn show(t: &Tm, d: u64) -> String {
    term_show(&mut Meter::new(), t, d).unwrap()
}

fn mk(t: Term) -> Tm {
    Rc::new(t)
}

fn name(s: &str) -> Rc<str> {
    Rc::from(s)
}

// ---- FACTS.md: the Lean 4.34.0 character tests and UTF-8 ----

#[test]
fn whitespace_is_the_four_lean_bytes() {
    let got: Vec<u8> = (0..=255u8).filter(|&c| char_is_whitespace(c)).collect();
    assert_eq!(got, vec![9, 10, 13, 32]);
}

#[test]
fn alphanum_is_ascii_letters_and_digits() {
    let got: Vec<u8> = (0..=255u8).filter(|&c| char_is_alphanum(c)).collect();
    let want: Vec<u8> = (48..=57).chain(65..=90).chain(97..=122).collect();
    assert_eq!(got, want);
}

#[test]
fn name_bytes_are_the_kernel_name_bytes() {
    // The bytes the Lean kernel accepted in 'A' <byte> 'B : *1 = *1'.
    let got: Vec<u8> = (0..=255u8).filter(|&c| char_is_name(c)).collect();
    let mut want: Vec<u8> = vec![46];
    want.extend(48..=57);
    want.extend(65..=90);
    want.push(95);
    want.extend(97..=122);
    assert_eq!(got, want);
}

#[test]
fn utf8_validity_agrees_with_lean_from_utf8() {
    // (bytes, Lean 4.34.0 `String.fromUTF8?` is some), from probe.lean.
    let cases: &[(&[u8], bool)] = &[
        (&[], true),
        (&[0x41], true),
        (&[0x00], true),
        (&[0x80], false),
        (&[0xFF], false),
        (&[0xC2], false),
        (&[0xC2, 0xA0], true),
        (&[0xC0, 0x80], false),
        (&[0xC1, 0xBF], false),
        (&[0xE0, 0x80, 0x80], false),
        (&[0xE0, 0x9F, 0xBF], false),
        (&[0xE0, 0xA0, 0x80], true),
        (&[0xED, 0xA0, 0x80], false),
        (&[0xED, 0xBF, 0xBF], false),
        (&[0xED, 0x9F, 0xBF], true),
        (&[0xEE, 0x80, 0x80], true),
        (&[0xF0, 0x80, 0x80, 0x80], false),
        (&[0xF0, 0x8F, 0xBF, 0xBF], false),
        (&[0xF0, 0x90, 0x80, 0x80], true),
        (&[0xF4, 0x8F, 0xBF, 0xBF], true),
        (&[0xF4, 0x90, 0x80, 0x80], false),
        (&[0xF5, 0x80, 0x80, 0x80], false),
        (&[0xF8, 0x88, 0x80, 0x80, 0x80], false),
        (&[0xE2, 0x88], false),
        (&[0xF0, 0x9F, 0x98], false),
        (&[0xE2, 0x88, 0x80], true),
        (&[0xEF, 0xBB, 0xBF], true),
        (&[0xC2, 0x41], false),
    ];
    for (bytes, lean) in cases {
        assert_eq!(string_from_utf8(bytes).is_some(), *lean, "{bytes:02X?}");
    }
}

#[test]
fn parse_next_skips_continuation_bytes() {
    let b = "aλ∀😀b".as_bytes();
    assert_eq!(parse_next(b, 0), 1);
    assert_eq!(parse_next(b, 1), 3);
    assert_eq!(parse_next(b, 3), 6);
    assert_eq!(parse_next(b, 6), 10);
    assert_eq!(parse_next(b, 10), 11);
}

// ---- The parser against the Lean kernel's answers (FACTS.md, fact 5) ----

#[test]
fn texts_the_kernel_accepts_parse() {
    assert_eq!(parse(b"A : *1 = *1\n").unwrap().defs.len(), 1);
    assert_eq!(parse(b"").unwrap().defs.len(), 0);
    assert_eq!(parse(b"A : *1 = *1 # a final comment with no line feed").unwrap().defs.len(), 1);
}

#[test]
fn truncated_text() {
    assert_eq!(msg(b"A : *1 = "), "parse error: expected a name at ''");
}

#[test]
fn byte_order_mark_is_not_a_space() {
    assert_eq!(msg(b"\xEF\xBB\xBFA : *1 = *1\n"), "parse error: expected a name at '\u{FEFF}A : *1 = *1\n'");
}

#[test]
fn separators_the_kernel_accepts() {
    // 'A :' <byte> '*1 = *1': the kernel accepted exactly 9 10 13 32.
    for b in 0u8..128 {
        let mut s = b"A :".to_vec();
        s.push(b);
        s.extend_from_slice(b"*1 = *1\n");
        assert_eq!(parse(&s).is_ok(), [9, 10, 13, 32].contains(&b), "byte {b}");
    }
}

#[test]
fn multibyte_separators_fail_as_in_lean() {
    for (sep, shown) in [
        ("\u{A0}", "\u{A0}"),
        ("\u{85}", "\u{85}"),
        ("\u{2028}", "\u{2028}"),
        ("\u{3000}", "\u{3000}"),
        ("\u{2000}", "\u{2000}"),
    ] {
        let s = format!("A :{sep}*1 = *1\n");
        assert_eq!(msg(s.as_bytes()), format!("parse error: expected a name at '{shown}*1 = *1\n'"));
    }
}

#[test]
fn name_bytes_the_kernel_accepts() {
    // 'A' <byte> 'B : *1 = *1': the kernel accepted the bytes of char_is_name.
    for b in 0u8..128 {
        let mut s = vec![b'A', b];
        s.extend_from_slice(b"B : *1 = *1\n");
        assert_eq!(parse(&s).is_ok(), char_is_name(b), "byte {b}");
    }
    for c in ["é", "λ", "ª"] {
        let s = format!("A{c}B : *1 = *1\n");
        assert_eq!(msg(s.as_bytes()), format!("parse error: expected ':' at '{c}B : *1 = *1\n'"));
    }
}

#[test]
fn a_def_may_be_named_opaque() {
    let bk = parse(b"opaque : *1 = *1\n").unwrap();
    assert_eq!(&*bk.defs[0].k, "opaque");
    assert!(!bk.defs[0].o);
    let bk = parse(b"opaque A : *1 = *1\nopaque\n:*1=*1").unwrap();
    assert_eq!(&*bk.defs[0].k, "A");
    assert!(bk.defs[0].o);
    assert_eq!(&*bk.defs[1].k, "opaque");
    assert!(!bk.defs[1].o);
}

#[test]
fn a_free_name_is_a_ref_and_a_bound_one_a_var() {
    let bk = parse(b"A : *1 = x3\nB : *1 = \xCE\xBBx3 => x3\n").unwrap();
    assert!(matches!(&*bk.defs[0].v, Term::Ref(k) if &**k == "x3"));
    match &*bk.defs[1].v {
        Term::Lam(Quan::Q1, f) => assert!(matches!(&**f, Term::Var(0))),
        t => panic!("{t:?}"),
    }
}

#[test]
fn first_copy_of_a_name_wins() {
    let bk = parse(b"A : *1 = *1\nB : *1 = *1\nA : *2 = *2\n").unwrap();
    assert_eq!(bk.defs.len(), 3);
    assert_eq!(book_index(&bk, "A"), Some(0));
    assert_eq!(book_index(&bk, "B"), Some(1));
    assert_eq!(show(&book_get(&bk, "A").unwrap().ty, 0), "*1");
    assert_eq!(book_index(&bk, "C"), None);
    assert!(book_get(&bk, "C").is_none());
}

#[test]
fn parse_errors() {
    assert_eq!(msg(b"A : (+a) = *1"), "parse error: expected a pair after a quantity mark at ') = *1'");
    assert_eq!(msg(b"A : (a, -b) = *1"), "parse error: expected a pair after a quantity mark at ') = *1'");
    assert_eq!(msg(b"A : <X, X> = *1"), "parse error: expected a fresh label at '> = *1'");
    assert_eq!(msg(b"A : *3 = *1"), "parse error: expected '1' at '3 = *1'");
    assert_eq!(msg(b"A *1 = *1"), "parse error: expected ':' at '*1 = *1'");
    assert_eq!(msg(b"A : {a} = *1"), "parse error: expected ':' at '} = *1'");
    assert_eq!(msg(b"A : \xCE\xBB{.K: a} = *1"), "parse error: expected ';' at '} = *1'");
    // the window is 30 characters, counted by Parse.next
    let text = format!("A : {}", "λ".repeat(41));
    assert_eq!(msg(text.as_bytes()), format!("parse error: expected a name at '{}'", "λ".repeat(30)));
}

// ---- Term.show, on parsed terms ----

#[test]
fn show_prints_as_lean_writes() {
    assert_eq!(show_type("∀ x : *1 -> ∀ - y : x -> x"), "∀x0 : *1 -> ∀-x1 : x0 -> x0");
    assert_eq!(show_type("Σ+ x : *2 -> x"), "Σ+x0 : *2 -> x0");
    assert_eq!(show_type("λ{.Z: (); λ{}}"), "λ{.Z: (); λ{}}");
    assert_eq!(show_type("λ{(): .A; λ{}}"), "λ{(): .A; λ{}}");
    assert_eq!(show_type("<A, B, ()>"), "<A, B, ()>");
    assert_eq!(show_type("<A B,>"), "<A, B>");
    assert_eq!(show_type("<>"), "<>");
    assert_eq!(show_type("(+a, b)"), "(+a, b)");
    assert_eq!(show_type("(a, b, c)"), "(a, (b, c))");
    assert_eq!(show_type("(a, -b, c)"), "(a, (-b, c))");
    assert_eq!(show_type("(f -x +y z)"), "(((f -x) +y) z)");
    assert_eq!(show_type("{a == b : T}"), "{a == b : T}");
    assert_eq!(show_type("{==}"), "{==}");
    assert_eq!(show_type("{a : T}"), "{a : T}");
    assert_eq!(show_type("*(.Q0)"), "*(.Q0)");
    assert_eq!(show_type("*(.Q1)"), "*1");
    assert_eq!(show_type("*2"), "*2");
    assert_eq!(show_type("(a <&> b)"), "(a <&> b)");
    assert_eq!(show_type("!+v = a; v"), "!+x0 = a; x0");
    assert_eq!(show_type("!-v = a; (v v)"), "!-x0 = a; (x0 x0)");
    assert_eq!(show_type("% e : x, h => (x h); f"), "%e : x0, x1 => (x0 x1); f");
    assert_eq!(show_type("λ{(,): λa => a}"), "λ{(,): λx0 => x0}");
    assert_eq!(show_type("λ-a => λ+b => (a b)"), "λ-x0 => λ+x1 => (x0 x1)");
    assert_eq!(show_type(".K"), ".K");
    assert_eq!(show_type("()"), "()");
    assert_eq!(show_type("# a comment\n  x3"), "x3");
}

#[test]
fn show_of_a_free_variable_stops_at_zero() {
    // Lean's `d - i - 1` on Nat stops at zero.
    assert_eq!(show(&mk(Term::Var(5)), 0), "x0");
    assert_eq!(show(&mk(Term::Var(5)), 3), "x0");
    assert_eq!(show(&mk(Term::Var(0)), 3), "x2");
}

// ---- Quan ----

#[test]
fn quantities() {
    use Quan::*;
    assert_eq!([Q0, Q1, Q2].map(quan_live), [false, true, true]);
    assert_eq!([Q0, Q1, Q2].map(quan_lin), [Q0, Q1, Q1]);
    assert_eq!(quan_fld(Q0, Q2), Q0);
    assert_eq!(quan_fld(Q1, Q0), Q0);
    assert_eq!(quan_fld(Q1, Q2), Q2);
    assert_eq!(quan_fld(Q2, Q0), Q2);
    assert!(quan_allows(Q0, 0) && !quan_allows(Q0, 1));
    assert!(quan_allows(Q1, 1) && !quan_allows(Q1, 2));
    assert!(quan_allows(Q2, 7));
    let m = &mut Meter::new();
    let k = mk(Term::Ref(name("K")));
    assert_eq!(show(&term_kindof(m, Q0, &k).unwrap(), 0), "*1");
    assert_eq!(show(&term_kindof(m, Q1, &k).unwrap(), 0), "K");
    assert_eq!(show(&term_kindof(m, Q2, &k).unwrap(), 0), "*2");
    assert_eq!(FUEL, 400_000_000);
}

#[test]
fn qmin_follows_the_arm_order() {
    let m = &mut Meter::new();
    let lab = |k: &str| mk(Term::Lab(name(k)));
    let r = mk(Term::Ref(name("r")));
    let cases = [
        (lab("Q2"), r.clone(), "r"),
        (r.clone(), lab("Q2"), "r"),
        (lab("Q2"), lab("Q0"), ".Q0"),
        (lab("Q0"), lab("Q2"), ".Q0"),
        (lab("Q0"), r.clone(), ".Q0"),
        (r.clone(), lab("Q0"), ".Q0"),
        (lab("Q1"), lab("Q1"), ".Q1"),
        (lab("Q1"), r.clone(), "(.Q1 <&> r)"),
        (r.clone(), r.clone(), "(r <&> r)"),
    ];
    for (a, b, want) in cases {
        assert_eq!(show(&term_qmin(m, &a, &b).unwrap(), 0), want);
    }
}

// ---- Ren, spines and substitution ----

#[test]
fn renaming() {
    let m = &mut Meter::new();
    let t = mk(Term::Lam(Quan::Q1, mk(Term::App(Quan::Q1, mk(Term::Var(0)), mk(Term::Var(3))))));
    let r = term_ren(m, &Ren::Succ, &t).unwrap();
    assert_eq!(show(&r, 9), "λx9 => (x9 x5)");
    let r = term_ren(m, &Ren::Add(4), &t).unwrap();
    assert_eq!(show(&r, 9), "λx9 => (x9 x2)");
    // Ren.pick 2 under one binder: Var 3 is variable 2 outside, so it moves to 0 (then 1 inside).
    let r = term_ren(m, &Ren::Pick(2), &t).unwrap();
    assert_eq!(show(&r, 9), "λx9 => (x9 x8)");
    let r = term_ren(m, &Ren::Pick(0), &mk(Term::Var(1))).unwrap();
    assert!(matches!(&*r, Term::Var(2)));
    // a Rwt motive is under two binders
    let rw = mk(Term::Rwt(mk(Term::Var(0)), mk(Term::Var(2)), mk(Term::Var(0))));
    let r = term_ren(m, &Ren::Succ, &rw).unwrap();
    match &*r {
        Term::Rwt(e, p, f) => {
            assert!(matches!(&**e, Term::Var(1)));
            assert!(matches!(&**p, Term::Var(3)));
            assert!(matches!(&**f, Term::Var(1)));
        }
        t => panic!("{t:?}"),
    }
}

#[test]
fn spines() {
    let m = &mut Meter::new();
    let f = mk(Term::Ref(name("f")));
    let t = parse("K : (f -a +b c) = *1".as_bytes()).unwrap().defs[0].ty.clone();
    let (h, xs) = term_unspine(m, &t, &List::nil()).unwrap();
    assert!(matches!(&*h, Term::Ref(k) if &**k == "f"));
    let qs: Vec<Quan> = xs.iter().map(|a| a.0).collect();
    assert_eq!(qs, vec![Quan::Q0, Quan::Q2, Quan::Q1]);
    let back = term_spine(m, &f, &xs).unwrap();
    assert!(term_eq(m, &back, &t).unwrap());
    assert!(term_takes(&mk(Term::Efq)) && !term_takes(&f));
    assert!(term_binds(&mk(Term::Lam(Quan::Q1, f.clone()))) && !term_binds(&mk(Term::Prj(f.clone()))));
    let lam = mk(Term::Lam(Quan::Q1, mk(Term::Var(0))));
    assert_eq!(show(&term_arg(m, &lam, &f).unwrap(), 0), "{λx0 => x0 : f}");
    assert_eq!(show(&term_arg(m, &f, &f).unwrap(), 0), "f");
}

#[test]
fn substitution() {
    let m = &mut Meter::new();
    // λ => (x0 x1)[0 := c] is λ => (x0 c)
    let f = mk(Term::Lam(Quan::Q1, mk(Term::App(Quan::Q1, mk(Term::Var(0)), mk(Term::Var(1))))));
    let c = mk(Term::Ref(name("c")));
    assert_eq!(show(&term_inst(m, &f, &c).unwrap(), 0), "λx0 => (x0 c)");
    // an open value is shifted under the binder: λ => x1, [0 := x0] is λ => x1
    let g = mk(Term::Lam(Quan::Q1, mk(Term::Var(1))));
    let r = term_inst(m, &g, &mk(Term::Var(0))).unwrap();
    match &*r {
        Term::Lam(_, b) => assert!(matches!(&**b, Term::Var(1))),
        t => panic!("{t:?}"),
    }
    // variables above the substituted one go down by one
    assert!(matches!(&*term_inst(m, &mk(Term::Var(3)), &c).unwrap(), Term::Var(2)));
    // Subst.tup
    let r = term_sub(m, &Subst::Tup(Quan::Q2), &mk(Term::Var(0))).unwrap();
    assert_eq!(show(&r, 2), "(+x0, x1)");
    assert!(matches!(&*term_sub(m, &Subst::Tup(Quan::Q1), &mk(Term::Var(3))).unwrap(), Term::Var(4)));
    // Rwt's motive is substituted under two binders
    let rw = mk(Term::Rwt(mk(Term::Var(0)), mk(Term::Var(2)), mk(Term::Var(0))));
    let r = term_inst(m, &rw, &c).unwrap();
    assert_eq!(show(&r, 0), "%c : x0, x1 => c; c");
}

#[test]
fn environments_and_contexts() {
    let m = &mut Meter::new();
    let a = mk(Term::Ref(name("a")));
    let b = mk(Term::Ref(name("b")));
    let tail: Env = List::cons(m, b.clone(), &List::nil()).unwrap();
    let e: Env = List::cons(m, a.clone(), &tail).unwrap();
    assert_eq!(show(&env_sub(m, &e, 0).unwrap(), 0), "a");
    assert_eq!(show(&env_sub(m, &e, 1).unwrap(), 0), "b");
    assert!(matches!(&*env_sub(m, &e, 2).unwrap(), Term::Var(0)));
    assert!(matches!(&*env_sub(m, &e, 5).unwrap(), Term::Var(3)));
    assert!(matches!(&*term_sub(m, &Subst::Env(e.clone()), &mk(Term::Var(4))).unwrap(), Term::Var(2)));

    let t = mk(Term::Typ(mk(Term::Lab(name("Q1")))));
    let lets: Ctx = List::cons(m, (t.clone(), Some(a.clone())), &List::nil()).unwrap();
    assert_eq!(show(&ctx_sub(m, &lets, 0).unwrap(), 0), "a");
    assert!(matches!(&*ctx_sub(m, &lets, 1).unwrap(), Term::Var(1)));
    assert_eq!(show(&ctx_zeta(m, &lets, &mk(Term::Var(0))).unwrap(), 0), "a");
    // a let value that refers to an outer let is substituted through it
    let inner: Ctx = List::cons(m, (t.clone(), Some(mk(Term::Var(0)))), &lets).unwrap();
    assert_eq!(show(&ctx_sub(m, &inner, 0).unwrap(), 0), "a");
    // a context without lets leaves the term as it is
    let none: Ctx = List::cons(m, (t.clone(), None), &List::nil()).unwrap();
    let v = mk(Term::Var(0));
    assert!(Rc::ptr_eq(&ctx_zeta(m, &none, &v).unwrap(), &v));
    assert!(matches!(&*ctx_sub(m, &none, 0).unwrap(), Term::Var(0)));
}

#[test]
fn guards() {
    let m = &mut Meter::new();
    let bk = book_of(m, Vec::<Def>::new()).unwrap();
    let g = Guard { book: &bk, self_: 0, cols: Rc::new(vec![]), tags: List::nil(), hits: List::nil() };
    let (p, g1, ps) = guard_next(m, &g, &List::nil(), true).unwrap();
    assert_eq!(p.as_ref().map(|t| t.0), Some(0));
    assert_eq!(*g1.cols, vec![true]);
    assert!(ps.is_empty());
    let (p, g2, _) = guard_next(m, &g1, &List::nil(), false).unwrap();
    assert_eq!(p.as_ref().map(|t| t.0), Some(1));
    assert_eq!(*g2.cols, vec![true, false]);
    let pending = List::cons(m, Some((7, List::nil())), &List::nil()).unwrap();
    let (p, g3, ps) = guard_next(m, &g2, &pending, true).unwrap();
    assert_eq!(p.as_ref().map(|t| t.0), Some(7));
    assert_eq!(*g3.cols, vec![true, false]);
    assert!(ps.is_empty());
    let g4 = guard_bind(m, &g3, None).unwrap();
    assert_eq!(g4.tags.len(), 1);
    assert_eq!(g3.tags.len(), 0);
}

#[test]
fn structural_equality() {
    let m = &mut Meter::new();
    let a = parse(b"K : \xE2\x88\x80x : <A, B> -> (x, .A) = *1").unwrap().defs[0].ty.clone();
    let b = parse(b"K : \xE2\x88\x80y : <A,B> -> (y, .A) = *1").unwrap().defs[0].ty.clone();
    let c = parse(b"K : \xE2\x88\x80y : <B, A> -> (y, .A) = *1").unwrap().defs[0].ty.clone();
    assert!(term_eq(m, &a, &b).unwrap());
    assert!(!term_eq(m, &a, &c).unwrap());
}

// ---- The meter's two counts ----

fn nested_lambdas(n: usize) -> Vec<u8> {
    let mut s = b"A : *1 = ".to_vec();
    for _ in 0..n {
        s.extend_from_slice("λa => ".as_bytes());
    }
    s.extend_from_slice(b"a\n");
    s
}

#[test]
fn the_meter_counts_and_refuses_nothing() {
    let mut m = Meter::new();
    assert!(book_parse(&mut m, &nested_lambdas(30)).is_ok());
    assert_eq!(m.depth(), 0);
    assert!(m.peak_depth() >= 30, "peak {}", m.peak_depth());
    assert!(m.allocated() > 30, "allocated {}", m.allocated());
}

#[test]
fn deep_terms_on_the_native_stack() {
    // On the Lean binary's stack size, a deep book is parsed, renamed,
    // substituted, compared and printed, with no limit on its depth.
    let h = std::thread::Builder::new()
        .stack_size(NATIVE_STACK_BYTES)
        .spawn(|| {
            let n = 250_000;
            let bk = parse(&nested_lambdas(n)).unwrap();
            let v = bk.defs[0].v.clone();
            let m = &mut Meter::new();
            let r = term_ren(m, &Ren::Succ, &v).unwrap();
            let s = term_inst(m, &v, &mk(Term::Efq)).unwrap();
            assert!(term_eq(m, &r, &v).unwrap());
            assert!(term_eq(m, &s, &v).unwrap());
            assert!(m.peak_depth() > n as u64);
            // Term.show copies each level's string, as Lean's does, so it
            // is printed on a smaller term.
            let small = parse(&nested_lambdas(2000)).unwrap().defs[0].v.clone();
            let text = term_show(m, &small, 0).unwrap();
            assert!(text.starts_with("λx0 => λx1 => "));
            assert!(text.ends_with("λx1999 => x1999"));
        })
        .unwrap();
    h.join().unwrap();
}

#[test]
fn deep_terms_and_long_lists_drop_without_recursion() {
    // On the test thread's ordinary stack: a recursive drop of these would
    // overflow it.
    let mut t = mk(Term::Efq);
    for _ in 0..2_000_000 {
        t = mk(Term::Lam(Quan::Q1, t));
    }
    drop(t);
    let m = &mut Meter::new();
    let mut l: List<Tm> = List::nil();
    let e = mk(Term::Efq);
    for _ in 0..2_000_000 {
        l = List::cons(m, e.clone(), &l).unwrap();
    }
    assert_eq!(l.len(), 2_000_000);
    drop(l);
    // a shared tail survives the drop of a longer list
    let base = List::cons(m, e.clone(), &List::nil()).unwrap();
    let longer = List::cons(m, e.clone(), &base).unwrap();
    drop(longer);
    assert_eq!(base.len(), 1);
}
