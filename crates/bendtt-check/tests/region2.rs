//! Unit tests of the second region of the port (bendtt.lean:857-1029):
//! the evaluator (`Term.wnf`, `Term.run`, `Term.fire`, `Term.val`,
//! `Ctx.wnf`) and equality (`Term.parts`, `Term.conv`, `Term.qge`,
//! `Term.fits`). Generic texts only.
//!
//! The expected answers are worked by hand from the Lean text.

use std::rc::Rc;

use bendtt_check::equal::{term_conv, term_fits, term_parts, term_qge};
use bendtt_check::eval::{ctx_wnf, term_fire, term_run, term_val, term_wnf};
use bendtt_check::fuel::FUEL;
use bendtt_check::list::List;
use bendtt_check::meter::Meter;
use bendtt_check::parse::book_parse;
use bendtt_check::show::term_show;
use bendtt_check::types::{Book, Ctx, Quan, Term, Tm};

fn book(s: &str) -> Book {
    let mut m = Meter::new();
    book_parse(&mut m, s.as_bytes()).unwrap_or_else(|e| panic!("{s}: {e:?}"))
}

/// The value of the def named `k`.
fn val_of(bk: &Book, k: &str) -> Tm {
    bk.defs.iter().find(|d| &*d.k == k).unwrap_or_else(|| panic!("no def {k}")).v.clone()
}

fn show(t: &Tm) -> String {
    term_show(&mut Meter::new(), t, 0).unwrap()
}

/// `Ctx.wnf` in the empty context, printed.
fn whnf(bk: &Book, k: &str) -> String {
    let mut m = Meter::new();
    show(&ctx_wnf(&mut m, bk, &List::nil(), &val_of(bk, k)).unwrap())
}

fn mk(t: Term) -> Tm {
    Rc::new(t)
}

fn var(i: u64) -> Tm {
    mk(Term::Var(i))
}

fn lab(k: &str) -> Tm {
    mk(Term::Lab(Rc::from(k)))
}

const LIB: &str = "\
I : *1 = λx => x
K : *1 = λx => λy => x
F : *1 = λ{.A: .X; λ{.B: .Y; λ{}}}
S : *1 = λ{(,): λa => λb => b}
opaque O : *1 = λx => x
";

fn lib(extra: &str) -> Book {
    book(&format!("{LIB}{extra}"))
}

// ---- Term.wnf and Ctx.wnf ----

#[test]
fn wnf_beta_and_unfold() {
    let bk = lib("T : *1 = (I .A)\nU : *1 = (K .A .B)\nV : *1 = I\n");
    assert_eq!(whnf(&bk, "T"), ".A");
    assert_eq!(whnf(&bk, "U"), ".A");
    // A def whose case tree is a λ, with no argument: the walk does not
    // leave the tree (run gives none), so the reference stays.
    assert_eq!(whnf(&bk, "V"), "I");
}

#[test]
fn wnf_opaque_def_stays() {
    let bk = lib("T : *1 = (O .A)\n");
    assert_eq!(whnf(&bk, "T"), "(O .A)");
}

#[test]
fn wnf_label_match_walks_the_case_tree() {
    let bk = lib("T : *1 = (F .A)\nU : *1 = (F .B)\nW : *1 = (F (I .B))\n");
    assert_eq!(whnf(&bk, "T"), ".X");
    assert_eq!(whnf(&bk, "U"), ".Y");
    assert_eq!(whnf(&bk, "W"), ".Y");
}

#[test]
fn wnf_stuck_call_folds_back_to_itself() {
    // The match's argument is an opaque def: the case tree does not take
    // the whole walk, so the call stays as written.
    let bk = lib("T : *1 = (F O)\nU : *1 = (F (O .A))\n");
    assert_eq!(whnf(&bk, "T"), "(F O)");
    assert_eq!(whnf(&bk, "U"), "(F (O .A))");
}

#[test]
fn wnf_pair_match() {
    let bk = lib("T : *1 = (S (.A, .B))\nU : *1 = (S (I (.A, .B)))\n");
    assert_eq!(whnf(&bk, "T"), ".B");
    assert_eq!(whnf(&bk, "U"), ".B");
}

#[test]
fn wnf_let_ann_rwt_min() {
    let bk = lib("L : *1 = !v = .A; (I v)\n\
         N : *1 = {(I .A) : *1}\n\
         R : *1 = % {==} : x, h => x; (I .C)\n\
         Q : *1 = % (I .D) : x, h => x; .C\n\
         M : *1 = ((I .Q2) <&> .Q1)\n\
         P : *1 = (.Q1 <&> (I .Q0))\n");
    assert_eq!(whnf(&bk, "L"), ".A");
    assert_eq!(whnf(&bk, "N"), ".A");
    assert_eq!(whnf(&bk, "R"), ".C");
    // Not `Rfl`: the rewrite stays, with its proof in weak head form.
    assert_eq!(whnf(&bk, "Q"), "%.D : x0, x1 => x0; .C");
    assert_eq!(whnf(&bk, "M"), ".Q1");
    assert_eq!(whnf(&bk, "P"), ".Q0");
}

#[test]
fn wnf_closed_data_let_goes_to_normal_form() {
    // A q=2 let value on a closed term goes to normal form (val) before it
    // is bound; a q=1 one stays lazy.
    let bk = lib("A : *1 = !+v = (I (.A, (I .B))); v\nB : *1 = !v = (I (.A, (I .B))); v\n");
    assert_eq!(whnf(&bk, "A"), "(.A, .B)");
    assert_eq!(whnf(&bk, "B"), "(.A, (I .B))");
}

#[test]
fn wnf_open_context_stays_lazy() {
    // In a non-empty context cl is false, so a q=2 value is not
    // normalised.
    let bk = lib("A : *1 = !+v = (I (.A, (I .B))); v\n");
    let mut m = Meter::new();
    let c: Ctx = List::cons(&mut m, (lab("T"), None), &List::nil()).unwrap();
    let w = ctx_wnf(&mut m, &bk, &c, &val_of(&bk, "A")).unwrap();
    assert_eq!(show(&w), "(.A, (I .B))");
}

#[test]
fn wnf_fuel_is_threaded_and_runs_out() {
    let bk = lib("W : *1 = (λx => (x x) λx => (x x))\nT : *1 = (I .A)\n");
    let w = val_of(&bk, "W");
    let mut m = Meter::new();
    // At 0 the term stands as it is.
    let (t, n) = term_wnf(&mut m, &bk, true, 0, &w, &List::nil()).unwrap();
    assert_eq!((show(&t), n), (show(&w), 0));
    // The self-application never ends: every budget runs out.
    for n0 in [1u64, 2, 3, 10, 1000] {
        let (_, n) = term_wnf(&mut m, &bk, true, n0, &w, &List::nil()).unwrap();
        assert_eq!(n, 0, "budget {n0}");
    }
    // Enough fuel: the rest comes back. (I .A): App, then Ref with run
    // (run: fire takes one, then the leaf), then the leaf's wnf.
    let t = val_of(&bk, "T");
    let (r, n) = term_wnf(&mut m, &bk, true, 100, &t, &List::nil()).unwrap();
    assert_eq!(show(&r), ".A");
    assert!(n > 0 && n < 100, "left {n}");
    // The depth count is back at zero after each call.
    assert_eq!(m.depth(), 0);
}

#[test]
fn wnf_exact_fuel_steps() {
    // Fuel worked by hand from the Lean arms on `(I .A)`, I = λx => x,
    // starting from N:
    // wnf N (App) -> wnf (N-1) (Ref I) [.A]
    //   -> run (N-2) (λ) [] [.A] -> fire (N-3) λ: val (N-4) Q1 .A gives
    //      (.A, N-4), so (some (x0, [.A], []), N-4)
    //   -> run (N-4) x0 [.A] [] -> fire (N-5) on a Var: (none, N-5); x0
    //      does not take, so the leaf .A: (some .A, N-5)
    //   -> wnf (N-5) .A [] -> fire (N-6) on a Lab: (none, N-6): (.A, N-6).
    let bk = lib("T : *1 = (I .A)
");
    let t = val_of(&bk, "T");
    let mut m = Meter::new();
    let mut go = |n: u64| {
        let (r, k) = term_wnf(&mut m, &bk, true, n, &t, &List::nil()).unwrap();
        (show(&r), k)
    };
    assert_eq!(go(100), (".A".to_string(), 94));
    assert_eq!(go(6), (".A".to_string(), 0));
    // At 5 the leaf's wnf starts at 0 and returns .A as it stands.
    assert_eq!(go(5), (".A".to_string(), 0));
    // At 4 the second round of run starts at 0 and gives none; at 3 the
    // fire starts at 0; at 2 run starts at 0. The call stays each time.
    assert_eq!(go(4), ("(I .A)".to_string(), 0));
    assert_eq!(go(3), ("(I .A)".to_string(), 0));
    assert_eq!(go(2), ("(I .A)".to_string(), 0));
    assert_eq!(go(1), ("(I .A)".to_string(), 0));
}

#[test]
fn run_and_fire_arms() {
    let bk = lib("");
    let mut m = Meter::new();
    // run at 0: none.
    let i = val_of(&bk, "I");
    assert!(term_run(&mut m, &bk, true, 0, &i, &List::nil(), &List::nil()).unwrap().0.is_none());
    // run on a λ with no argument: fire gives none, the λ takes: none.
    let (r, _) = term_run(&mut m, &bk, true, 10, &i, &List::nil(), &List::nil()).unwrap();
    assert!(r.is_none());
    // fire on a λ with no argument, or at 0: (none, n) with n unchanged.
    let (s, n) = term_fire(&mut m, &bk, true, 7, &i, &List::nil(), &List::nil()).unwrap();
    assert!(s.is_none());
    assert_eq!(n, 7);
    let xs = List::cons(&mut m, (Quan::Q1, lab("A")), &List::nil()).unwrap();
    let (s, n) = term_fire(&mut m, &bk, true, 0, &i, &List::nil(), &xs).unwrap();
    assert!(s.is_none());
    assert_eq!(n, 0);
    // fire on a λ: the body, the argument bound, fuel n - 1.
    let (s, n) = term_fire(&mut m, &bk, true, 7, &i, &List::nil(), &xs).unwrap();
    let (f, e, rest) = s.unwrap();
    assert_eq!(show(&f), "x0");
    assert_eq!(e.len(), 1);
    assert!(rest.is_empty());
    assert_eq!(n, 6);
    // A label match on a label it does not name goes to the next case,
    // with the label put back on the spine.
    let fm = val_of(&bk, "F");
    let xs = List::cons(&mut m, (Quan::Q1, lab("B")), &List::nil()).unwrap();
    let (s, _) = term_fire(&mut m, &bk, true, 7, &fm, &List::nil(), &xs).unwrap();
    let (next, _, rest) = s.unwrap();
    assert_eq!(show(&next), "λ{.B: .Y; λ{}}");
    assert_eq!(show(&rest.uncons().unwrap().0.1), ".B");
    // On a term that is no label: none, with the fuel wnf left.
    let xs = List::cons(&mut m, (Quan::Q1, var(0)), &List::nil()).unwrap();
    let (s, n) = term_fire(&mut m, &bk, true, 7, &fm, &List::nil(), &xs).unwrap();
    assert!(s.is_none());
    assert_eq!(n, 5);
}

#[test]
fn run_app_on_a_variable_of_a_case_tree() {
    // A def whose body applies a case tree to its own λ's variable: the
    // App arm of run pushes the variable's value and walks on.
    let bk = lib("G : *1 = λx => (λ{.A: .X; λ{}} x)\nT : *1 = (G .A)\nU : *1 = (G O)\n");
    assert_eq!(whnf(&bk, "T"), ".X");
    // Stuck: the walk does not leave the tree, so the call stays.
    assert_eq!(whnf(&bk, "U"), "(G O)");
    // A body applying a non-tree head to a variable is a leaf.
    let bk = lib("H : *1 = λx => (O x)\nT : *1 = (H .A)\n");
    assert_eq!(whnf(&bk, "T"), "(O .A)");
}

#[test]
fn val_arms() {
    let bk = lib("P : *1 = (I (+.A, (I .B)))\n");
    let p = val_of(&bk, "P");
    let mut m = Meter::new();
    // Only true, n + 1, Q2 normalises.
    for (cl, n, q) in [(false, 9, Quan::Q2), (true, 0, Quan::Q2), (true, 9, Quan::Q1), (true, 9, Quan::Q0)] {
        let (t, k) = term_val(&mut m, &bk, cl, n, q, &p).unwrap();
        assert_eq!((show(&t), k), (show(&p), n), "{cl} {n} {q:?}");
    }
    let (t, _) = term_val(&mut m, &bk, true, 100, Quan::Q2, &p).unwrap();
    assert_eq!(show(&t), "(+.A, .B)");
}

// ---- Term.parts and Term.conv ----

#[test]
fn parts_pairs_and_heads() {
    let bk = book("A : *1 = λ+x => x\nB : *1 = λx => x\nC : *1 = λ-x => x\nD : *1 = (.A, .B)\nE : *1 = (+.A, .B)\n");
    let mut m = Meter::new();
    let (a, b, c) = (val_of(&bk, "A"), val_of(&bk, "B"), val_of(&bk, "C"));
    assert_eq!(term_parts(&mut m, &a, &b).unwrap().map(|v| v.len()), Some(1));
    assert_eq!(term_parts(&mut m, &b, &c).unwrap().map(|v| v.len()), None);
    let (d, e) = (val_of(&bk, "D"), val_of(&bk, "E"));
    assert_eq!(term_parts(&mut m, &d, &d).unwrap().map(|v| v.len()), Some(2));
    assert_eq!(term_parts(&mut m, &d, &e).unwrap().map(|v| v.len()), None);
    // The last arm: equal terms have no parts, different ones none.
    assert_eq!(term_parts(&mut m, &lab("A"), &lab("A")).unwrap().map(|v| v.len()), Some(0));
    assert_eq!(term_parts(&mut m, &lab("A"), &lab("B")).unwrap().map(|v| v.len()), None);
    assert_eq!(term_parts(&mut m, &var(0), &lab("A")).unwrap().map(|v| v.len()), None);
}

#[test]
fn conv_cases() {
    let bk = lib("A : *1 = λx => x\nB : *1 = λy => y\nC : *1 = λ+z => z\nD : *1 = (I .A)\n\
         E : *1 = ∀x : <A, B> -> x\nG : *1 = ∀y : <A, B> -> y\nH : *1 = ∀y : <B, A> -> y\n");
    let mut m = Meter::new();
    let conv =
        |m: &mut Meter, a: &str, b: &str| term_conv(m, &bk, true, FUEL, &val_of(&bk, a), &val_of(&bk, b)).unwrap().0;
    assert!(conv(&mut m, "A", "B"));
    assert!(conv(&mut m, "A", "C"));
    assert!(conv(&mut m, "D", "D"));
    assert!(conv(&mut m, "E", "G"));
    assert!(!conv(&mut m, "E", "H"));
    let d = val_of(&bk, "D");
    assert!(term_conv(&mut m, &bk, true, FUEL, &d, &lab("A")).unwrap().0);
    assert!(!term_conv(&mut m, &bk, true, FUEL, &d, &lab("B")).unwrap().0);
    // Fuel: 0 is false; equal terms take one step.
    assert_eq!(term_conv(&mut m, &bk, true, 0, &d, &d).unwrap(), (false, 0));
    assert_eq!(term_conv(&mut m, &bk, true, 10, &d, &d).unwrap(), (true, 9));
    assert_eq!(m.depth(), 0);
}

// ---- Term.qge and Term.fits ----

#[test]
fn qge_order() {
    let bk = lib("");
    let mut m = Meter::new();
    let mut qge = |g: &Tm, h: &Tm| term_qge(&mut m, &bk, false, FUEL, g, h).unwrap().0;
    let (q0, q1, q2) = (lab("Q0"), lab("Q1"), lab("Q2"));
    // .Q2 is the top; .Q0 and .Q1 are the bottom.
    assert!(qge(&q2, &q2));
    assert!(qge(&q2, &var(0)));
    assert!(qge(&q0, &q1));
    assert!(qge(&q1, &q0));
    assert!(qge(&var(0), &q0));
    assert!(!qge(&q1, &q2));
    assert!(!qge(&q0, &q2));
    // Otherwise they must convert.
    assert!(qge(&var(3), &var(3)));
    assert!(!qge(&var(3), &var(4)));
    // A meet on the left needs both sides, on the right either.
    let min01 = mk(Term::Min(var(0), var(1)));
    assert!(!qge(&min01, &var(0)));
    assert!(qge(&min01, &q1));
    let min00 = mk(Term::Min(var(0), var(0)));
    assert!(qge(&min00, &var(0)));
    assert!(qge(&var(0), &min01));
    assert!(qge(&var(1), &min01));
    assert!(!qge(&var(2), &min01));
    // At 0: false.
    assert_eq!(term_qge(&mut m, &bk, false, 0, &q2, &q2).unwrap(), (false, 0));
}

#[test]
fn fits_cases() {
    let bk = lib("E1 : *1 = <A>\nE2 : *1 = <A, B>\n\
         F1 : *1 = ∀x : <A, B> -> <A>\nF2 : *1 = ∀x : <A> -> <A, B>\nF3 : *1 = ∀-x : <A> -> <A, B>\n\
         T1 : *1 = *1\nT2 : *1 = *2\nT0 : *1 = *(.Q0)\n");
    let mut m = Meter::new();
    let mut fits = |u: &str, t: &str| term_fits(&mut m, &bk, true, FUEL, &val_of(&bk, u), &val_of(&bk, t)).unwrap().0;
    assert!(fits("E1", "E2"));
    assert!(!fits("E2", "E1"));
    assert!(fits("F1", "F2"));
    assert!(!fits("F2", "F1"));
    assert!(!fits("F1", "F3"));
    assert!(fits("T2", "T1"));
    assert!(!fits("T1", "T2"));
    assert!(fits("T0", "T1"));
    assert!(fits("T1", "T0"));
    assert!(fits("E1", "E1"));
    assert_eq!(term_fits(&mut m, &bk, true, 0, &val_of(&bk, "E1"), &val_of(&bk, "E1")).unwrap(), (false, 0));
}

// ---- The depth count ----

/// `depth` nested annotations around `.A`: `{{{.A : T} : T} : T}`.
fn nested_anns(depth: usize) -> Tm {
    let mut t = lab("A");
    let ty = lab("T");
    for _ in 0..depth {
        t = mk(Term::Ann(t, ty.clone()));
    }
    t
}

#[test]
fn tail_steps_take_no_depth() {
    // wnf goes through a million annotations in one call, as the Lean
    // binary does in one frame (FACTS.md, fact 6): at most 2 calls are in
    // progress at once.
    let bk = lib("");
    let t = nested_anns(1_000_000);
    let mut m = Meter::new();
    let (r, n) = term_wnf(&mut m, &bk, true, FUEL, &t, &List::nil()).unwrap();
    assert_eq!(show(&r), ".A");
    assert_eq!(n, FUEL - 1_000_000 - 1);
    assert_eq!(m.peak_depth(), 2);
}

#[test]
fn nested_calls_count_their_depth_and_are_not_refused() {
    // A q=2 value of nested pairs: val calls itself once per level, so its
    // depth is at least the nesting. No limit refuses it.
    let bk = lib("");
    let mut t = lab("A");
    for _ in 0..1000 {
        t = mk(Term::Tup(Quan::Q2, lab("B"), t));
    }
    let mut m = Meter::new();
    let (r, _) = term_val(&mut m, &bk, true, FUEL, Quan::Q2, &t).unwrap();
    assert!(matches!(&*r, Term::Tup(Quan::Q2, ..)));
    assert_eq!(m.depth(), 0);
    assert!(m.peak_depth() >= 1000, "peak {}", m.peak_depth());
    // conv on two deep equal-shaped terms that differ at the bottom.
    let mut a = lab("A");
    let mut b = lab("B");
    for _ in 0..1000 {
        a = mk(Term::Prj(a));
        b = mk(Term::Prj(b));
    }
    let mut m = Meter::new();
    let (same, _) = term_conv(&mut m, &bk, true, FUEL, &a, &b).unwrap();
    assert!(!same);
    assert!(m.peak_depth() >= 1000, "peak {}", m.peak_depth());
}

#[test]
fn allocation_is_counted() {
    let bk = lib("T : *1 = (I (K .A .B))\n");
    let t = val_of(&bk, "T");
    let mut m = Meter::new();
    let (r, _) = term_wnf(&mut m, &bk, true, FUEL, &t, &List::nil()).unwrap();
    assert_eq!(show(&r), whnf(&bk, "T"));
    assert!(m.allocated() > 3, "allocated {}", m.allocated());
}
