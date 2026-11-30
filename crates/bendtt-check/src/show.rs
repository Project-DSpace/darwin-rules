//! Show (bendtt.lean:508-575): how error messages print terms.
//!
//! The output is byte for byte the Lean output: the marks `∀`, `λ` and `Σ`
//! are the same UTF-8 characters, and Lean's `Nat` subtraction, which stops
//! at zero, is `saturating_sub`.

use alloc::format;
use alloc::string::String;

use crate::meter::{Lim, Meter, units_for_bytes};
use crate::types::{Quan, Term, Tm};

/// `Quan.mark` (bendtt.lean:511-514).
pub fn quan_mark(q: Quan) -> &'static str {
    match q {
        Quan::Q0 => "-",
        Quan::Q1 => "",
        Quan::Q2 => "+",
    }
}

/// `Nat.name` (bendtt.lean:517-518): the name of the variable bound at
/// depth d, `"x" ++ toString d`.
pub fn nat_name(d: u64) -> String {
    format!("x{d}")
}

fn lab_text(k: &str) -> String {
    if k == "()" { String::from(k) } else { format!(".{k}") }
}

/// `Term.show` (bendtt.lean:520-575). Each string it makes is counted as
/// an allocation, because a term with shared parts can print far larger
/// than it is stored.
#[allow(non_snake_case)]
pub fn term_show(m: &mut Meter, t: &Tm, d: u64) -> Lim<String> {
    use Term::*;
    m.enter()?;
    let out: String = match &**t {
        Var(i) => nat_name(d.saturating_sub(*i).saturating_sub(1)),
        Ref(k) => String::from(&**k),
        Ann(x, T) => {
            let x = term_show(m, x, d)?;
            let T = term_show(m, T, d)?;
            format!("{{{x} : {T}}}")
        }
        Let(q, v, f) => {
            let v = term_show(m, v, d)?;
            let f = term_show(m, f, d + 1)?;
            format!("!{}{} = {v}; {f}", quan_mark(*q), nat_name(d))
        }
        Typ(q) if matches!(&**q, Lab(k) if &**k == "Q1") => String::from("*1"),
        Typ(q) if matches!(&**q, Lab(k) if &**k == "Q2") => String::from("*2"),
        Typ(q) => format!("*({})", term_show(m, q, d)?),
        Min(a, b) => {
            let a = term_show(m, a, d)?;
            let b = term_show(m, b, d)?;
            format!("({a} <&> {b})")
        }
        All(q, A, B) => {
            let A = term_show(m, A, d)?;
            let B = term_show(m, B, d + 1)?;
            format!("∀{}{} : {A} -> {B}", quan_mark(*q), nat_name(d))
        }
        Lam(q, f) => {
            let f = term_show(m, f, d + 1)?;
            format!("λ{}{} => {f}", quan_mark(*q), nat_name(d))
        }
        App(q, f, x) => {
            let f = term_show(m, f, d)?;
            let x = term_show(m, x, d)?;
            format!("({f} {}{x})", quan_mark(*q))
        }
        Sig(q, A, B) => {
            let A = term_show(m, A, d)?;
            let B = term_show(m, B, d + 1)?;
            format!("Σ{}{} : {A} -> {B}", quan_mark(*q), nat_name(d))
        }
        Tup(q, a, b) => {
            let a = term_show(m, a, d)?;
            let b = term_show(m, b, d)?;
            format!("({}{a}, {b})", quan_mark(*q))
        }
        Prj(h) => {
            let h = term_show(m, h, d)?;
            format!("λ{{(,): {h}}}")
        }
        Enu(ks) => {
            let mut s = String::from("<");
            for (n, k) in ks.iter().enumerate() {
                if n > 0 {
                    s.push_str(", ");
                }
                s.push_str(k);
            }
            s.push('>');
            s
        }
        Lab(k) => lab_text(k),
        Mat(k, h, mm) => {
            let k = lab_text(k);
            let h = term_show(m, h, d)?;
            let mm = term_show(m, mm, d)?;
            format!("λ{{{k}: {h}; {mm}}}")
        }
        Efq => String::from("λ{}"),
        Eql(a, b, T) => {
            let a = term_show(m, a, d)?;
            let b = term_show(m, b, d)?;
            let T = term_show(m, T, d)?;
            format!("{{{a} == {b} : {T}}}")
        }
        Rfl => String::from("{==}"),
        Rwt(e, P, f) => {
            let e = term_show(m, e, d)?;
            let P = term_show(m, P, d + 2)?;
            let f = term_show(m, f, d)?;
            format!("%{e} : {}, {} => {P}; {f}", nat_name(d), nat_name(d + 1))
        }
    };
    m.alloc(units_for_bytes(out.len()))?;
    m.leave();
    Ok(out)
}
