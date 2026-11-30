//! Parser (bendtt.lean:577-855).
//!
//! "the parser reads the text's UTF-8 bytes at a position; a name, a space
//! and every mark but ∀, Σ and λ is one ASCII byte" (bendtt.lean:580-581).
//! A byte is read as a character with `Char.ofUInt8`, which gives the code
//! point equal to the byte (U+0000 to U+00FF). The character tests that the
//! parser uses are written out here from Lean 4.34.0, not taken from Rust's
//! character classes; `FACTS.md` gives the source of each.
//!
//! Lean's partial functions here recurse in two ways. Those that only walk
//! the text or a list (`Parse.gap` and its `eol`, `Parse.at`, `Parse.span`,
//! `Term.parse_tup`, `Term.parse_args`, `Term.parse_enum`,
//! `Book.parse_defs`) are loops in the port: they take the same steps in
//! the same order, so they give the same result and fail at the same
//! position. Those that follow the nesting of a term (`Term.parse` and the
//! functions it calls) recurse, and count depth.

use alloc::rc::Rc;
use alloc::string::String;
use alloc::vec::Vec;

use crate::env::book_of;
use crate::list::List;
use crate::meter::{Meter, units_for_bytes};
use crate::quan::{t1, t2};
use crate::types::{Book, Def, Fail, Name, Parse, Quan, Res, Term, Tm};

/// Lean 4.34.0 `Char.isWhitespace` on `Char.ofUInt8 c`:
/// `c = ' ' || c = '\t' || c = '\r' || c = '\n'` (FACTS.md, fact 1).
pub fn char_is_whitespace(c: u8) -> bool {
    c == b' ' || c == b'\t' || c == b'\r' || c == b'\n'
}

/// Lean 4.34.0 `Char.isAlphanum` on `Char.ofUInt8 c`: `isAlpha || isDigit`,
/// where `isAlpha` is `isUpper || isLower`, ASCII `A`-`Z`, `a`-`z`, and
/// `isDigit` is ASCII `0`-`9` (FACTS.md, fact 2).
pub fn char_is_alphanum(c: u8) -> bool {
    c.is_ascii_uppercase() || c.is_ascii_lowercase() || c.is_ascii_digit()
}

/// Lean's `String.fromUTF8?`: the bytes as text when they are valid UTF-8.
/// Lean 4.34.0 accepts and refuses exactly what Rust's `from_utf8` does on
/// every case probed (FACTS.md, fact 4).
pub fn string_from_utf8(b: &[u8]) -> Option<&str> {
    core::str::from_utf8(b).ok()
}

/// `Parse.next` (bendtt.lean:584-585): the byte after the char at i.
/// `[1, 2, 3].foldl (fun j _ => if j < b.size && b[j]! &&& 0xC0 == 0x80
/// then j + 1 else j) (i + 1)`.
pub fn parse_next(b: &[u8], i: usize) -> usize {
    let mut j = i + 1;
    for _ in [1, 2, 3] {
        if j < b.len() && b[j] & 0xC0 == 0x80 {
            j += 1;
        }
    }
    j
}

/// `Parse.fail` (bendtt.lean:587-591): `parse error: expected <e> at '<up
/// to 30 characters from the position>'`.
pub fn parse_fail<T>(p: &mut Parse<'_, '_>, e: &str) -> Res<T> {
    let b = p.b;
    let i = p.i;
    let mut j = i;
    for _ in 0..30 {
        j = if j < b.len() { parse_next(b, j) } else { j };
    }
    // `b.extract i j`, then `(String.fromUTF8? ..).getD ""`
    let window = b.get(i..j.min(b.len())).unwrap_or(&[]);
    let text = string_from_utf8(window).unwrap_or("");
    let mut msg = String::from("parse error: expected ");
    msg.push_str(e);
    msg.push_str(" at '");
    msg.push_str(text);
    msg.push('\'');
    p.m.alloc(units_for_bytes(msg.len()))?;
    Err(Fail::Msg(msg))
}

/// `Parse.gap` (bendtt.lean:594-600): the first byte at or after i that is
/// not a space or in a comment. A loop (Lean's recursion is a tail call).
pub fn parse_gap(b: &[u8], i: usize) -> usize {
    let mut i = i;
    loop {
        if i < b.len() {
            let c = b[i];
            if c == b'#' {
                i = parse_gap_eol(b, i);
            } else if char_is_whitespace(c) {
                i += 1;
            } else {
                return i;
            }
        } else {
            return i;
        }
    }
}

/// `Parse.gap.eol` (bendtt.lean:601-602): the next line feed byte at or
/// after i, or the end. A loop (Lean's recursion is a tail call).
pub fn parse_gap_eol(b: &[u8], i: usize) -> usize {
    let mut i = i;
    while i < b.len() && b[i] != 10 {
        i += 1;
    }
    i
}

/// `Parse.skip` (bendtt.lean:604-606).
pub fn parse_skip(p: &mut Parse<'_, '_>) {
    p.i = parse_gap(p.b, p.i);
}

/// `Parse.peek` (bendtt.lean:608-612): the next character after spaces, or
/// a space at the end.
pub fn parse_peek(p: &mut Parse<'_, '_>) -> char {
    parse_skip(p);
    if p.i < p.b.len() { char::from(p.b[p.i]) } else { ' ' }
}

/// `Parse.at` (bendtt.lean:615-618): whether the text at i starts with w,
/// from byte j of w. A loop (Lean's recursion is a tail call).
pub fn parse_at(b: &[u8], i: usize, w: &str, j: usize) -> bool {
    let w = w.as_bytes();
    let mut j = j;
    while j < w.len() {
        if !(i + j < b.len() && b[i + j] == w[j]) {
            return false;
        }
        j += 1;
    }
    true
}

/// `Parse.sees` (bendtt.lean:621-623): whether w comes next, without
/// taking it.
pub fn parse_sees(p: &mut Parse<'_, '_>, w: &str) -> bool {
    parse_skip(p);
    parse_at(p.b, p.i, w, 0)
}

/// `Parse.take` (bendtt.lean:625-630).
pub fn parse_take(p: &mut Parse<'_, '_>, w: &str) -> bool {
    if parse_sees(p, w) {
        p.i += w.len();
        true
    } else {
        false
    }
}

/// `Parse.eat` (bendtt.lean:632-635).
pub fn parse_eat(p: &mut Parse<'_, '_>, w: &str) -> Res<()> {
    let ok = parse_take(p, w);
    if !ok {
        let mut e = String::from("'");
        e.push_str(w);
        e.push('\'');
        return parse_fail(p, &e);
    }
    Ok(())
}

/// `Char.is_name` (bendtt.lean:637-638): `c.isAlphanum || c == '_' || c == '.'`.
pub fn char_is_name(c: u8) -> bool {
    char_is_alphanum(c) || c == b'_' || c == b'.'
}

/// `Parse.span` (bendtt.lean:641-642): the end of the name at i. A loop
/// (Lean's recursion is a tail call).
pub fn parse_span(b: &[u8], i: usize) -> usize {
    let mut i = i;
    while i < b.len() && char_is_name(b[i]) {
        i += 1;
    }
    i
}

/// `Parse.name` (bendtt.lean:644-652).
pub fn parse_name(p: &mut Parse<'_, '_>) -> Res<Name> {
    parse_skip(p);
    let b = p.b;
    let i = p.i;
    let j = parse_span(b, i);
    if j == i {
        return parse_fail(p, "a name");
    }
    p.i = j;
    let s = string_from_utf8(&b[i..j]).unwrap_or("");
    p.m.alloc(units_for_bytes(s.len()))?;
    Ok(Rc::from(s))
}

/// `Parse.label` (bendtt.lean:655-658): a label name, a name or `()`.
pub fn parse_label(p: &mut Parse<'_, '_>) -> Res<Name> {
    if parse_take(p, "()") {
        return Ok(Rc::from("()"));
    }
    parse_name(p)
}

/// `Parse.key` (bendtt.lean:661-665): a label key, `.k` or `()`.
pub fn parse_key(p: &mut Parse<'_, '_>) -> Res<Name> {
    if parse_take(p, "()") {
        return Ok(Rc::from("()"));
    }
    parse_eat(p, ".")?;
    parse_name(p)
}

/// `Quan.parse` (bendtt.lean:667-672).
pub fn quan_parse(p: &mut Parse<'_, '_>) -> Quan {
    if parse_take(p, "-") {
        return Quan::Q0;
    }
    if parse_take(p, "+") {
        return Quan::Q2;
    }
    Quan::Q1
}

fn mk(p: &mut Parse<'_, '_>, t: Term) -> Res<Tm> {
    Ok(p.m.mk(t)?)
}

/// `Term.parse` (bendtt.lean:676-693). `vs` are the bound names,
/// innermost first.
pub fn term_parse(p: &mut Parse<'_, '_>, vs: &List<Name>) -> Res<Tm> {
    p.m.enter()?;
    let out = term_parse_go(p, vs)?;
    p.m.leave();
    Ok(out)
}

fn term_parse_go(p: &mut Parse<'_, '_>, vs: &List<Name>) -> Res<Tm> {
    let c = parse_peek(p);
    if c as u32 >= 128 {
        if parse_sees(p, "∀") {
            return term_parse_bind(p, vs, "∀");
        }
        if parse_sees(p, "Σ") {
            return term_parse_bind(p, vs, "Σ");
        }
        if parse_sees(p, "λ") {
            return term_parse_lam(p, vs);
        }
    }
    match c {
        '{' => term_parse_brace(p, vs),
        '*' => term_parse_typ(p, vs),
        '!' => term_parse_let(p, vs),
        '(' => term_parse_paren(p, vs),
        '<' => term_parse_enum(p, Vec::new()),
        '.' => {
            let k = parse_key(p)?;
            mk(p, Term::Lab(k))
        }
        '%' => term_parse_rwt(p, vs),
        _ => term_parse_name(p, vs),
    }
}

/// `Term.parse_name` (bendtt.lean:695-699): a name is the innermost bound
/// variable of that name, else a reference to a def.
pub fn term_parse_name(p: &mut Parse<'_, '_>, vs: &List<Name>) -> Res<Tm> {
    let k = parse_name(p)?;
    let mut found: Option<u64> = None;
    for (i, v) in (0_u64..).zip(vs.iter()) {
        if **v == *k {
            found = Some(i);
            break;
        }
    }
    match found {
        Some(i) => mk(p, Term::Var(i)),
        None => mk(p, Term::Ref(k)),
    }
}

/// `Term.parse_brace` (bendtt.lean:701-716): `{==}`, `{a == b : T}` or
/// `{x : T}`.
#[allow(non_snake_case)]
pub fn term_parse_brace(p: &mut Parse<'_, '_>, vs: &List<Name>) -> Res<Tm> {
    p.m.enter()?;
    let out = (|| -> Res<Tm> {
        parse_eat(p, "{")?;
        if parse_take(p, "==") {
            parse_eat(p, "}")?;
            return mk(p, Term::Rfl);
        }
        let a = term_parse(p, vs)?;
        if parse_take(p, "==") {
            let b = term_parse(p, vs)?;
            parse_eat(p, ":")?;
            let T = term_parse(p, vs)?;
            parse_eat(p, "}")?;
            return mk(p, Term::Eql(a, b, T));
        }
        parse_eat(p, ":")?;
        let T = term_parse(p, vs)?;
        parse_eat(p, "}")?;
        mk(p, Term::Ann(a, T))
    })()?;
    p.m.leave();
    Ok(out)
}

/// `Term.parse_typ` (bendtt.lean:718-727): `*(q)`, `*2` or `*1`.
pub fn term_parse_typ(p: &mut Parse<'_, '_>, vs: &List<Name>) -> Res<Tm> {
    p.m.enter()?;
    let out = (|| -> Res<Tm> {
        parse_eat(p, "*")?;
        if parse_take(p, "(") {
            let q = term_parse(p, vs)?;
            parse_eat(p, ")")?;
            return mk(p, Term::Typ(q));
        }
        if parse_take(p, "2") {
            return Ok(t2(p.m)?);
        }
        parse_eat(p, "1")?;
        Ok(t1(p.m)?)
    })()?;
    p.m.leave();
    Ok(out)
}

/// `Term.parse_let` (bendtt.lean:729-737): `! q k = v; f`.
pub fn term_parse_let(p: &mut Parse<'_, '_>, vs: &List<Name>) -> Res<Tm> {
    p.m.enter()?;
    let out = (|| -> Res<Tm> {
        parse_eat(p, "!")?;
        let q = quan_parse(p);
        let k = parse_name(p)?;
        parse_eat(p, "=")?;
        let v = term_parse(p, vs)?;
        parse_eat(p, ";")?;
        let kvs = List::cons(p.m, k, vs)?;
        let f = term_parse(p, &kvs)?;
        mk(p, Term::Let(q, v, f))
    })()?;
    p.m.leave();
    Ok(out)
}

/// `Term.parse_bind` (bendtt.lean:739-747): `∀ q k : A -> B` or
/// `Σ q k : A -> B`, with c the mark.
#[allow(non_snake_case)]
pub fn term_parse_bind(p: &mut Parse<'_, '_>, vs: &List<Name>, c: &str) -> Res<Tm> {
    p.m.enter()?;
    let out = (|| -> Res<Tm> {
        parse_eat(p, c)?;
        let q = quan_parse(p);
        let k = parse_name(p)?;
        parse_eat(p, ":")?;
        let A = term_parse(p, vs)?;
        parse_eat(p, "->")?;
        let kvs = List::cons(p.m, k, vs)?;
        let B = term_parse(p, &kvs)?;
        if c == "∀" { mk(p, Term::All(q, A, B)) } else { mk(p, Term::Sig(q, A, B)) }
    })()?;
    p.m.leave();
    Ok(out)
}

/// `Term.parse_lam` (bendtt.lean:749-758): `λ{ ...` or `λ q k => f`.
pub fn term_parse_lam(p: &mut Parse<'_, '_>, vs: &List<Name>) -> Res<Tm> {
    p.m.enter()?;
    let out = (|| -> Res<Tm> {
        parse_eat(p, "λ")?;
        if parse_take(p, "{") {
            term_parse_match(p, vs)
        } else {
            let q = quan_parse(p);
            let k = parse_name(p)?;
            parse_eat(p, "=>")?;
            let kvs = List::cons(p.m, k, vs)?;
            let f = term_parse(p, &kvs)?;
            mk(p, Term::Lam(q, f))
        }
    })()?;
    p.m.leave();
    Ok(out)
}

/// `Term.parse_match` (bendtt.lean:760-774): after `λ{`, one of `}`,
/// `(,): h}` or `k: h; m}`.
pub fn term_parse_match(p: &mut Parse<'_, '_>, vs: &List<Name>) -> Res<Tm> {
    p.m.enter()?;
    let out = (|| -> Res<Tm> {
        if parse_take(p, "}") {
            return mk(p, Term::Efq);
        }
        if parse_take(p, "(,)") {
            parse_eat(p, ":")?;
            let h = term_parse(p, vs)?;
            parse_eat(p, "}")?;
            return mk(p, Term::Prj(h));
        }
        let k = parse_key(p)?;
        parse_eat(p, ":")?;
        let h = term_parse(p, vs)?;
        parse_eat(p, ";")?;
        let m = term_parse(p, vs)?;
        parse_eat(p, "}")?;
        mk(p, Term::Mat(k, h, m))
    })()?;
    p.m.leave();
    Ok(out)
}

/// `Term.parse_paren` (bendtt.lean:776-792): `()`, a tuple, a meet
/// `(a <&> b)`, or an application.
pub fn term_parse_paren(p: &mut Parse<'_, '_>, vs: &List<Name>) -> Res<Tm> {
    p.m.enter()?;
    let out = (|| -> Res<Tm> {
        parse_eat(p, "(")?;
        if parse_take(p, ")") {
            return mk(p, Term::Lab(Rc::from("()")));
        }
        let q = quan_parse(p);
        let a = term_parse(p, vs)?;
        if parse_take(p, ",") {
            let b = term_parse_tup(p, vs)?;
            mk(p, Term::Tup(q, a, b))
        } else if q == Quan::Q1 {
            if parse_take(p, "<&>") {
                let b = term_parse(p, vs)?;
                parse_eat(p, ")")?;
                return mk(p, Term::Min(a, b));
            }
            term_parse_args(p, vs, a)
        } else {
            parse_fail(p, "a pair after a quantity mark")
        }
    })()?;
    p.m.leave();
    Ok(out)
}

/// `Term.parse_tup` (bendtt.lean:795-805): the rest of a tuple, after a
/// ",". Lean's arms: after `q` and `a`, if a "," follows,
/// `Tup q a (Term.parse_tup vs)`; else if q is Q1, eat ")" and return a;
/// else fail. The port's loop reads the elements in the same order, fails
/// at the same point, and then builds the same right-nested tuple.
pub fn term_parse_tup(p: &mut Parse<'_, '_>, vs: &List<Name>) -> Res<Tm> {
    p.m.enter()?;
    let mut items: Vec<(Quan, Tm)> = Vec::new();
    let last = loop {
        let q = quan_parse(p);
        let a = term_parse(p, vs)?;
        if parse_take(p, ",") {
            p.m.alloc(1)?;
            items.push((q, a));
        } else if q == Quan::Q1 {
            parse_eat(p, ")")?;
            break a;
        } else {
            return parse_fail(p, "a pair after a quantity mark");
        }
    };
    let mut out = last;
    while let Some((q, a)) = items.pop() {
        out = mk(p, Term::Tup(q, a, out))?;
    }
    p.m.leave();
    Ok(out)
}

/// `Term.parse_args` (bendtt.lean:807-812): the arguments of an
/// application, up to ")". A loop (Lean's recursion is a tail call).
pub fn term_parse_args(p: &mut Parse<'_, '_>, vs: &List<Name>, f: Tm) -> Res<Tm> {
    let mut f = f;
    loop {
        if parse_take(p, ")") {
            return Ok(f);
        }
        let q = quan_parse(p);
        let x = term_parse(p, vs)?;
        f = mk(p, Term::App(q, f, x))?;
    }
}

/// `Term.parse_enum` (bendtt.lean:814-823): `<k, ...>`. `ks` are the
/// labels read so far, in file order (Lean keeps them reversed and returns
/// `Enu ks.reverse`). A loop (Lean's recursion is a tail call); as in
/// Lean, the "<" is eaten while no label has been read, which is only on
/// the first step.
pub fn term_parse_enum(p: &mut Parse<'_, '_>, ks: Vec<Name>) -> Res<Tm> {
    let mut ks = ks;
    loop {
        if ks.is_empty() {
            parse_eat(p, "<")?;
        }
        if parse_take(p, ">") {
            p.m.alloc(units_for_bytes(ks.len() * 8))?;
            let ks: Rc<[Name]> = ks.into();
            return mk(p, Term::Enu(ks));
        }
        let k = parse_label(p)?;
        if ks.contains(&k) {
            return parse_fail(p, "a fresh label");
        }
        let _ = parse_take(p, ",");
        p.m.alloc(1)?;
        ks.push(k);
    }
}

/// `Term.parse_rwt` (bendtt.lean:825-836): `% e : x, h => P; f`, where P
/// binds x and then h.
#[allow(non_snake_case)]
pub fn term_parse_rwt(p: &mut Parse<'_, '_>, vs: &List<Name>) -> Res<Tm> {
    p.m.enter()?;
    let out = (|| -> Res<Tm> {
        parse_eat(p, "%")?;
        let e = term_parse(p, vs)?;
        parse_eat(p, ":")?;
        let x = parse_name(p)?;
        parse_eat(p, ",")?;
        let h = parse_name(p)?;
        parse_eat(p, "=>")?;
        let xvs = List::cons(p.m, x, vs)?;
        let hxvs = List::cons(p.m, h, &xvs)?;
        let P = term_parse(p, &hxvs)?;
        parse_eat(p, ";")?;
        let f = term_parse(p, vs)?;
        mk(p, Term::Rwt(e, P, f))
    })()?;
    p.m.leave();
    Ok(out)
}

/// `Book.parse_defs` (bendtt.lean:840-852): `[opaque] k : T = v`, to the
/// end of the text. Lean recurses once per def (not a tail call: the def
/// is consed onto the rest); the port's loop reads the defs in the same
/// order and fails at the same point.
///
/// `let o := k == "opaque" && (← Parse.peek) != ':'`: Lean's do-notation
/// runs the nested `(← Parse.peek)` before the line, whatever `k` is, so
/// the port also peeks first (the peek only skips spaces and comments).
#[allow(non_snake_case)]
pub fn book_parse_defs(p: &mut Parse<'_, '_>) -> Res<Vec<Def>> {
    let mut ds: Vec<Def> = Vec::new();
    loop {
        parse_skip(p);
        if p.i >= p.b.len() {
            return Ok(ds);
        }
        let k = parse_name(p)?;
        let c = parse_peek(p);
        let o = &*k == "opaque" && c != ':';
        let k = if o { parse_name(p)? } else { k };
        parse_eat(p, ":")?;
        let T = term_parse(p, &List::nil())?;
        parse_eat(p, "=")?;
        let v = term_parse(p, &List::nil())?;
        p.m.alloc(1)?;
        ds.push(Def { k, ty: T, v, o });
    }
}

/// `Book.parse` (bendtt.lean:854-855): parses the UTF-8 bytes of the text
/// from position 0, then `Book.of`. Lean takes a `String`, which is valid
/// UTF-8 by construction; the bytes given here must be the bytes of one
/// (`main` reads the file with `IO.FS.readFile`, which refuses any other).
pub fn book_parse(m: &mut Meter, s: &[u8]) -> Res<Book> {
    let mut p = Parse { b: s, i: 0, m };
    let ds = book_parse_defs(&mut p)?;
    Ok(book_of(p.m, ds)?)
}
