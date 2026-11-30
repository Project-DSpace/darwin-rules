//! A form deeper than 1,000,000 levels is not refused: the encoder, the
//! decoder, the keys, the store's checks, the text view and the type check
//! all give their answer on it. The format and the tools set no depth
//! limit.
//!
//! The form is one definition, `Deep : *2 = (.A, (.A, ... (.A, .A)))`,
//! with 1,000,001 pairs nested in the second field. The test runs on a
//! thread with the Lean binary's stack size, as the tools run the kernel's
//! functions.

use std::rc::Rc;

use bendtt_check::Quan;
use bendtt_check::env::book_of;
use bendtt_check::fuel::NATIVE_STACK_BYTES;
use bendtt_check::meter::{Meter, lim};
use bendtt_check::types::{Def, Term};

use form::{Order, Stored, TypeFail, check, decode, encode, show, typecheck};

const PAIRS: usize = 1_000_001;

/// The bytes of the group, written out by hand from FORMAT.md sections 4
/// and 5: the type `*2` (`Lab "Q2"`, `Typ`), then the body in post-order:
/// the first fields `.A` of the pairs from the outside in, the last `.A`,
/// then the pairs from the inside out.
fn group_bytes() -> Vec<u8> {
    let lab_a: [u8; 6] = [0x0d, 0, 0, 0, 1, b'A'];
    let n0 = 14usize;
    let type_root = n0 + 7;
    let first_pair = n0 + 12 + 6 * (PAIRS + 1);
    let body_root = first_pair + 10 * (PAIRS - 1);
    let mut b = vec![0x01, 0, 0, 0, 1, 0x00];
    b.extend_from_slice(&(type_root as u32).to_be_bytes());
    b.extend_from_slice(&(body_root as u32).to_be_bytes());
    b.extend_from_slice(&[0x0d, 0, 0, 0, 2, b'Q', b'2', 0x04, 0, 0, 0, 7]);
    for _ in 0..PAIRS + 1 {
        b.extend_from_slice(&lab_a);
    }
    // Pair i from the inside (i = 0 is the innermost): its first field is
    // label PAIRS - 1 - i, its second field the last label (i = 0) or the
    // pair just before it.
    for i in 0..PAIRS {
        let at = b.len();
        let a = n0 + 12 + 6 * (PAIRS - 1 - i);
        let second = if i == 0 { n0 + 12 + 6 * PAIRS } else { at - 10 };
        b.extend_from_slice(&[0x0a, 0x01]);
        b.extend_from_slice(&((at - a) as u32).to_be_bytes());
        b.extend_from_slice(&((at - second) as u32).to_be_bytes());
    }
    assert_eq!(b.len(), body_root + 10);
    b
}

/// The same definition as a book, built with loops.
fn book() -> bendtt_check::Book {
    let lab = |k: &str| Rc::new(Term::Lab(Rc::from(k)));
    let mut body = lab("A");
    for _ in 0..PAIRS {
        body = Rc::new(Term::Tup(Quan::Q1, lab("A"), body));
    }
    let ty = Rc::new(Term::Typ(lab("Q2")));
    let def = Def { k: Rc::from("Deep"), ty, v: body, o: false };
    lim(book_of(&mut Meter::new(), vec![def]))
}

fn run() {
    let want = group_bytes();

    // Encoder.
    let form = encode(&book(), "Deep").expect("the deep book encodes");
    assert_eq!(form.groups.len(), 1);
    assert_eq!(form.groups[0].order, Order::Canonical);
    assert!(form.groups[0].bytes == want, "the encoder's bytes differ from the bytes written by hand");

    // Decoder and keys.
    let g = decode(&want).expect("the deep group decodes");
    assert_eq!(g.nodes().len(), 2 + (PAIRS + 1) + PAIRS);
    assert_eq!(g.keys(), form.groups[0].keys);
    assert_eq!(form.entry, g.key(0));

    // The store's checks: accepted.
    assert_eq!(check(&want, &|_| false), Ok(()));
    let mut s = Stored::new();
    assert_eq!(s.store(&want), Ok(g.keys()));

    // The text view.
    let text = show(&g);
    assert!(text.contains(" : *2 = (.A, (.A, (.A, "));
    assert!(text.ends_with(&format!("(.A, .A){}\n", ")".repeat(PAIRS - 1))));

    // The type check gives the kernel's answer, here a type error: a pair
    // is not of type `*2`. It is an answer, not a refusal at a limit.
    match typecheck(&g, &Stored::new()) {
        Err(TypeFail::Kernel { position: 0, message }) => assert!(message.contains("a Σ type"), "{message}"),
        other => panic!("another answer: {other:?}"),
    }
}

#[test]
fn a_form_deeper_than_a_million_levels_is_not_refused() {
    std::thread::Builder::new()
        .stack_size(NATIVE_STACK_BYTES)
        .spawn(run)
        .expect("a thread with the Lean binary's stack")
        .join()
        .expect("the deep form test ran to its end");
}
