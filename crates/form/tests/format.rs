//! The worked examples and refusal vectors of FORMAT.md, sections 13 to 15,
//! with their bytes copied from the document, and further tests of the
//! encoder, the store's checks, the text view and the type check.

use form::check::{callees, placeholder};
use form::{
    Code, Group, Order, Refusal, Stored, TypeFail, check, decode, encode_text, hex, show_all, typecheck_form, unhex,
};

// ---- FORMAT.md, section 13: worked example 1 ----

const EX1_TEXT: &str = r#"Nat.arms : ∀x0 : <Zero, Succ> -> *(.Q2) =
  λ{.Zero: <()>; λ{.Succ: Σx0 : Nat -> <()>; λ{}}}

Nat : *(.Q2) =
  Σx0 : <Zero, Succ> -> (Nat.arms x0)"#;

const EX1: &str = "01000000020000000038000000790000000091000000bf0c00000002000000045a65726f00000004537563630d0000000251320400000007060100000021000000050c0000000100000002282913000000010c000000010000000228290901000000100000000b0f0e0000000b0000000100000004537563630e0000003700000011000000045a65726f0d00000002513204000000070c00000002000000045a65726f00000004537563631300000000000000000008010000000a000000050901000000290000000a";
const EX1_HASH: &str = "d9a8720a7ff6db0de153a702f403f3b1e10ba1371ad55d3b47d7157a50eeb3f8";
const EX1_KEY0: &str = "48a50f1e6a96e7806b3136b09211281548fad43806841f7def965d2d6e3e433f";
const EX1_KEY1: &str = "84c09c0340b0fe6894646c56c13345024a439b66425bf891e4c486c8f20202e9";
const EX1_PLACEHOLDER_0: &str = "000c00000002000000045a65726f00000004537563630d0000000251320400000007060100000021000000050c0000000100000002282913000000000c000000010000000228290901000000100000000b0f0e0000000b0000000100000004537563630e0000003700000011000000045a65726f";
const EX1_PLACEHOLDER_1: &str = "000d00000002513204000000070c00000002000000045a65726f00000004537563631300000000000000000008010000000a000000050901000000290000000a";
const EX1_OTHER_ORDER: &str = "0100000002000000001e0000004c0000000077000000b80d00000002513204000000070c00000002000000045a65726f00000004537563631300000001000000000008010000000a000000050901000000290000000a0c00000002000000045a65726f00000004537563630d0000000251320400000007060100000021000000050c0000000100000002282913000000000c000000010000000228290901000000100000000b0f0e0000000b0000000100000004537563630e0000003700000011000000045a65726f";

// ---- FORMAT.md, section 14: worked example 2 ----

const EX2_DOUBLE_TEXT: &str = r#"Nat.double : ∀x0 : Nat -> Nat =
  λ{(,): λ{.Zero: λ{(): (.Zero, ()); λ{}}; λ{.Succ: λ{(,): λx0 => λ{(): (.Succ, ((.Succ, ((Nat.double x0), ())), ())); λ{}}}; λ{}}}}"#;

const EX2: &str = "010000000100000000500000011e0184c09c0340b0fe6894646c56c13345024a439b66425bf891e4c486c8f20202e90184c09c0340b0fe6894646c56c13345024a439b66425bf891e4c486c8f20202e9060100000042000000210d000000045a65726f0d0000000228290a0100000010000000070f0e0000000b000000010000000228290d00000004537563630d00000004537563631300000000000000000008010000000a000000050d0000000228290a0100000011000000070a010000002e0000000a0d0000000228290a0100000011000000070a01000000520000000a0f0e0000000b0000000100000002282907010000000f0b000000060f0e000000060000000100000004537563630e0000009800000011000000045a65726f0b00000011";
const EX2_HASH: &str = "d0f4a82b4d4f006b4fe58db012676854fc024430e7fbacef14a2ad23441987ee";
const EX2_KEY0: &str = "3245451766c90667404561cb0678a6d31eff0923db45922a6c1e5b5e8c6f0a0f";

// ---- FORMAT.md, section 15: more refusals ----

const LIVE_CALL: &str = "0100000002000000001e0000002f0000000040000000550d000000025132040000000713000000010d00000002282908010000000c000000070d000000025132040000000713000000000c000000010000000228290901000000100000000b";
const NOT_CLOSED: &str = "010000000100000000150000001a0d00000002513204000000070000000000";
const NOT_ONE_COMPONENT: &str = "0100000002000000001e0000003a000000004b000000670d00000002513204000000070d00000002513204000000070c000000010000000228290901000000100000000b0d00000002513204000000070d00000002513204000000070c000000010000000228290901000000100000000b";
const TIED: &str = "0100000002000000001e000000330000000044000000590d000000025132040000000713000000010c000000010000000228290901000000100000000b0d000000025132040000000713000000000c000000010000000228290901000000100000000b";

fn bytes(h: &str) -> Vec<u8> {
    unhex(h).expect("hex")
}

fn ex2_text() -> String {
    format!("{EX1_TEXT}\n\n{EX2_DOUBLE_TEXT}\n")
}

fn refusal(code: Code, at: u64) -> Result<(), Refusal> {
    Err(Refusal::new(code, at))
}

fn none(_: &form::Key) -> bool {
    false
}

fn stored_ex1() -> Stored {
    let mut s = Stored::new();
    s.store(&bytes(EX1)).expect("example 1 is accepted");
    s
}

#[test]
fn example_1_sizes() {
    assert_eq!(bytes(EX1).len(), 201);
    assert_eq!(bytes(EX1_OTHER_ORDER).len(), 201);
    assert_eq!(bytes(EX2).len(), 291);
    assert_eq!(bytes(LIVE_CALL).len(), 95);
    assert_eq!(bytes(NOT_CLOSED).len(), 31);
    assert_eq!(bytes(NOT_ONE_COMPONENT).len(), 113);
    assert_eq!(bytes(TIED).len(), 99);
}

#[test]
fn example_1_encodes_to_the_document_bytes() {
    let form = encode_text(EX1_TEXT.as_bytes(), "Nat").unwrap();
    assert_eq!(form.groups.len(), 1);
    let g = &form.groups[0];
    assert_eq!(hex(&g.bytes), EX1);
    assert_eq!(hex(&g.hash), EX1_HASH);
    assert_eq!(hex(&g.keys[0]), EX1_KEY0);
    assert_eq!(hex(&g.keys[1]), EX1_KEY1);
    assert_eq!(g.names, vec!["Nat.arms".to_string(), "Nat".to_string()]);
    assert_eq!(g.order, Order::Canonical);
    assert!(!g.opaque);
    assert_eq!(hex(&form.entry), EX1_KEY1);
    let form = encode_text(EX1_TEXT.as_bytes(), "Nat.arms").unwrap();
    assert_eq!(hex(&form.groups[0].bytes), EX1);
    assert_eq!(hex(&form.entry), EX1_KEY0);
}

#[test]
fn example_1_decodes_with_its_placeholders_and_keys() {
    let g = decode(&bytes(EX1)).unwrap();
    assert_eq!(g.len(), 2);
    assert_eq!(hex(&g.hash()), EX1_HASH);
    assert_eq!(hex(&g.key(0)), EX1_KEY0);
    assert_eq!(hex(&g.key(1)), EX1_KEY1);
    assert_eq!(hex(&placeholder(&g, 0)), EX1_PLACEHOLDER_0);
    assert_eq!(hex(&placeholder(&g, 1)), EX1_PLACEHOLDER_1);
    assert!(callees(&g, 0).is_empty());
    assert!(callees(&g, 1).is_empty());
    // Section 13's table: the roots and a few nodes.
    let m = g.members();
    assert_eq!(g.node(m[0].type_root).offset, 56);
    assert_eq!(g.node(m[0].body_root).offset, 121);
    assert_eq!(g.node(m[1].type_root).offset, 145);
    assert_eq!(g.node(m[1].body_root).offset, 191);
    assert_eq!(m[0].range, 23..138);
    assert_eq!(m[1].range, 138..201);
    assert!(matches!(g.node(g.index_at(77).unwrap()).kind, form::Kind::Member(1)));
    assert!(matches!(g.node(g.index_at(171).unwrap()).kind, form::Kind::Member(0)));
}

#[test]
fn example_1_is_accepted_and_its_other_order_refused() {
    assert_eq!(check(&bytes(EX1), &none), Ok(()));
    assert_eq!(check(&bytes(EX1_OTHER_ORDER), &none), refusal(Code::NotCanonical, 0));
    let mut s = Stored::new();
    let keys = s.store(&bytes(EX1)).unwrap();
    assert_eq!(hex(&keys[0]), EX1_KEY0);
    assert_eq!(hex(&keys[1]), EX1_KEY1);
    // Storing again gives the same keys and changes nothing.
    assert_eq!(s.store(&bytes(EX1)).unwrap(), keys);
    assert_eq!(s.groups().len(), 1);
    let (g, p) = s.find(&keys[1]).unwrap();
    assert_eq!(p, 1);
    assert_eq!(hex(g.bytes()), EX1);
}

#[test]
fn example_2_encodes_to_the_document_bytes() {
    let form = encode_text(ex2_text().as_bytes(), "Nat.double").unwrap();
    assert_eq!(form.groups.len(), 2);
    assert_eq!(hex(&form.groups[0].bytes), EX1);
    assert_eq!(hex(&form.groups[1].bytes), EX2);
    assert_eq!(hex(&form.groups[1].hash), EX2_HASH);
    assert_eq!(hex(&form.groups[1].keys[0]), EX2_KEY0);
    assert_eq!(hex(&form.entry), EX2_KEY0);
    assert_eq!(form.groups[1].names, vec!["Nat.double".to_string()]);
    // A member is never its own callee.
    let g = decode(&bytes(EX2)).unwrap();
    assert!(callees(&g, 0).is_empty());
    assert_eq!(g.named_keys().len(), 1);
    assert_eq!(hex(&g.named_keys()[0]), EX1_KEY1);
}

#[test]
fn example_2_needs_example_1_stored() {
    assert_eq!(check(&bytes(EX2), &none), refusal(Code::UnknownKey, 14));
    let s = stored_ex1();
    assert_eq!(check(&bytes(EX2), &|k| s.contains(k)), Ok(()));
}

// ---- Section 15, one test for each item ----

#[test]
fn refusal_vectors_of_section_15() {
    let s = stored_ex1();
    let ex1_stored = |k: &form::Key| s.contains(k);

    let mut b = bytes(EX1);
    b[0] = 0x02;
    assert_eq!(check(&b, &none), refusal(Code::Decode, 0));

    let mut b = bytes(EX1);
    b.pop();
    assert_eq!(check(&b, &none), refusal(Code::Decode, 191));

    let mut b = bytes(EX2);
    b[5] = 0x01;
    assert_eq!(check(&b, &ex1_stored), refusal(Code::Opaque, 0));
    assert_eq!(check(&b, &none), refusal(Code::Opaque, 0));

    let mut b = bytes(EX1_OTHER_ORDER);
    b[5] = 0x01;
    assert_eq!(check(&b, &none), refusal(Code::Opaque, 0));

    assert_eq!(check(&bytes(LIVE_CALL), &none), refusal(Code::NotCanonical, 0));
    assert_eq!(check(&bytes(NOT_CLOSED), &none), refusal(Code::NotClosed, 0));
    assert_eq!(check(&bytes(NOT_ONE_COMPONENT), &none), refusal(Code::NotCanonical, 1));
    assert_eq!(check(&bytes(TIED), &none), refusal(Code::Tied, 0));
}

// ---- The shared vectors of vectors/checks.json ----

/// The vectors that the store contract's tests read too.
const CHECKS: &str = include_str!("../../../vectors/checks.json");

/// One vector: its name, the group, the keys taken as stored, and the
/// answer.
struct Vector {
    name: String,
    group: Vec<u8>,
    stored: Vec<form::Key>,
    want: Result<(), Refusal>,
}

fn checks() -> Vec<Vector> {
    let doc: serde_json::Value = serde_json::from_str(CHECKS).expect("vectors/checks.json is JSON");
    let text = |v: &serde_json::Value, f: &str| v[f].as_str().unwrap_or_else(|| panic!("a text field {f}")).to_string();
    let number = |v: &serde_json::Value, f: &str| v[f].as_u64().unwrap_or_else(|| panic!("a number field {f}"));
    let mut out = Vec::new();
    for v in doc["vectors"].as_array().expect("a list of vectors") {
        let stored = v["stored"]
            .as_array()
            .expect("a list of stored keys")
            .iter()
            .map(|k| bytes(k.as_str().expect("a key in hex")).try_into().expect("a key of 32 bytes"))
            .collect();
        let code = u8::try_from(number(v, "code")).expect("a code below 256");
        let want = match code {
            0 => Ok(()),
            n => Err(Refusal::new(Code::from_number(n).expect("a refusal code"), number(v, "at"))),
        };
        out.push(Vector { name: text(v, "name"), group: bytes(&text(v, "group")), stored, want });
    }
    out
}

#[test]
fn every_shared_vector_gets_its_answer() {
    let all = checks();
    assert!(!all.is_empty());
    for v in &all {
        let got = check(&v.group, &|k| v.stored.contains(k));
        assert_eq!(got, v.want, "{}", v.name);
    }
}

#[test]
fn the_shared_vectors_hold_each_pair_of_checks() {
    // FORMAT.md section 12.1: for each pair of checks whose order changes
    // the refusal, a group that fails both.
    let names: Vec<String> = checks().into_iter().map(|v| v.name).collect();
    let pairs = [
        "decode before opaque",
        "decode before unknown key",
        "opaque before unknown key",
        "opaque before not closed",
        "opaque before one component",
        "opaque before order",
        "opaque before tied",
        "opaque before not live",
        "unknown key before not closed",
        "unknown key before one component",
        "unknown key before order",
        "unknown key before tied",
        "unknown key before not live",
        "not closed before one component",
        "not closed before order",
        "not closed before tied",
        "not closed before not live",
        "one component before order",
        "one component before not live",
        "order before not live",
        "tied before not live",
    ];
    for p in pairs {
        assert!(names.iter().any(|n| n == p), "no vector for {p}");
    }
}

#[test]
fn check_7_agrees_with_the_kernel_on_the_shared_vectors() {
    // The groups that pass checks 1 to 6: accepted, or refused by check 7.
    let mut n = 0;
    for v in checks() {
        let live = matches!(v.want, Ok(()) | Err(Refusal { code: Code::NotLive, .. }));
        if !live {
            continue;
        }
        let g = decode(&v.group).expect("the group decodes");
        assert_eq!(form::check::check_live(&g), form::check::check_live_kernel(&g), "{}", v.name);
        n += 1;
    }
    assert!(n > 40, "{n} groups compared");
}

// ---- Every refusal code, and pairs of checks whose order matters ----

#[test]
fn not_live() {
    // A call of a definition to itself with no descent.
    let form = encode_text(b"A : *2 = (A ())\n", "A").unwrap();
    assert_eq!(form.groups.len(), 1);
    assert_eq!(check(&form.groups[0].bytes, &none), refusal(Code::NotLive, 0));
    // A λ that allows one use, used two times.
    let form = encode_text("A : ∀x : *2 -> *2 = λx => (x, x)\n".as_bytes(), "A").unwrap();
    assert_eq!(check(&form.groups[0].bytes, &none), refusal(Code::NotLive, 0));
}

#[test]
fn unknown_key_comes_before_not_closed() {
    // One member: type a reference by the key 0x11...11, body `Var 0`.
    let mut b = unhex("0100000001000000000e0000002f01").unwrap();
    b.extend_from_slice(&[0x11; 32]);
    b.extend_from_slice(&[0x00, 0, 0, 0, 0]);
    assert_eq!(b.len(), 52);
    assert_eq!(check(&b, &none), refusal(Code::UnknownKey, 14));
    assert_eq!(check(&b, &|_| true), refusal(Code::NotClosed, 0));
}

#[test]
fn not_closed_comes_before_one_component() {
    // Member 0: `*2`, body `Var 0`; member 1: `*2`, body `λ{}`. Neither
    // names the other.
    let b = unhex(
        "0100000002000000001e00000023000000002f00000034\
                   0d00000002513204000000070000000000\
                   0d0000000251320400000007\
                   0f",
    )
    .unwrap();
    assert_eq!(b.len(), 53);
    assert_eq!(check(&b, &none), refusal(Code::NotClosed, 0));
}

#[test]
fn the_store_refuses_an_opaque_definition() {
    let form = encode_text(b"opaque A : *1 = *1\n", "A").unwrap();
    assert!(form.groups[0].opaque);
    assert_eq!(check(&form.groups[0].bytes, &none), refusal(Code::Opaque, 0));
}

#[test]
fn refusal_numbers_and_names() {
    let all = [
        (Code::Decode, 1, "decode"),
        (Code::UnknownKey, 2, "unknown key"),
        (Code::NotClosed, 3, "not closed"),
        (Code::NotLive, 4, "not live"),
        (Code::Opaque, 5, "opaque"),
        (Code::NotCanonical, 6, "not canonical"),
        (Code::Tied, 7, "tied"),
    ];
    for (c, n, name) in all {
        assert_eq!(c.number(), n);
        assert_eq!(c.name(), name);
        assert_eq!(Code::from_number(n), Some(c));
    }
    assert_eq!(Code::from_number(0), None);
    assert_eq!(Code::from_number(8), None);
}

// ---- The encoder: order, ties, cycles, equal groups ----

#[test]
fn a_live_callee_is_placed_first() {
    // Section 15's group in the canonical order: `B` (no callee) first,
    // then `A`, which calls `B`.
    let form = encode_text("A : *2 = (B ())\nB : *2 = Σx0 : A -> <()>\n".as_bytes(), "A").unwrap();
    let g = &form.groups[0];
    assert_eq!(g.names, vec!["B".to_string(), "A".to_string()]);
    assert_eq!(g.order, Order::Canonical);
    assert_eq!(check(&g.bytes, &none), Ok(()));
    assert_eq!(form.entry, g.keys[1]);
}

#[test]
fn a_tied_group_is_written_and_marked() {
    let form = encode_text("A : *2 = Σx0 : B -> <()>\nB : *2 = Σx0 : A -> <()>\n".as_bytes(), "A").unwrap();
    let g = &form.groups[0];
    assert_eq!(g.order, Order::Tied);
    assert_eq!(hex(&g.bytes), TIED);
}

#[test]
fn a_cycle_of_live_calls_is_written_and_marked() {
    let form = encode_text("A : *2 = (B ())\nB : *2 = (A ())\n".as_bytes(), "A").unwrap();
    let g = &form.groups[0];
    assert_eq!(g.order, Order::Cycle);
    assert_eq!(check(&g.bytes, &none), refusal(Code::NotCanonical, 0));
}

#[test]
fn equal_groups_are_one_group() {
    let text = "A : *2 = <()>\nB : *2 = <()>\nE : *2 = Σx0 : A -> B\n";
    let form = encode_text(text.as_bytes(), "E").unwrap();
    assert_eq!(form.groups.len(), 2);
    let e = decode(&form.groups[1].bytes).unwrap();
    let ks: Vec<form::Key> =
        e.nodes().iter().filter_map(|n| if let form::Kind::Key(k) = n.kind { Some(k) } else { None }).collect();
    assert_eq!(ks.len(), 2);
    assert_eq!(ks[0], ks[1]);
    assert_eq!(ks[0], form.groups[0].keys[0]);
}

/// The names of the first member of each group of a form.
fn first_names(form: &form::Form) -> Vec<String> {
    form.groups.iter().map(|g| g.names[0].clone()).collect()
}

#[test]
fn the_users_of_equal_groups_are_written_by_their_hash() {
    // `A` and `B` give one group. `Y` names `A`, `U` names `B`, and `E`
    // names both. Once that group is written, `Y` and `U` can both be
    // written, so the one with the smaller group hash comes first (section
    // 10, step 4), whichever of `A` and `B` the encoder builds first. The
    // labels change the hashes; the loop finds both orders of `Y` and `U`
    // with both hashes below the hash of the group of `A`.
    let mut seen_y_first = false;
    let mut seen_u_first = false;
    'labels: for i in 0..16 {
        for j in 0..16 {
            for l in 0..16 {
                let text = format!(
                    "A : *2 = <a{i}>\nB : *2 = <a{i}>\nY : *2 = Σx0 : A -> <y{j}>\n\
                     U : *2 = Σx0 : B -> <u{l}>\nE : *2 = Σx0 : Y -> U\n"
                );
                let form = encode_text(text.as_bytes(), "E").unwrap();
                assert_eq!(form.groups.len(), 4, "{text}");
                let names = first_names(&form);
                assert!(names[0] == "A" || names[0] == "B", "{text}");
                assert_eq!(names[3], "E", "{text}");
                assert!(form.groups[1].hash < form.groups[2].hash, "{text}");
                let h = form.groups[0].hash;
                if form.groups[2].hash < h {
                    match names[1].as_str() {
                        "Y" => seen_y_first = true,
                        "U" => seen_u_first = true,
                        other => panic!("{other} is not Y or U"),
                    }
                }
                if seen_y_first && seen_u_first {
                    break 'labels;
                }
            }
        }
    }
    assert!(seen_y_first && seen_u_first);
}

#[test]
fn encoder_errors() {
    assert_eq!(encode_text(b"A : *1 = *1\n", "Z"), Err(form::EncodeError::NoEntry("Z".to_string())));
    assert_eq!(encode_text(b"A : *1 = B\n", "A"), Err(form::EncodeError::UnknownName("B".to_string())));
    assert!(matches!(encode_text(b"A : *1 = ", "A"), Err(form::EncodeError::Parse(_))));
}

// ---- Reordered and renamed books give the same keys ----

#[test]
fn reordered_and_renamed_books_give_the_same_keys() {
    let want = encode_text(ex2_text().as_bytes(), "Nat.double").unwrap();
    // The same definitions in another order, with other names, other
    // spaces, a comment, an unrelated definition, and a second definition
    // of a name, which no reference means.
    let other = "\
# another book
Twice : ∀n : Number -> Number =
  λ{(,): λ{.Zero: λ{(): (.Zero, ()); λ{}}; λ{.Succ: λ{(,): λm => λ{(): (.Succ, ((.Succ, ((Twice m), ())), ())); λ{}}}; λ{}}}}
Unused : *1 = *1
Number   :   *2   =   Σt : <Zero, Succ> -> (Arms t)
Arms : ∀t : <Zero, Succ> -> *2 = λ{.Zero: <()>; λ{.Succ: Σr : Number -> <()>; λ{}}}
Number : *1 = *1
";
    let got = encode_text(other.as_bytes(), "Twice").unwrap();
    assert_eq!(got.entry, want.entry);
    assert_eq!(got.groups.len(), want.groups.len());
    for (a, b) in got.groups.iter().zip(&want.groups) {
        assert_eq!(a.bytes, b.bytes);
        assert_eq!(a.keys, b.keys);
    }
    assert_eq!(got.groups[0].names, vec!["Arms".to_string(), "Number".to_string()]);
    // Each order of the three definitions gives the same form.
    let defs = [
        "Nat.arms : ∀x0 : <Zero, Succ> -> *(.Q2) = λ{.Zero: <()>; λ{.Succ: Σx0 : Nat -> <()>; λ{}}}\n",
        "Nat : *(.Q2) = Σx0 : <Zero, Succ> -> (Nat.arms x0)\n",
        EX2_DOUBLE_TEXT,
    ];
    for order in [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]] {
        let text: String = order.iter().map(|&i| format!("{}\n", defs[i])).collect();
        let f = encode_text(text.as_bytes(), "Nat.double").unwrap();
        assert_eq!(f, want, "order {order:?}");
    }
}

// ---- The text view ----

fn decoded(form: &form::Form) -> Vec<Group> {
    form.groups.iter().map(|g| decode(&g.bytes).unwrap()).collect()
}

#[test]
fn the_text_view_reads_back_to_the_same_groups() {
    let want = encode_text(ex2_text().as_bytes(), "Nat.double").unwrap();
    let text = show_all(&decoded(&want));
    assert!(text.starts_with(&format!("# group {EX1_HASH}, 2 members\n")));
    assert!(text.contains(&format!("k{EX1_KEY1} : *2 = Σx0 : <Zero, Succ> -> (k{EX1_KEY0} x0)\n")));
    let entry = format!("k{EX2_KEY0}");
    let got = encode_text(text.as_bytes(), &entry).unwrap();
    assert_eq!(got.entry, want.entry);
    for (a, b) in got.groups.iter().zip(&want.groups) {
        assert_eq!(a.bytes, b.bytes);
    }
}

#[test]
fn the_text_view_marks_what_bendtt_cannot_write() {
    // One member: type `<A, A, "">` (a repeated label and an empty one),
    // body a free `Var 3`.
    let mut b = vec![0x01, 0, 0, 0, 1, 0x00];
    let enu: Vec<u8> =
        [vec![0x0c, 0, 0, 0, 3], vec![0, 0, 0, 1, b'A'], vec![0, 0, 0, 1, b'A'], vec![0, 0, 0, 0]].concat();
    let type_root = 14u32;
    let body_root = 14 + enu.len() as u32;
    b.extend_from_slice(&type_root.to_be_bytes());
    b.extend_from_slice(&body_root.to_be_bytes());
    b.extend_from_slice(&enu);
    b.extend_from_slice(&[0x00, 0, 0, 0, 3]);
    let g = decode(&b).unwrap();
    let text = form::show(&g);
    assert!(text.contains(" : <A, $[41], $[]> = $free[3]\n"), "{text}");
}

// ---- The type check ----

#[test]
fn the_type_check_gives_the_kernel_answer() {
    let ok = "Id : ∀-A : *1 -> ∀x : A -> A = λ-A => λx => x\n";
    let form = encode_text(ok.as_bytes(), "Id").unwrap();
    assert_eq!(typecheck_form(&decoded(&form)), Ok(()));
    let book = bendtt_check::parse_book(ok.as_bytes()).unwrap();
    assert_eq!(bendtt_check::check_book(&book), Ok(()));

    let bad = "A : *1 = .B\n";
    let form = encode_text(bad.as_bytes(), "A").unwrap();
    let book = bendtt_check::parse_book(bad.as_bytes()).unwrap();
    let kernel = bendtt_check::check_book(&book).unwrap_err();
    let message = kernel.strip_prefix("In A:\n").unwrap().to_string();
    assert_eq!(typecheck_form(&decoded(&form)), Err((0, TypeFail::Kernel { position: 0, message })));
}

#[test]
fn the_type_check_of_the_examples_agrees_with_the_kernel() {
    let text = ex2_text();
    let book = bendtt_check::parse_book(text.as_bytes()).unwrap();
    let form = encode_text(text.as_bytes(), "Nat.double").unwrap();
    assert_eq!(typecheck_form(&decoded(&form)).is_ok(), bendtt_check::check_book(&book).is_ok());
}

#[test]
fn the_type_check_needs_the_named_groups() {
    let g = decode(&bytes(EX2)).unwrap();
    let missing = decode(&bytes(EX1)).unwrap().key(1);
    assert_eq!(form::typecheck(&g, &Stored::new()), Err(TypeFail::Missing(missing)));
}
