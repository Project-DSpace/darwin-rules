//! The worked examples 3 and 4 of `FORMAT.md` section 16 and the refusals
//! of section 16.7: the encoder gives the groups of the books, and the
//! decoder gives the fields and the refusal codes that the document gives.
//! The values are in `tests/fixtures/format-examples.json`, copied from
//! `FORMAT.md`; when the crate sits in this repository, a test also reads
//! `FORMAT.md` and finds each copied value in it.

mod common;

use common::{compare_declaration, field, word};
use serde_json::Value;
use tally::{DeclError, Declaration, Key, Maps, Mode, RuleSet, U256};

fn fixture() -> Value {
    serde_json::from_str(include_str!("fixtures/format-examples.json")).expect("the fixture is JSON")
}

fn text(v: &Value, name: &str) -> String {
    field(v, &[name]).and_then(Value::as_str).unwrap_or_else(|| panic!("the field {name}")).to_string()
}

fn hex_of(v: &Value, name: &str) -> Vec<u8> {
    form::unhex(&text(v, name)).expect("hex digits")
}

fn key_of(v: &Value, name: &str) -> Key {
    hex_of(v, name).try_into().expect("32 bytes")
}

/// The group of the entry `entry` of a book: the last group of its form.
fn group_of(book: &str, entry: &str) -> Vec<u8> {
    let f = form::encode_text(book.as_bytes(), entry).unwrap_or_else(|e| panic!("{entry}: {e:?}"));
    f.groups.last().expect("a form has a group").bytes.clone()
}

/// The text of the book with `from` replaced by `to` once, in the
/// definition that starts with `def` only.
fn changed(book: &str, def: &str, from: &str, to: &str) -> String {
    let at = book.find(def).unwrap_or_else(|| panic!("the definition {def}"));
    let (head, tail) = book.split_at(at);
    let end = tail[def.len()..].find("\n\n").map_or(tail.len(), |i| i + def.len());
    let (body, rest) = tail.split_at(end);
    assert!(body.contains(from), "{def} holds {from}");
    format!("{head}{}{rest}", body.replacen(from, to, 1))
}

fn refused(group: &[u8]) -> Option<u8> {
    Declaration::decode(group, [0u8; 32]).err().and_then(|e| e.code())
}

#[test]
fn example_3_decodes_to_its_fields() {
    let f = fixture();
    let ex = &f["exD"];
    let g = hex_of(ex, "group");
    assert_eq!(g.len(), 1435);
    assert_eq!(form::group_hash(&g), key_of(ex, "groupHash"));
    let key = key_of(ex, "key");
    assert_eq!(form::member_key(&form::group_hash(&g), 0), key);
    let d = Declaration::decode(&g, key).unwrap();
    assert_eq!(d.key, key);
    assert_eq!(d.mode, Mode::Capped);
    assert_eq!(d.cap, U256::from_u128(1));
    assert_eq!(d.counts_key, [0u8; 32]);
    assert_eq!(d.entry_key, key_of(ex, "runKey"));
    assert_eq!(compare_declaration("Ex.D", &d, ex), 10);
    // Each label hash is keccak256 of the label's bytes.
    let names: Vec<Key> = ex["verdictNames"]
        .as_array()
        .unwrap()
        .iter()
        .map(|n| form::keccak256(n.as_str().unwrap().as_bytes()))
        .collect();
    assert_eq!(names, d.verdict_labels);
    assert_eq!(d.run_labels.record, form::keccak256(b"Rec.Row"));
}

#[test]
fn example_4_decodes_to_its_fields() {
    let f = fixture();
    let ex = &f["exD2"];
    let g = hex_of(ex, "group");
    assert_eq!(g.len(), 1533);
    assert_eq!(form::group_hash(&g), key_of(ex, "groupHash"));
    let d = Declaration::decode(&g, key_of(ex, "key")).unwrap();
    assert_eq!(d.mode, Mode::BinaryCounts);
    assert_eq!(d.cap, U256::ZERO);
    assert_eq!(d.counts_key, key_of(ex, "runCountsKey"));
    assert!(!d.keep_qualifier);
    assert_eq!(compare_declaration("Ex.D2", &d, ex), 10);
}

#[test]
fn the_books_give_the_groups() {
    let f = fixture();
    let book3 = text(&f["exD"], "book");
    assert_eq!(group_of(&book3, "Ex.run"), hex_of(&f["exD"], "runGroup"));
    assert_eq!(group_of(&book3, "Ex.D"), hex_of(&f["exD"], "group"));
    let book4 = text(&f["exD2"], "book");
    assert_eq!(group_of(&book4, "Ex.D2"), hex_of(&f["exD2"], "group"));
    assert_eq!(form::group_hash(&group_of(&book4, "Ex.run_counts")), key_of(&f["exD2"], "runCountsGroupHash"));
}

#[test]
fn the_refusals_of_section_16_7() {
    let f = fixture();
    let book3 = text(&f["exD"], "book");
    let book4 = text(&f["exD2"], "book");
    let given = f["refused"].as_array().unwrap();
    let hash_of = |i: usize| -> Key { word(&Value::String(format!("0x{}", text(&given[i], "groupHash")))) };

    // Code 4: the verdict list Mark.A, Mark.B, Mark.B, Mark.D.
    let g = group_of(&changed(&book3, "Ex.D :", "(.Mark.C, ())", "(.Mark.B, ())"), "Ex.D");
    assert_eq!((g.len(), form::group_hash(&g)), (1435, hash_of(0)));
    assert_eq!(refused(&g), Some(4));

    // Code 2: field 3 (.Tally.Listed, ()).
    let g = group_of(
        &changed(&book3, "Ex.D :", "(.Tally.Capped, ((.Succ, ((.Zero, ()), ())), ()))", "(.Tally.Listed, ())"),
        "Ex.D",
    );
    assert_eq!((g.len(), form::group_hash(&g)), (1363, hash_of(1)));
    assert_eq!(refused(&g), Some(2));

    // Code 6: Ex.D2 with one qualifier, three verdicts and both fields kept.
    let b = changed(
        &book4,
        "Ex.D2 :",
        "((.Con, ((.Shade.Light, ()), ((.Con, ((.Shade.Dark, ()), ((.Nil, ()), ()))), ()))), ",
        "((.Con, ((.Shade.Light, ()), ((.Nil, ()), ()))), ",
    );
    let b = changed(
        &b,
        "Ex.D2 :",
        "((.Con, ((.Mark.C, ()), ((.Con, ((.Mark.D, ()), ((.Nil, ()), ()))), ()))), ())",
        "((.Con, ((.Mark.C, ()), ((.Nil, ()), ()))), ())",
    );
    let b = changed(&b, "Ex.D2 :", "((.True, ()), ((.False, ()), ()))", "((.True, ()), ((.True, ()), ()))");
    let g = group_of(&b, "Ex.D2");
    assert_eq!((g.len(), form::group_hash(&g)), (1382, hash_of(2)));
    assert_eq!(refused(&g), Some(6));
}

#[test]
fn the_refusals_that_follow_from_the_checks() {
    let f = fixture();
    let book4 = text(&f["exD2"], "book");
    // Code 5: a counts entry in the capped mode.
    let b = changed(
        &book4,
        "Ex.D :",
        "(.Tally.NoCounts, ())",
        "(.Tally.CountsRun, (λx0 => λx1 => (Ex.run_counts x0 x1), ()))",
    );
    assert_eq!(refused(&group_of(&b, "Ex.D")), Some(5));
    // Code 5: the binary-count mode with no counts entry.
    let b = changed(
        &book4,
        "Ex.D2 :",
        "(.Tally.CountsRun, (λx0 => λx1 => (Ex.run_counts x0 x1), ()))",
        "(.Tally.NoCounts, ())",
    );
    assert_eq!(refused(&group_of(&b, "Ex.D2")), Some(5));
    // Code 2: a seventh field.
    let last = "((.Succ, ((.Zero, ()), ())), ()))), ())";
    let b = changed(&book4, "Ex.D :", last, "((.Succ, ((.Zero, ()), ())), ()))), ((.Unit, ()), ()))");
    assert_eq!(refused(&group_of(&b, "Ex.D")), Some(2));
    // Code 3: the kind list with the cell label Cons in place of Con.
    let b = changed(&book4, "Ex.D :", "(.Con, ((.Color.Red", "(.Cons, ((.Color.Red");
    let b = changed(&b, "Ex.D :", "(.Con, ((.Color.Green", "(.Cons, ((.Color.Green");
    assert_eq!(refused(&group_of(&b, "Ex.D")), Some(3));
    // Code 3: the number of the cap with another zero label.
    let b =
        changed(&book4, "Ex.D :", "((.Tally.Capped, ((.Succ, ((.Zero, ())", "((.Tally.Capped, ((.Succ, ((.Nada, ())");
    assert_eq!(refused(&group_of(&b, "Ex.D")), Some(3));
    // Code 3 before code 4: a cell label that differs and a label two times.
    let b = changed(&book4, "Ex.D :", "(.Con, ((.Color.Red", "(.Cons, ((.Color.Red");
    let b = changed(&b, "Ex.D :", "(.Mark.C, ())", "(.Mark.B, ())");
    assert_eq!(refused(&group_of(&b, "Ex.D")), Some(3));
    // Code 2: a list cell with one field (the cell of Mark.D has no tail).
    let b = changed(
        &book4,
        "Ex.D :",
        "((.Con, ((.Mark.D, ()), ((.Nil, ()), ()))), ())",
        "((.Con, ((.Mark.D, ()), ())), ())",
    );
    assert_eq!(refused(&group_of(&b, "Ex.D")), Some(2));
    // Code 2: a reference to a member of the same group (tag 0x13) as the
    // entry.
    let b = changed(&book4, "Ex.D :", "(Ex.run x0 x1)", "(Ex.D x0 x1)");
    assert_eq!(refused(&group_of(&b, "Ex.D")), Some(2));
    // Code 2: a projection value that is not True or False.
    let b = changed(&book4, "Ex.D :", "((.Tally.Projection, ((.True, ())", "((.Tally.Projection, ((.Yes, ())");
    assert_eq!(refused(&group_of(&b, "Ex.D")), Some(2));
    // Code 2 before code 5: a layout fault in a declaration that also has a
    // counts entry in the capped mode.
    let b = changed(
        &book4,
        "Ex.D :",
        "(.Tally.NoCounts, ())",
        "(.Tally.CountsRun, (λx0 => λx1 => (Ex.run_counts x0 x1), ()))",
    );
    let b = changed(&b, "Ex.D :", last, "((.Succ, ((.Zero, ()), ())), ()))), ((.Unit, ()), ()))");
    assert_eq!(refused(&group_of(&b, "Ex.D")), Some(2));
    // Empty lists and a cap of 0 are accepted.
    let b = changed(
        &book4,
        "Ex.D :",
        "((.Tally.Capped, ((.Succ, ((.Zero, ()), ())), ()))",
        "((.Tally.Capped, ((.Zero, ()), ()))",
    );
    let b = changed(&b, "Ex.D :", "((.Con, ((.Shade.Light, ()), ((.Nil, ()), ()))), ", "((.Nil, ()), ");
    let d = Declaration::decode(&group_of(&b, "Ex.D"), [0u8; 32]).unwrap();
    assert_eq!(d.cap, U256::ZERO);
    assert!(d.qualifier_labels.is_empty());
}

#[test]
fn a_group_of_two_members_and_bytes_that_are_not_a_group() {
    let f = fixture();
    let d = hex_of(&f["exD"], "group");
    let run = hex_of(&f["exD"], "runGroup");
    // Member 0 is Ex.D, member 1 is Ex.run's member: the nodes do not
    // change, because a child distance is relative; the offsets of the
    // member entries move by the 9 bytes of the second entry.
    let at = |g: &[u8], o: usize| u32::from_be_bytes([g[o], g[o + 1], g[o + 2], g[o + 3]]) as usize;
    let d_nodes = &d[14..];
    let run_nodes = &run[14..];
    let mut g = vec![0x01, 0, 0, 0, 2];
    g.push(d[5]);
    g.extend_from_slice(&((at(&d, 6) + 9) as u32).to_be_bytes());
    g.extend_from_slice(&((at(&d, 10) + 9) as u32).to_be_bytes());
    let base = 23 + d_nodes.len();
    g.push(run[5]);
    g.extend_from_slice(&((base + at(&run, 6) - 14) as u32).to_be_bytes());
    g.extend_from_slice(&((base + at(&run, 10) - 14) as u32).to_be_bytes());
    g.extend_from_slice(d_nodes);
    g.extend_from_slice(run_nodes);
    assert!(form::decode(&g).is_ok(), "the group of two members decodes");
    assert_eq!(refused(&g), Some(1));
    assert!(matches!(Declaration::decode(&[0x02], [0u8; 32]), Err(DeclError::NotAGroup(_))));
    assert!(matches!(Declaration::decode(&d[..d.len() - 1], [0u8; 32]), Err(DeclError::NotAGroup(_))));
}

#[test]
fn rule_sets_of_the_examples() {
    let f = fixture();
    let ex = &f["exD"];
    let d = Declaration::decode(&hex_of(ex, "group"), key_of(ex, "key")).unwrap();
    let words = |names: &[&str]| names.iter().map(|n| form::keccak256(n.as_bytes())).collect::<Vec<_>>();
    let v = d.verdict_labels.clone();
    let maps = Maps {
        kind_words: words(&["Red", "Green"]),
        qualifier_words: words(&["Light"]),
        verdict_labels: vec![v[0], v[1], v[2]],
        outcome_of: vec![1, 2, 3],
        unruled_label: v[3],
    };
    let rs = RuleSet::from_declaration(&d, maps.clone(), [0xee; 20], [0xcc; 32]).unwrap();
    assert_eq!(rs.reading_of, [4, 1, 2, 3]);
    assert_eq!(rs.cap, U256::from_u128(1));
    assert_eq!(rs.declaration, d.key);
    let code = rs.code().unwrap();
    assert_eq!(code.len(), 420 + 32 * (2 + 1 + 4 + 2 + 1 + 3) + 3);
    assert_eq!(RuleSet::from_code(&code).unwrap(), rs);
    // The checks 5 and 6 of makeRuleSet, in their order.
    let other = form::keccak256(b"Other");
    let bad = Maps { verdict_labels: vec![v[0], other], ..maps.clone() };
    assert_eq!(
        RuleSet::from_declaration(&d, bad, [0; 20], [0; 32]),
        Err(tally::RuleSetError::LabelNotInDeclaration(other))
    );
    let bad = Maps { unruled_label: other, ..maps.clone() };
    assert_eq!(
        RuleSet::from_declaration(&d, bad, [0; 20], [0; 32]),
        Err(tally::RuleSetError::LabelNotInDeclaration(other))
    );
    let bad = Maps { kind_words: words(&["Red"]), qualifier_words: vec![], ..maps.clone() };
    assert_eq!(RuleSet::from_declaration(&d, bad, [0; 20], [0; 32]), Err(tally::RuleSetError::BadMaps(1)));
    let bad = Maps { qualifier_words: vec![], ..maps.clone() };
    assert_eq!(RuleSet::from_declaration(&d, bad, [0; 20], [0; 32]), Err(tally::RuleSetError::BadMaps(2)));
    // In the binary-count mode the run uses the counts entry and the
    // argument 0.
    let ex2 = &f["exD2"];
    let d2 = Declaration::decode(&hex_of(ex2, "group"), key_of(ex2, "key")).unwrap();
    let maps2 = Maps { qualifier_words: words(&["Light", "Dark"]), ..maps };
    let rs2 = RuleSet::from_declaration(&d2, maps2, [0xee; 20], [0xcc; 32]).unwrap();
    assert_eq!(rs2.cap, U256::ZERO);
    assert_eq!(tally::run_inputs(&rs2, &U256::from_u128(6)), (d2.counts_key, U256::ZERO));
    assert_eq!(tally::run_inputs(&rs, &U256::from_u128(6)), (d.entry_key, U256::from_u128(6)));
}

#[test]
fn the_copied_values_are_in_format_md() {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../FORMAT.md");
    let Ok(doc) = std::fs::read_to_string(&path) else {
        println!("FORMAT.md is not next to this crate: the copied values are not compared with it");
        return;
    };
    let f = fixture();
    for ex in ["exD", "exD2"] {
        for name in ["group", "groupHash", "key"] {
            assert!(doc.contains(&text(&f[ex], name)), "{ex}.{name} is in FORMAT.md");
        }
    }
    // The book of example 3, and the two definitions that example 4 adds.
    let book3 = text(&f["exD"], "book");
    assert!(doc.contains(&book3), "the book of example 3 is in FORMAT.md");
    let book4 = text(&f["exD2"], "book");
    let added = &book4[book4.find("Ex.run_counts :").expect("Ex.run_counts")..];
    assert!(doc.contains(added), "the definitions of example 4 are in FORMAT.md");
    for r in f["refused"].as_array().unwrap() {
        assert!(doc.contains(&text(r, "groupHash")));
    }
}
