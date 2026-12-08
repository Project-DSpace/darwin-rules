//! Helpers of the tests that read vector files: the fields of a JSON value,
//! and the checks of declaration records and tally records.

#![allow(dead_code)]

use serde_json::Value;
use tally::{Declaration, Key, LabelLists, Maps, Mode, RuleSet, RunLabels, U256};

/// A field of an object by any of its spellings: the names are compared
/// with no underscore and in lower case, so `entryKey` and `entry_key` are
/// one name.
pub fn field<'a>(o: &'a Value, names: &[&str]) -> Option<&'a Value> {
    let o = o.as_object()?;
    let norm = |s: &str| s.replace('_', "").to_lowercase();
    let want: Vec<String> = names.iter().map(|n| norm(n)).collect();
    o.iter().find(|(k, _)| want.contains(&norm(k))).map(|(_, v)| v)
}

/// The list of records of a file: the file itself when it is a list, else
/// its first list under one of `names`.
pub fn records<'a>(json: &'a Value, names: &[&str]) -> Vec<&'a Value> {
    if let Some(a) = json.as_array() {
        return a.iter().filter(|v| v.is_object()).collect();
    }
    match field(json, names).and_then(Value::as_array) {
        Some(a) => a.iter().filter(|v| v.is_object()).collect(),
        None => Vec::new(),
    }
}

/// The bytes of a hex text with or without `0x`.
pub fn bytes(v: &Value) -> Vec<u8> {
    let s = v.as_str().unwrap_or_else(|| panic!("a hex text, not {v}"));
    form::unhex(s).unwrap_or_else(|| panic!("hex digits, not {s}"))
}

/// A 32-byte word: 64 hex digits, or a number (decimal text, `0x` hex text
/// of fewer digits, or a JSON number), as a big-endian word.
pub fn word(v: &Value) -> Key {
    number(v).0
}

/// A 20-byte address.
pub fn address(v: &Value) -> [u8; 20] {
    let b = bytes(v);
    b.as_slice().try_into().unwrap_or_else(|_| panic!("20 bytes, not {v}"))
}

/// A 256-bit number: a decimal text, a `0x` hex text or a JSON number.
pub fn number(v: &Value) -> U256 {
    match v {
        Value::Number(n) => {
            U256::from_u128(u128::from(n.as_u64().unwrap_or_else(|| panic!("a whole number, not {n}"))))
        }
        Value::String(s) => {
            if let Some(h) = s.strip_prefix("0x") {
                let b = form::unhex(&format!("{}{h}", if h.len().is_multiple_of(2) { "" } else { "0" }))
                    .unwrap_or_else(|| panic!("hex digits, not {s}"));
                assert!(b.len() <= 32, "a number of at most 32 bytes, not {s}");
                let mut w = [0u8; 32];
                w[32 - b.len()..].copy_from_slice(&b);
                U256(w)
            } else {
                U256::parse(s).unwrap_or_else(|| panic!("a number, not {s}"))
            }
        }
        Value::Bool(b) => U256::from_u128(u128::from(*b)),
        _ => panic!("a number, not {v}"),
    }
}

/// A 64-bit number.
pub fn u64_of(v: &Value) -> u64 {
    number(v).to_u64().unwrap_or_else(|| panic!("a number below 2^64, not {v}"))
}

/// A list of words.
pub fn words(v: &Value) -> Vec<Key> {
    v.as_array().unwrap_or_else(|| panic!("a list, not {v}")).iter().map(word).collect()
}

/// A list of places `[k, q, v]`.
pub fn places(v: &Value) -> Vec<[u32; 3]> {
    v.as_array()
        .unwrap_or_else(|| panic!("a list, not {v}"))
        .iter()
        .map(|e| {
            let e = e.as_array().unwrap_or_else(|| panic!("an entry of three places, not {e}"));
            assert_eq!(e.len(), 3, "an entry of three places");
            [0, 1, 2].map(|i| u32::try_from(u64_of(&e[i])).expect("a place below 2^32"))
        })
        .collect()
}

/// The run labels of an object with the fields `cell`, `end`, `record`,
/// `zero` and `succ`.
pub fn run_labels(v: &Value) -> RunLabels {
    let f = |n: &str| word(field(v, &[n]).unwrap_or_else(|| panic!("the run label {n}")));
    RunLabels { cell: f("cell"), end: f("end"), record: f("record"), zero: f("zero"), succ: f("succ") }
}

/// A mode by its number or its name.
pub fn mode(v: &Value) -> Mode {
    match v {
        Value::String(s) => match s.as_str() {
            "Listed" => Mode::Listed,
            "Capped" => Mode::Capped,
            "CappedByArgument" => Mode::CappedByArgument,
            "Sorted" => Mode::Sorted,
            "BinaryCounts" => Mode::BinaryCounts,
            _ => Mode::from_number(u8::try_from(u64_of(v)).expect("a mode number")).expect("a mode"),
        },
        _ => Mode::from_number(u8::try_from(u64_of(v)).expect("a mode number")).expect("a mode"),
    }
}

/// The group bytes and the key of a declaration record. A record with no
/// key has the key of member 0 of its group.
pub fn group_and_key(r: &Value) -> Option<(Vec<u8>, Key)> {
    let g = bytes(field(r, &["group", "bytes"])?);
    let key = match field(r, &["key"]) {
        Some(k) => word(k),
        None => form::member_key(&form::group_hash(&g), 0),
    };
    Some((g, key))
}

/// The name of a record, or `what` and its index.
pub fn name_of(r: &Value, what: &str, i: usize) -> String {
    field(r, &["name"]).and_then(Value::as_str).map_or_else(|| format!("{what} {i}"), str::to_string)
}

/// Compares each field of a declaration record that it holds with the
/// decoded declaration. Returns the number of fields compared.
pub fn compare_declaration(name: &str, d: &Declaration, r: &Value) -> usize {
    let mut n = 0;
    let mut eq = |what: &str, ok: bool| {
        assert!(ok, "{name}: the field {what} differs from the decoder's");
        n += 1;
    };
    if let Some(v) = field(r, &["entryKey"]) {
        eq("entryKey", word(v) == d.entry_key);
    }
    if let Some(v) = field(r, &["countsKey"]) {
        eq("countsKey", word(v) == d.counts_key);
    }
    if let Some(v) = field(r, &["mode"]) {
        eq("mode", mode(v) == d.mode);
    }
    if let Some(v) = field(r, &["cap"]) {
        eq("cap", number(v) == d.cap);
    }
    if let Some(v) = field(r, &["keepKind"]) {
        eq("keepKind", v.as_bool() == Some(d.keep_kind));
    }
    if let Some(v) = field(r, &["keepQualifier"]) {
        eq("keepQualifier", v.as_bool() == Some(d.keep_qualifier));
    }
    if let Some(v) = field(r, &["kindLabels"]) {
        eq("kindLabels", words(v) == d.kind_labels);
    }
    if let Some(v) = field(r, &["qualifierLabels"]) {
        eq("qualifierLabels", words(v) == d.qualifier_labels);
    }
    if let Some(v) = field(r, &["verdictLabels"]) {
        eq("verdictLabels", words(v) == d.verdict_labels);
    }
    if let Some(v) = field(r, &["runLabels"]) {
        eq("runLabels", run_labels(v) == d.run_labels);
    }
    n
}

/// A rule set for the lists of a declaration, with maps that the present
/// functions do not read: the label hashes as words, no verdict map, and
/// the first verdict label (or 0) as the unruled label.
pub fn rule_set_for(d: &Declaration) -> RuleSet {
    let maps = Maps {
        kind_words: d.kind_labels.clone(),
        qualifier_words: d.qualifier_labels.clone(),
        verdict_labels: Vec::new(),
        outcome_of: Vec::new(),
        unruled_label: d.verdict_labels.first().copied().unwrap_or([0u8; 32]),
    };
    match RuleSet::from_declaration(d, maps.clone(), [0u8; 20], [0u8; 32]) {
        Ok(rs) => rs,
        // An empty verdict list has no label for the unruled label: the
        // lists are taken as they are.
        Err(_) => {
            let mut rs = RuleSet::listed(
                d.entry_key,
                d.run_labels,
                LabelLists {
                    kinds: d.kind_labels.clone(),
                    qualifiers: d.qualifier_labels.clone(),
                    verdicts: d.verdict_labels.clone(),
                },
                maps,
                [0u8; 20],
                [0u8; 32],
            );
            rs.mode = d.mode;
            rs.keep_kind = d.keep_kind;
            rs.keep_qualifier = d.keep_qualifier;
            rs.cap = d.cap;
            rs.counts_key = d.counts_key;
            rs.declaration = d.key;
            rs
        }
    }
}

/// Checks a file of declaration records (`declarations`, or `accepted`)
/// and refused records (`refused`): each accepted group decodes to its
/// fields, and each refused group gives its code. Returns the numbers of
/// accepted and refused records checked.
pub fn check_declaration_file(json: &Value) -> (usize, usize) {
    let mut accepted = 0;
    for (i, r) in records(json, &["declarations", "accepted"]).into_iter().enumerate() {
        let name = name_of(r, "declaration", i);
        let Some((g, key)) = group_and_key(r) else { continue };
        let d = Declaration::decode(&g, key).unwrap_or_else(|e| panic!("{name}: {e}"));
        compare_declaration(&name, &d, r);
        accepted += 1;
    }
    for (i, r) in records(json, &["acceptedEmptyLists"]).into_iter().enumerate() {
        let name = name_of(r, "declaration with an empty list", i);
        let Some((g, key)) = group_and_key(r) else { continue };
        let d = Declaration::decode(&g, key).unwrap_or_else(|e| panic!("{name}: {e}"));
        compare_declaration(&name, &d, r);
        accepted += 1;
    }
    let mut refused = 0;
    for (i, r) in records(json, &["refused"]).into_iter().enumerate() {
        let name = name_of(r, "refused declaration", i);
        let Some((g, key)) = group_and_key(r) else { continue };
        let got = Declaration::decode(&g, key);
        let code = field(r, &["code"]).and_then(Value::as_u64);
        match code {
            Some(c) => assert_eq!(got.err().and_then(|e| e.code()), Some(c as u8), "{name}"),
            None => assert!(got.is_err(), "{name} is refused"),
        }
        refused += 1;
    }
    (accepted, refused)
}

/// Checks a file of tally records (`tallies`) against the declarations of
/// `decls` (records with `name`, `key` and `group`): for each tally, the
/// lists `present` (Bend's `Tally.present`), `encode` and `reference` (the
/// binary-count encoding), each when the record holds it, by places.
/// Returns the number of lists compared.
pub fn check_tally_file(tallies: &Value, decls: &Value) -> usize {
    let mut by_name = std::collections::HashMap::new();
    for (i, r) in records(decls, &["declarations", "accepted"])
        .into_iter()
        .chain(records(decls, &["acceptedEmptyLists"]))
        .enumerate()
    {
        let Some((g, key)) = group_and_key(r) else { continue };
        let d = Declaration::decode(&g, key).unwrap_or_else(|e| panic!("declaration {i}: {e}"));
        by_name.insert(name_of(r, "declaration", i), d.clone());
        by_name.insert(format!("0x{}", form::hex(&key)), d);
    }
    let mut lists = 0;
    for (i, t) in records(tallies, &["tallies", "vectors"]).into_iter().enumerate() {
        let name = name_of(t, "tally", i);
        let reference = field(t, &["declaration", "decl"]).expect("a tally names its declaration");
        let d = match reference {
            Value::String(s) => by_name.get(s).or_else(|| by_name.get(&s.to_lowercase())),
            _ => None,
        }
        .unwrap_or_else(|| panic!("{name}: the declaration {reference} is in the declarations"));
        let rs = rule_set_for(d);
        let argument = field(t, &["argument"]).map_or(U256::ZERO, number);
        let counts: Vec<u64> =
            field(t, &["counts"]).and_then(Value::as_array).expect("counts").iter().map(u64_of).collect();
        if let Some(p) = field(t, &["present"]).filter(|v| v.is_array()) {
            let got = tally::present_places(&rs, &argument, &counts).unwrap_or_else(|e| panic!("{name}: {e}"));
            assert_eq!(got, places(p), "{name}: present");
            lists += 1;
        }
        for k in ["encode", "reference"] {
            if let Some(p) = field(t, &[k]).filter(|v| v.is_array()) {
                let got =
                    tally::encode_counts_places(&rs, &argument, &counts).unwrap_or_else(|e| panic!("{name}: {e}"));
                assert_eq!(got, places(p), "{name}: {k}");
                lists += 1;
            }
        }
    }
    lists
}
