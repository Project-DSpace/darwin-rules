//! Writes `vectors/tally.json` to the standard output: the bytes of the
//! tally judge for fixed inputs (`STEPS.md` section 13, `FORMAT.md` sections
//! 16 to 18). `scripts/vectors.sh` runs it.
//!
//!   cargo run --release -p tally --example tally_vectors [-- <generic.json>]
//!
//! With a file of generic declarations and tallies (the records
//! `declarations`, `acceptedEmptyLists`, `refused` and `tallies`), the
//! vectors also hold those declarations, decoded here, and those tallies.
//!
//! Every hash, key, address and byte string is `0x` and lowercase hex
//! digits. Every number that can be above 2^53 is a decimal text; places,
//! widths, modes and codes are JSON numbers.

use serde_json::{Map, Value, json};
use tally::{
    Args, Declaration, FeePlan, GasTable, Key, LabelLists, Maps, MeasuredCalls, Mode, PackedPart, RuleSet, RunLabels,
    U256,
};

const FIXTURE: &str = include_str!("../tests/fixtures/format-examples.json");

/// The longest list that the file writes out: a size of this file, not a
/// limit of the format.
const LIST_BUDGET: u128 = 1024;

/// The largest number of parts of the sample of plans: a sample, not a
/// limit.
const PLAN_N_MAX: u64 = 2_000_000;

fn hx(b: &[u8]) -> Value {
    Value::String(format!("0x{}", form::hex(b)))
}

/// The decimal digits of a 256-bit number.
fn dec(n: &U256) -> String {
    let mut digits = Vec::new();
    let mut x = n.0;
    loop {
        let mut rem = 0u32;
        for b in x.iter_mut() {
            let cur = (rem << 8) | u32::from(*b);
            *b = (cur / 10) as u8;
            rem = cur % 10;
        }
        digits.push(b'0' + rem as u8);
        if x.iter().all(|&b| b == 0) {
            break;
        }
    }
    digits.reverse();
    String::from_utf8(digits).expect("digits")
}

fn d64(n: u64) -> Value {
    Value::String(n.to_string())
}

fn d256(n: &U256) -> Value {
    Value::String(dec(n))
}

fn keys(ks: &[Key]) -> Value {
    Value::Array(ks.iter().map(|k| hx(k)).collect())
}

fn run_labels(r: &RunLabels) -> Value {
    json!({"cell": hx(&r.cell), "end": hx(&r.end), "record": hx(&r.record), "zero": hx(&r.zero), "succ": hx(&r.succ)})
}

fn gas_json(g: &GasTable) -> Value {
    let mut m = Map::new();
    for (name, v) in GasTable::NAMES.iter().zip(g.fields()) {
        m.insert((*name).to_string(), d64(v));
    }
    Value::Object(m)
}

fn places(p: &[[u32; 3]]) -> Value {
    Value::Array(p.iter().map(|e| json!([e[0], e[1], e[2]])).collect())
}

fn h(s: &str) -> Key {
    form::keccak256(s.as_bytes())
}

/// The text of the book with `from` replaced by `to` once, in the
/// definition that starts with `def` only.
fn changed(book: &str, def: &str, from: &str, to: &str) -> String {
    let at = book.find(def).expect("the definition");
    let (head, tail) = book.split_at(at);
    let end = tail[def.len()..].find("\n\n").map_or(tail.len(), |i| i + def.len());
    let (body, rest) = tail.split_at(end);
    assert!(body.contains(from), "{def} holds {from}");
    format!("{head}{}{rest}", body.replacen(from, to, 1))
}

fn group_of(book: &str, entry: &str) -> Vec<u8> {
    let f = form::encode_text(book.as_bytes(), entry).expect("the book encodes");
    f.groups.last().expect("a group").bytes.clone()
}

fn decl_json(name: &str, group: &[u8], d: &Declaration) -> Value {
    json!({
        "name": name,
        "key": hx(&d.key),
        "group": hx(group),
        "entryKey": hx(&d.entry_key),
        "countsKey": hx(&d.counts_key),
        "mode": d.mode.number(),
        "cap": d256(&d.cap),
        "keepKind": d.keep_kind,
        "keepQualifier": d.keep_qualifier,
        "kindLabels": keys(&d.kind_labels),
        "qualifierLabels": keys(&d.qualifier_labels),
        "verdictLabels": keys(&d.verdict_labels),
        "runLabels": run_labels(&d.run_labels),
    })
}

/// The fixed addresses and code hash of the vectors.
struct Fixed {
    factory: [u8; 20],
    implementation: [u8; 20],
    evaluator: [u8; 20],
    code_hash: Key,
}

/// The maps of a declaration: the given words, verdict labels 1 to 3 (when
/// the list has them) read as `Yes`, `No` and `Void`, and verdict label 0 as
/// the unruled label.
fn maps_for(d: &Declaration, kind_words: Vec<Key>, qualifier_words: Vec<Key>) -> Maps {
    let v = &d.verdict_labels;
    let ruled: Vec<Key> = v.iter().skip(1).take(3).copied().collect();
    let outcome_of = (1..=ruled.len() as u8).collect();
    Maps {
        kind_words,
        qualifier_words,
        verdict_labels: ruled,
        outcome_of,
        unruled_label: v.first().copied().unwrap_or([0u8; 32]),
    }
}

struct Named {
    name: String,
    rs: RuleSet,
}

fn rule_set_json(n: &Named, decl: Option<&str>, f: &Fixed) -> Value {
    let rs = &n.rs;
    let code = rs.code().expect("the rule set has a code");
    let mut v = json!({
        "name": n.name,
        "declaration": decl,
        "maps": {
            "kindWords": keys(&rs.maps.kind_words),
            "qualifierWords": keys(&rs.maps.qualifier_words),
            "verdictLabels": keys(&rs.maps.verdict_labels),
            "outcomeOf": rs.maps.outcome_of.iter().map(|&o| json!(o)).collect::<Vec<_>>(),
            "unruledLabel": hx(&rs.maps.unruled_label),
        },
        "evaluator": hx(&rs.evaluator),
        "evaluatorCodeHash": hx(&rs.evaluator_code_hash),
        "factory": hx(&f.factory),
        "readingOf": rs.reading_of.to_vec(),
        "code": hx(&code),
        "address": hx(&tally::rule_set_address(&f.factory, &code)),
    });
    if decl.is_none() {
        v["listed"] = json!({
            "entryKey": hx(&rs.entry_key),
            "runLabels": run_labels(&rs.run_labels),
            "kinds": keys(&rs.lists.kinds),
            "qualifiers": keys(&rs.lists.qualifiers),
            "verdicts": keys(&rs.lists.verdicts),
        });
    }
    v
}

fn tally_json(name: &str, n: &Named, argument: &U256, counts: &[u64], f: &Fixed) -> Value {
    let rs = &n.rs;
    let address = rs.address(&f.factory).expect("an address");
    let m = tally::size(rs, argument, counts).expect("a size");
    let mut v = json!({
        "name": name,
        "ruleSet": n.name,
        "argument": d256(argument),
        "counts": counts.iter().map(|&c| d64(c)).collect::<Vec<_>>(),
        "m": d256(&m),
        "answerWords": Value::String(tally::answer_words(rs, argument, counts).expect("words").to_string()),
        "listHash": hx(&tally::list_hash(&address, argument, counts)),
    });
    let (entry, run_argument) = tally::run_inputs(rs, argument);
    v["runEntryKey"] = hx(&entry);
    v["runArgument"] = d256(&run_argument);
    // The list of Bend's Tally.present: its length is m in every mode but
    // BinaryCounts, where it is the length of the sorted list.
    let mut sorted = rs.clone();
    if sorted.mode == Mode::BinaryCounts {
        sorted.mode = Mode::Sorted;
    }
    let present_len = tally::size(&sorted, argument, counts).expect("a size");
    if present_len <= U256::from_u128(LIST_BUDGET) {
        v["present"] = places(&tally::present_places(rs, argument, counts).expect("present"));
    }
    if m <= U256::from_u128(LIST_BUDGET) {
        v["presented"] = places(&tally::presented_places(rs, argument, counts).expect("presented"));
        let labels = tally::presented(rs, argument, counts).expect("presented");
        v["memoKey"] = hx(&tally::memo_key(
            &rs.evaluator,
            &rs.evaluator_code_hash,
            &entry,
            &run_argument,
            &rs.run_labels,
            &labels,
        ));
    }
    v
}

fn part_json(p: &PackedPart) -> Value {
    json!({"pools": hx(&p.pools), "id": d256(&p.id), "claim": hx(&p.claim), "kind": p.kind, "qualifier": p.qualifier})
}

/// The gas tables of the plans: figures chosen for the vectors.
fn gas_tables() -> Vec<(&'static str, GasTable, Vec<u64>)> {
    let base = GasTable {
        read_part: 23_192,
        class_word_touched: 5_000,
        class_word_first: 20_000,
        read_call: 60_000,
        read_call_min_parts: 0,
        evaluate_fixed: 134_613,
        evaluate_step: 3_716,
        memo_hit: 100_000,
        begin: 361_000,
        answer_word: 22_100,
        step: 2_572,
        step_call: 192_695,
        step_call_min_steps: 0,
        forward: 138_996,
        forward_in_call: 88_481,
        memo_check_entry: 200,
        memo_check_max_entries: 0,
    };
    let heavy = GasTable { read_part: 1_000_000, step: 1_000_000, read_call: 400_000, step_call: 400_000, ..base };
    let free = GasTable { read_part: 0, step: 0, ..base };
    vec![
        ("figures", base, vec![32_000_000, 16_000_000]),
        ("heavy", heavy, vec![32_000_000]),
        ("free slopes", free, vec![32_000_000]),
    ]
}

/// The sample of `n` of the plans for `L` parts a read call: 0, 1 and 2;
/// `k × L − 1`, `k × L` and `k × L + 1` for `k` from 1 to 10, for 100 and
/// 1,000, and for the largest `k` with `k × L` at most 2,000,000; the
/// edges where `n ≥ c_r²` stops holding; and 2,000,000.
fn sample(l: u64) -> Vec<u64> {
    let mut ns = vec![0u64, 1, 2, PLAN_N_MAX];
    if l != u64::MAX && l > 0 {
        let mut ks: Vec<u64> = (1..=10).chain([100, 1_000, PLAN_N_MAX / l]).collect();
        // The first c_r = c whose first n, (c − 1) × L + 1, is below c².
        if let Some(c) = (2..=PLAN_N_MAX / l + 2).find(|&c| (c - 1) * l + 1 < c * c) {
            ks.extend([c - 2, c - 1, c]);
        }
        for k in ks {
            let e = k.saturating_mul(l);
            ns.extend([e.saturating_sub(1), e, e.saturating_add(1)]);
        }
    } else {
        ns.extend([1_000, 1_000_000]);
    }
    ns.retain(|&n| n <= PLAN_N_MAX);
    ns.sort_unstable();
    ns.dedup();
    ns
}

/// The call plan of a gas table, a gas limit and a count of class words for
/// each `n` of `ns`, with no measured call sizes.
fn plan_json(name: &str, gas: &GasTable, limit: u64, words: u64, ns: Vec<u64>) -> Value {
    let none = MeasuredCalls::default();
    let rows: Vec<Value> = ns
        .into_iter()
        .map(|n| {
            let p = FeePlan::new(n, words, gas, limit, &none);
            json!({
                "n": d64(n),
                "readCalls": d64(p.read_calls),
                "partsPerCall": d64(p.parts_per_call),
                "readCallMinParts": d64(p.read_call_min_parts),
                "stepsPerCallMax": d64(p.steps_per_call_max),
                "stepCallMinSteps": d64(p.step_call_min_steps),
            })
        })
        .collect();
    json!({
        "gasName": name,
        "gas": gas_json(gas),
        "gasLimit": d64(limit),
        "classWords": d64(words),
        "readPartsMax": d64(tally::read_parts_max(words, gas, limit, None)),
        "stepsMax": d64(tally::steps_max(gas, limit, None)),
        "rows": Value::Array(rows),
    })
}

fn plans() -> Value {
    let mut out = Vec::new();
    for (name, gas, limits) in gas_tables() {
        for limit in limits {
            for words in [2u64, 3, 10] {
                let l = tally::read_parts_max(words, &gas, limit, None);
                out.push(plan_json(name, &gas, limit, words, sample(l)));
            }
        }
    }
    // Limits below the fixed gas of a read call and of a step call (L 0 and
    // L_s 0), and below the fixed gas of a step call only (L 1 and L_s 0).
    let (_, base, _) = gas_tables().remove(0);
    for limit in [59_999u64, 150_000] {
        out.push(plan_json("figures", &base, limit, 2, vec![0, 1, 2]));
    }
    Value::Array(out)
}

fn main() {
    let fixture: Value = serde_json::from_str(FIXTURE).expect("the fixture is JSON");
    let generic: Option<Value> = std::env::args().nth(1).map(|p| {
        let t = std::fs::read_to_string(&p).unwrap_or_else(|e| panic!("{p}: {e}"));
        serde_json::from_str(&t).unwrap_or_else(|e| panic!("{p}: {e}"))
    });
    let f = Fixed {
        factory: [0x5a; 20],
        implementation: [0x1e; 20],
        evaluator: [0xe0; 20],
        code_hash: h("the code of an evaluator"),
    };
    let text = |v: &Value, k: &str| v[k].as_str().expect("a text").to_string();
    let book3 = text(&fixture["exD"], "book");
    let book4 = text(&fixture["exD2"], "book");

    // ---------------------------------------------------------- declarations
    let capped_field = "((.Tally.Capped, ((.Succ, ((.Zero, ()), ())), ()))";
    let three = "((.Tally.Capped, ((.Succ, ((.Succ, ((.Succ, ((.Zero, ()), ())), ())), ())), ()))";
    let variants: [(&str, String, &str); 7] = [
        ("Ex.D", book3.clone(), "Ex.D"),
        ("Ex.D2", book4.clone(), "Ex.D2"),
        ("Ex.D sorted", changed(&book3, "Ex.D :", capped_field, "((.Tally.Sorted, ())"), "Ex.D"),
        (
            "Ex.D capped by the argument",
            changed(&book3, "Ex.D :", capped_field, "((.Tally.CappedByArgument, ())"),
            "Ex.D",
        ),
        ("Ex.D capped at 3", changed(&book3, "Ex.D :", capped_field, three), "Ex.D"),
        (
            "Ex.D sorted, kind not kept",
            changed(
                &changed(&book3, "Ex.D :", capped_field, "((.Tally.Sorted, ())"),
                "Ex.D :",
                "((.Tally.Projection, ((.True, ())",
                "((.Tally.Projection, ((.False, ())",
            ),
            "Ex.D",
        ),
        (
            "Ex.D2 both kept",
            changed(&book4, "Ex.D2 :", "((.True, ()), ((.False, ()), ()))", "((.True, ()), ((.True, ()), ()))"),
            "Ex.D2",
        ),
    ];
    let mut declarations = Vec::new();
    let mut named: Vec<(Named, Declaration)> = Vec::new();
    let kind_words = vec![h("Red"), h("Green")];
    for (name, book, entry) in &variants {
        let g = group_of(book, entry);
        let key = form::member_key(&form::group_hash(&g), 0);
        let d = Declaration::decode(&g, key).expect("the variant decodes");
        declarations.push(decl_json(name, &g, &d));
        let qualifier_words: Vec<Key> =
            if d.qualifier_labels.len() == 2 { vec![h("Light"), h("Dark")] } else { vec![h("Light")] };
        let maps = maps_for(&d, kind_words.clone(), qualifier_words);
        let rs = RuleSet::from_declaration(&d, maps, f.evaluator, f.code_hash).expect("a rule set");
        named.push((Named { name: name.to_string(), rs }, d));
    }
    let mut refused = Vec::new();
    let mut refuse = |name: &str, g: Vec<u8>| {
        let key = form::member_key(&form::group_hash(&g), 0);
        let code = Declaration::decode(&g, key).err().map(|e| e.code());
        let code = code.expect("refused");
        refused.push(json!({"name": name, "key": hx(&key), "group": hx(&g), "code": code}));
    };
    refuse(
        "Ex.D with a label two times",
        group_of(&changed(&book3, "Ex.D :", "(.Mark.C, ())", "(.Mark.B, ())"), "Ex.D"),
    );
    refuse(
        "Ex.D with the mode Tally.Listed",
        group_of(&changed(&book3, "Ex.D :", &capped_field[1..], "(.Tally.Listed, ())"), "Ex.D"),
    );
    refuse(
        "Ex.D with a counts entry",
        group_of(
            &changed(
                &book4,
                "Ex.D :",
                "(.Tally.NoCounts, ())",
                "(.Tally.CountsRun, (λx0 => λx1 => (Ex.run_counts x0 x1), ()))",
            ),
            "Ex.D",
        ),
    );
    refuse(
        "Ex.D2 with three verdicts",
        group_of(
            &changed(
                &book4,
                "Ex.D2 :",
                "((.Con, ((.Mark.C, ()), ((.Con, ((.Mark.D, ()), ((.Nil, ()), ()))), ()))), ())",
                "((.Con, ((.Mark.C, ()), ((.Nil, ()), ()))), ())",
            ),
            "Ex.D2",
        ),
    );
    refuse(
        "Ex.D with a seventh field",
        group_of(
            &changed(
                &book3,
                "Ex.D :",
                "((.Succ, ((.Zero, ()), ())), ()))), ())",
                "((.Succ, ((.Zero, ()), ())), ()))), ((.Unit, ()), ()))",
            ),
            "Ex.D",
        ),
    );
    refuse(
        "Ex.D with the cell label Cons",
        group_of(
            &changed(
                &changed(&book3, "Ex.D :", "(.Con, ((.Color.Red", "(.Cons, ((.Color.Red"),
                "Ex.D :",
                "(.Con, ((.Color.Green",
                "(.Cons, ((.Color.Green",
            ),
            "Ex.D",
        ),
    );

    // Generic declarations from the file of the argument, decoded here.
    let mut generic_decls: Vec<(Named, Declaration)> = Vec::new();
    if let Some(gj) = &generic {
        for list in ["declarations", "acceptedEmptyLists"] {
            for r in gj[list].as_array().map(Vec::as_slice).unwrap_or(&[]) {
                let name = r["name"].as_str().expect("a name").to_string();
                let g = form::unhex(r["group"].as_str().expect("a group")).expect("hex");
                let key = form::member_key(&form::group_hash(&g), 0);
                let d = Declaration::decode(&g, key).unwrap_or_else(|e| panic!("{name}: {e}"));
                declarations.push(decl_json(&name, &g, &d));
                let maps = maps_for(&d, d.kind_labels.clone(), d.qualifier_labels.clone());
                if let Ok(rs) = RuleSet::from_declaration(&d, maps, f.evaluator, f.code_hash) {
                    generic_decls.push((Named { name, rs }, d));
                }
            }
        }
        for r in gj["refused"].as_array().map(Vec::as_slice).unwrap_or(&[]) {
            let g = form::unhex(r["group"].as_str().expect("a group")).expect("hex");
            refuse(r["name"].as_str().expect("a name"), g);
        }
    }

    // A group of two members: Ex.D, then the member of Ex.run.
    {
        let d = form::unhex(&text(&fixture["exD"], "group")).expect("hex");
        let run = form::unhex(&text(&fixture["exD"], "runGroup")).expect("hex");
        let at = |g: &[u8], o: usize| u32::from_be_bytes([g[o], g[o + 1], g[o + 2], g[o + 3]]) as usize;
        let base = 23 + d.len() - 14;
        let mut g = vec![0x01, 0, 0, 0, 2, d[5]];
        g.extend_from_slice(&((at(&d, 6) + 9) as u32).to_be_bytes());
        g.extend_from_slice(&((at(&d, 10) + 9) as u32).to_be_bytes());
        g.push(run[5]);
        g.extend_from_slice(&((base + at(&run, 6) - 14) as u32).to_be_bytes());
        g.extend_from_slice(&((base + at(&run, 10) - 14) as u32).to_be_bytes());
        g.extend_from_slice(&d[14..]);
        g.extend_from_slice(&run[14..]);
        refuse("a group of two members", g);
    }

    // ---------------------------------------------------------- rule sets
    let listed = Named {
        name: "listed".to_string(),
        rs: RuleSet::listed(
            h("an entry key"),
            RunLabels::of_labels(b"Cell", b"End", b"Row", b"Zero", b"Succ"),
            LabelLists {
                kinds: vec![h("Kind.A")],
                qualifiers: vec![h("Qual.A"), h("Qual.B")],
                verdicts: vec![h("Ok"), h("No"), h("Ok")],
            },
            Maps {
                kind_words: vec![h("A")],
                qualifier_words: vec![h("B")],
                verdict_labels: vec![h("Ok"), h("No")],
                outcome_of: vec![1, 2],
                unruled_label: h("Ok"),
            },
            f.evaluator,
            f.code_hash,
        ),
    };
    let mut rule_sets: Vec<Value> = named.iter().map(|(n, _)| rule_set_json(n, Some(n.name.as_str()), &f)).collect();
    rule_sets.extend(generic_decls.iter().map(|(n, _)| rule_set_json(n, Some(n.name.as_str()), &f)));
    rule_sets.push(rule_set_json(&listed, None, &f));

    // ---------------------------------------------------------- tallies
    let mut tallies = Vec::new();
    let a = |n: u128| U256::from_u128(n);
    for (n, d) in &named {
        let (k, q, v) = (d.kind_labels.len(), d.qualifier_labels.len(), d.verdict_labels.len());
        let classes = k * q * v;
        let idx = |kk: usize, qq: usize, vv: usize| (kk * q + qq) * v + vv;
        let mut example = vec![0u64; classes];
        example[idx(0, 0, 0)] = 5;
        example[idx(0, 0, 1)] = 2;
        example[idx(1, 0, 3)] = 1;
        let mut wide = vec![0u64; classes];
        wide[idx(0, q - 1, 2)] = u64::MAX;
        wide[idx(1, 0, 2)] = u64::MAX;
        wide[idx(1, q - 1, 0)] = 3;
        let empty = vec![0u64; classes];
        let mut all = vec![1u64; classes];
        all[0] = 600;
        for (tname, argument, counts) in [
            ("the example of FORMAT.md 17.3, argument 0", a(0), &example),
            ("the example of FORMAT.md 17.3, argument 2", a(2), &example),
            ("the example of FORMAT.md 17.3, argument 6", a(6), &example),
            ("no part", a(0), &empty),
            ("every class", a(1), &all),
            ("counts near 2^64", U256::MAX, &wide),
        ] {
            tallies.push(tally_json(&format!("{}: {tname}", n.name), n, &argument, counts, &f));
        }
    }
    if let Some(gj) = &generic {
        for t in gj["tallies"].as_array().map(Vec::as_slice).unwrap_or(&[]) {
            let dname = t["declaration"].as_str().expect("a declaration");
            let Some((n, _)) = generic_decls.iter().find(|(n, _)| n.name == dname) else { continue };
            let argument = U256::parse(t["argument"].as_str().expect("an argument")).expect("a number");
            let counts: Vec<u64> = t["counts"]
                .as_array()
                .expect("counts")
                .iter()
                .map(|c| c.as_str().expect("a count").parse().expect("a count"))
                .collect();
            let tname = t["name"].as_str().map_or_else(|| dname.to_string(), str::to_string);
            tallies.push(tally_json(&tname, n, &argument, &counts, &f));
        }
    }

    // ---------------------------------------------------------- parts
    let rs0 = &named[0].0.rs;
    let place = |kind: &str, qualifier: Option<&str>, rs: &RuleSet| -> (u32, u32) {
        let (k, q, _) = rs.lengths();
        (
            tally::kind_place(&h(kind), &rs.maps.kind_words, k as u32),
            tally::qualifier_place(&qualifier.map_or([0u8; 32], h), &rs.maps.qualifier_words, q as u32),
        )
    };
    let pp = |pools: u8, id: U256, claim: Key, (kind, qualifier): (u32, u32)| PackedPart {
        pools: [pools; 20],
        id,
        claim,
        kind,
        qualifier,
    };
    let content = h("the content of the parent pools");
    let claim = h("a claim word");
    let lists: [(&str, u8, u8, u8, Vec<PackedPart>); 4] = [
        ("no part", 1, 1, 1, vec![]),
        (
            "the example of STEPS.md 13.6",
            1,
            1,
            1,
            vec![pp(0x0a, a(1), claim, place("Green", None, rs0)), pp(0x0a, a(2), claim, place("Blue", None, rs0))],
        ),
        (
            "three parts, ids of 32 bytes",
            32,
            1,
            1,
            vec![
                pp(0x0b, U256::MAX, claim, place("Red", Some("Light"), rs0)),
                pp(0x0b, a(0), content, place("Green", Some("Dark"), rs0)),
                pp(0x0c, a(1 << 100), claim, place("Red", None, rs0)),
            ],
        ),
        ("wide places", 3, 2, 4, vec![pp(0x0d, a(0xff_ffff), claim, (300, 70_000)), pp(0x0d, a(7), claim, (0, 0))]),
    ];
    let mut parts = Vec::new();
    let mut heads = Vec::new();
    for (name, iw, kw, qw, ps) in &lists {
        let packed = tally::pack(ps, *iw, *kw, *qw).expect("packed");
        let p = tally::part_len(*iw, *kw, *qw);
        let chain = tally::parts_chain(&packed, p).expect("a chain");
        heads.push((chain[0], *iw));
        parts.push(json!({
            "name": name,
            "idWidth": iw,
            "kindWidth": kw,
            "qualifierWidth": qw,
            "parts": ps.iter().map(part_json).collect::<Vec<_>>(),
            "packed": hx(&packed),
            "partLen": p,
            "chain": keys(&chain),
            "partsHead": hx(&chain[0]),
        }));
    }

    // ---------------------------------------------------------- copies
    let (_, base_gas, _) = gas_tables().remove(0);
    let mut copies = Vec::new();
    for (i, (head, iw)) in heads.iter().enumerate() {
        let rs = &named[i % named.len()].0.rs;
        let args = Args {
            rule_set: rs.address(&f.factory).expect("an address"),
            content,
            parts_head: *head,
            argument: a(i as u128 * 3),
            id_width: *iw,
            price_per_gas: a(1_500_000_000_000_000_000 + i as u128),
            gas: GasTable {
                read_call_min_parts: 688,
                step_call_min_steps: 6_183,
                memo_check_max_entries: 17_000,
                ..base_gas
            },
        };
        let b = tally::args_bytes(&args);
        copies.push(json!({
            "name": format!("copy {i}"),
            "factory": hx(&f.factory),
            "implementation": hx(&f.implementation),
            "args": {
                "ruleSet": hx(&args.rule_set),
                "content": hx(&args.content),
                "partsHead": hx(&args.parts_head),
                "argument": d256(&args.argument),
                "idWidth": args.id_width,
                "pricePerGas": d256(&args.price_per_gas),
                "gas": gas_json(&args.gas),
            },
            "argsBytes": hx(&b),
            "argsHash": hx(&tally::args_hash(&b)),
            "code": hx(&tally::copy_code(&f.implementation, &b)),
            "address": hx(&tally::copy_address(&f.factory, &f.implementation, &b)),
        }));
    }

    // ---------------------------------------------------------- memos
    let creation = h("a stand-in for the creation code of a memo").to_vec();
    let mut memos = Vec::new();
    for (e, c) in [(f.evaluator, f.code_hash), ([0x0e; 20], h("another code"))] {
        memos.push(json!({
            "factory": hx(&f.factory),
            "evaluator": hx(&e),
            "codeHash": hx(&c),
            "creationCode": hx(&creation),
            "salt": hx(&tally::memo_salt(&e, &c)),
            "address": hx(&tally::memo_address(&f.factory, &e, &c, &creation)),
        }));
    }

    let out = json!({
        "about": "The bytes of the tally judge for fixed inputs (STEPS.md section 13, FORMAT.md sections 16 to 18), written by crates/tally/examples/tally_vectors.rs and checked by crates/tally/tests/vectors.rs. declarations: accepted groups and the fields that the decoder gives. refused: groups and the refusal code. ruleSets: the maps, the code and the address of a rule set for the factory address given, made from the declaration of the same name, or listed. tallies: a rule set, an argument and the counters (one for each class index (k x Q + q) x V + v); m, answerWords, listHash (with the rule set's address), the entry and argument of the run, present (the list of Tally.present, by places), presented (the presented list, by places) and memoKey, the lists when they have at most 1024 entries. parts: packed parts, the hash chain h_0 to h_n and the parts head. copies: the arguments, the argument bytes, their hash, the code and the address. memos: the salt and the address for a stand-in creation code. plans: for a gas table, a gas limit and a count of class words, the call plan for each n of a sample (a sample, not a limit). Hashes, keys, addresses and bytes are 0x and hex digits; numbers that can be above 2^53 are decimal texts.",
        "factory": hx(&f.factory),
        "implementation": hx(&f.implementation),
        "declarations": declarations,
        "refused": refused,
        "ruleSets": rule_sets,
        "tallies": tallies,
        "parts": parts,
        "copies": copies,
        "memos": memos,
        "plans": plans(),
    });
    println!("{}", serde_json::to_string_pretty(&out).expect("JSON"));
}
