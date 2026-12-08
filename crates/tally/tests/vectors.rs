//! The public vectors: `vectors/tally.json` against this crate (each output
//! computed again from the inputs of its record), and the generic
//! declarations and tallies of `vectors/tally-generic.json`.
//!
//! `scripts/vectors.sh` writes `vectors/tally.json`. A test whose file is
//! not there prints that it reads no file and passes; with the variable
//! `TALLY_VECTORS_REQUIRED` set to 1, it fails.

mod common;

use std::path::PathBuf;

use common::{
    address, bytes, check_declaration_file, check_tally_file, field, mode, number, places, records, run_labels, u64_of,
    word, words,
};
use serde_json::Value;
use tally::{Args, Declaration, FeePlan, GasTable, Key, LabelLists, Maps, MeasuredCalls, PackedPart, RuleSet};

fn vectors_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../vectors")
}

/// The JSON of a file of `vectors/`, or `None` when it is not there.
fn read(name: &str) -> Option<Value> {
    let path = vectors_dir().join(name);
    match std::fs::read_to_string(&path) {
        Ok(t) => Some(serde_json::from_str(&t).unwrap_or_else(|e| panic!("{}: {e}", path.display()))),
        Err(_) => {
            let required = std::env::var("TALLY_VECTORS_REQUIRED").is_ok_and(|v| v == "1");
            assert!(!required, "vectors/{name} is not there, and TALLY_VECTORS_REQUIRED is 1");
            println!("vectors/{name} is not there: this test reads no file");
            None
        }
    }
}

fn hx(v: &Value) -> String {
    v.as_str().expect("a text").to_lowercase()
}

fn hex_text(b: &[u8]) -> String {
    format!("0x{}", form::hex(b))
}

fn gas_of(v: &Value) -> GasTable {
    GasTable::from_fields(
        GasTable::NAMES.map(|name| u64_of(field(v, &[name]).unwrap_or_else(|| panic!("the gas field {name}")))),
    )
}

fn maps_of(v: &Value) -> Maps {
    Maps {
        kind_words: words(&v["kindWords"]),
        qualifier_words: words(&v["qualifierWords"]),
        verdict_labels: words(&v["verdictLabels"]),
        outcome_of: v["outcomeOf"]
            .as_array()
            .expect("outcomeOf")
            .iter()
            .map(|o| u8::try_from(u64_of(o)).expect("an outcome"))
            .collect(),
        unruled_label: word(&v["unruledLabel"]),
    }
}

/// The rule sets of the file by name, each made again from its declaration
/// or its listed fields and checked against its code and address.
fn rule_sets(json: &Value) -> std::collections::HashMap<String, RuleSet> {
    let mut decls = std::collections::HashMap::new();
    for r in records(json, &["declarations"]) {
        let (g, key) = common::group_and_key(r).expect("a group");
        decls.insert(hx(&r["name"]), Declaration::decode(&g, key).expect("the declaration decodes"));
    }
    let mut out = std::collections::HashMap::new();
    for r in records(json, &["ruleSets"]) {
        let name = r["name"].as_str().expect("a name").to_string();
        let evaluator = address(&r["evaluator"]);
        let code_hash = word(&r["evaluatorCodeHash"]);
        let maps = maps_of(&r["maps"]);
        let rs = match r["declaration"].as_str() {
            Some(d) => {
                let d = decls.get(&d.to_lowercase()).unwrap_or_else(|| panic!("{name}: its declaration"));
                RuleSet::from_declaration(d, maps, evaluator, code_hash).unwrap_or_else(|e| panic!("{name}: {e}"))
            }
            None => {
                let l = &r["listed"];
                RuleSet::listed(
                    word(&l["entryKey"]),
                    run_labels(&l["runLabels"]),
                    LabelLists {
                        kinds: words(&l["kinds"]),
                        qualifiers: words(&l["qualifiers"]),
                        verdicts: words(&l["verdicts"]),
                    },
                    maps,
                    evaluator,
                    code_hash,
                )
            }
        };
        let code = rs.code().unwrap_or_else(|e| panic!("{name}: {e}"));
        assert_eq!(hex_text(&code), hx(&r["code"]), "{name}: the code");
        assert_eq!(RuleSet::from_code(&code).as_ref(), Ok(&rs), "{name}: the code read back");
        let reading: Vec<u32> =
            r["readingOf"].as_array().expect("readingOf").iter().map(|x| u64_of(x) as u32).collect();
        assert_eq!(reading, rs.reading_of.to_vec(), "{name}: readingOf");
        let factory = address(&r["factory"]);
        assert_eq!(hex_text(&tally::rule_set_address(&factory, &code)), hx(&r["address"]), "{name}: the address");
        out.insert(name, rs);
    }
    out
}

#[test]
fn tally_json_declarations_and_rule_sets() {
    let Some(json) = read("tally.json") else { return };
    let (accepted, refused) = check_declaration_file(&json);
    assert!(accepted > 0 && refused > 0, "the file holds accepted and refused declarations");
    for r in records(&json, &["declarations"]) {
        // The mode of a record is a number of the enum Mode, never Listed.
        assert_ne!(mode(&r["mode"]), tally::Mode::Listed);
    }
    assert!(!rule_sets(&json).is_empty());
}

#[test]
fn tally_json_tallies() {
    let Some(json) = read("tally.json") else { return };
    let sets = rule_sets(&json);
    let factory = address(&json["factory"]);
    let mut n = 0;
    for t in records(&json, &["tallies"]) {
        let name = t["name"].as_str().expect("a name");
        let rs = &sets[t["ruleSet"].as_str().expect("a rule set")];
        let argument = number(&t["argument"]);
        let counts: Vec<u64> = t["counts"].as_array().expect("counts").iter().map(u64_of).collect();
        assert_eq!(tally::size(rs, &argument, &counts).unwrap(), number(&t["m"]), "{name}: m");
        assert_eq!(
            tally::answer_words(rs, &argument, &counts).unwrap(),
            number(&t["answerWords"]).to_u64().unwrap() as u128,
            "{name}: w"
        );
        let address = rs.address(&factory).unwrap();
        assert_eq!(hex_text(&tally::list_hash(&address, &argument, &counts)), hx(&t["listHash"]), "{name}: listHash");
        let (entry, run_argument) = tally::run_inputs(rs, &argument);
        assert_eq!(hex_text(&entry), hx(&t["runEntryKey"]), "{name}: the entry of the run");
        assert_eq!(run_argument, number(&t["runArgument"]), "{name}: the argument of the run");
        if let Some(p) = t.get("present") {
            assert_eq!(tally::present_places(rs, &argument, &counts).unwrap(), places(p), "{name}: present");
        }
        if let Some(p) = t.get("presented") {
            let got = tally::presented_places(rs, &argument, &counts).unwrap();
            assert_eq!(got, places(p), "{name}: presented");
            assert_eq!(
                got.len() as u128,
                number(&t["m"]).to_u64().unwrap() as u128,
                "{name}: m is the length of the list"
            );
            let labels = tally::presented(rs, &argument, &counts).unwrap();
            let key =
                tally::memo_key(&rs.evaluator, &rs.evaluator_code_hash, &entry, &run_argument, &rs.run_labels, &labels);
            assert_eq!(hex_text(&key), hx(&t["memoKey"]), "{name}: the memo key");
        }
        n += 1;
    }
    assert!(n > 0);
}

#[test]
fn tally_json_parts_copies_and_memos() {
    let Some(json) = read("tally.json") else { return };
    for p in records(&json, &["parts"]) {
        let name = p["name"].as_str().expect("a name");
        let w = |k: &str| u8::try_from(u64_of(&p[k])).expect("a width");
        let (iw, kw, qw) = (w("idWidth"), w("kindWidth"), w("qualifierWidth"));
        let parts: Vec<PackedPart> = p["parts"]
            .as_array()
            .expect("parts")
            .iter()
            .map(|x| PackedPart {
                pools: address(&x["pools"]),
                id: number(&x["id"]),
                claim: word(&x["claim"]),
                kind: u64_of(&x["kind"]) as u32,
                qualifier: u64_of(&x["qualifier"]) as u32,
            })
            .collect();
        let packed = tally::pack(&parts, iw, kw, qw).unwrap();
        assert_eq!(hex_text(&packed), hx(&p["packed"]), "{name}: packed");
        assert_eq!(tally::unpack(&packed, iw, kw, qw).unwrap(), parts, "{name}: read back");
        let len = tally::part_len(iw, kw, qw);
        assert_eq!(len as u64, u64_of(&p["partLen"]));
        let chain = tally::parts_chain(&packed, len).unwrap();
        assert_eq!(chain, words(&p["chain"]), "{name}: the chain");
        assert_eq!(hex_text(&chain[0]), hx(&p["partsHead"]), "{name}: the parts head");
    }
    let mut copies = 0;
    for c in records(&json, &["copies"]) {
        let name = c["name"].as_str().expect("a name");
        let a = &c["args"];
        let args = Args {
            rule_set: address(&a["ruleSet"]),
            content: word(&a["content"]),
            parts_head: word(&a["partsHead"]),
            argument: number(&a["argument"]),
            id_width: u8::try_from(u64_of(&a["idWidth"])).expect("a width"),
            price_per_gas: number(&a["pricePerGas"]),
            gas: gas_of(&a["gas"]),
        };
        let b = tally::args_bytes(&args);
        assert_eq!(hex_text(&b), hx(&c["argsBytes"]), "{name}: the argument bytes");
        assert_eq!(Args::decode(&b).unwrap(), args);
        assert_eq!(hex_text(&tally::args_hash(&b)), hx(&c["argsHash"]), "{name}: argsHash");
        let imp = address(&c["implementation"]);
        assert_eq!(hex_text(&tally::copy_code(&imp, &b)), hx(&c["code"]), "{name}: the code");
        assert_eq!(hex_text(&tally::copy_address(&address(&c["factory"]), &imp, &b)), hx(&c["address"]), "{name}");
        copies += 1;
    }
    assert!(copies > 0);
    for m in records(&json, &["memos"]) {
        let (f, e, h) = (address(&m["factory"]), address(&m["evaluator"]), word(&m["codeHash"]));
        assert_eq!(hex_text(&tally::memo_salt(&e, &h)), hx(&m["salt"]));
        assert_eq!(hex_text(&tally::memo_address(&f, &e, &h, &bytes(&m["creationCode"]))), hx(&m["address"]));
    }
}

#[test]
fn tally_json_plans() {
    let Some(json) = read("tally.json") else { return };
    let mut rows = 0;
    for p in records(&json, &["plans"]) {
        let gas = gas_of(&p["gas"]);
        let limit = u64_of(&p["gasLimit"]);
        let words = u64_of(&p["classWords"]);
        assert_eq!(tally::read_parts_max(words, &gas, limit, None), u64_of(&p["readPartsMax"]));
        assert_eq!(tally::steps_max(&gas, limit, None), u64_of(&p["stepsMax"]));
        for r in p["rows"].as_array().expect("rows") {
            let n = u64_of(&r["n"]);
            let plan = FeePlan::new(n, words, &gas, limit, &MeasuredCalls::default());
            let want = FeePlan {
                read_calls: u64_of(&r["readCalls"]),
                parts_per_call: u64_of(&r["partsPerCall"]),
                read_call_min_parts: u64_of(&r["readCallMinParts"]),
                steps_per_call_max: u64_of(&r["stepsPerCallMax"]),
                step_call_min_steps: u64_of(&r["stepCallMinSteps"]),
            };
            assert_eq!(plan, want, "n {n}, limit {limit}, class words {words}");
            rows += 1;
        }
    }
    assert!(rows > 0);
}

#[test]
fn generic_declarations_and_tallies() {
    let Some(json) = read("tally-generic.json") else { return };
    let (accepted, _) = check_declaration_file(&json);
    assert!(accepted > 0, "the generic file holds declarations");
    let lists = check_tally_file(&json, &json);
    println!("tally-generic.json: {accepted} declarations, {lists} lists compared");
}

/// The keys of a file are lowercase hex: a check of the helpers.
#[test]
fn helpers_read_numbers_and_words() {
    let k: Key = word(&Value::String("0x05".into()));
    assert_eq!(k[31], 5);
    assert_eq!(number(&Value::String("600".into())), tally::U256::from_u128(600));
    assert_eq!(u64_of(&serde_json::json!(7)), 7);
}
