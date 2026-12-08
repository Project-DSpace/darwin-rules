//! Vectors that a repository which copies this crate holds next to its own
//! contracts. Each variable names a file; a test whose variable is not set
//! prints that it reads no file and passes, and with
//! `TALLY_HOST_VECTORS_REQUIRED` set to 1 it fails.
//!
//! - `TALLY_DECL_VECTORS`: declarations (`declarations` or `accepted`, with
//!   `group`, `key` and the decoded fields) and refused groups (`refused`,
//!   with `group` and `code`).
//! - `TALLY_PRESENT_VECTORS`: tallies (`tallies`: `declaration`, the name
//!   of a record of the declaration file, `argument`, `counts`, and the
//!   lists `present`, `encode` and `reference` by places). It requires
//!   `TALLY_DECL_VECTORS`.
//! - `TALLY_ADDRESS_VECTORS`: addresses (`factory` and `implementation`;
//!   `copies` with the argument bytes and the address; `ruleSets` with the
//!   code and the address; `memos` with the evaluator, the code hash and
//!   the address). The creation code of the memo comes from a record's
//!   `creationCode` field, from the file's `memoCreationCode` field, or from
//!   the hex text file that `TALLY_MEMO_CREATION_CODE` names.

mod common;

use common::{address, bytes, check_declaration_file, check_tally_file, field, records, word};
use serde_json::Value;

fn file(var: &str) -> Option<(String, Value)> {
    match std::env::var(var) {
        Ok(path) if !path.is_empty() => {
            let t = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{var}={path}: {e}"));
            Some((path.clone(), serde_json::from_str(&t).unwrap_or_else(|e| panic!("{path}: {e}"))))
        }
        _ => {
            let required = std::env::var("TALLY_HOST_VECTORS_REQUIRED").is_ok_and(|v| v == "1");
            assert!(!required, "{var} is not set, and TALLY_HOST_VECTORS_REQUIRED is 1");
            println!("{var} is not set: this test reads no file");
            None
        }
    }
}

fn hex_text(b: &[u8]) -> String {
    format!("0x{}", form::hex(b))
}

fn lower(v: &Value) -> String {
    v.as_str().unwrap_or_else(|| panic!("a text, not {v}")).to_lowercase()
}

#[test]
fn host_declarations() {
    let Some((path, json)) = file("TALLY_DECL_VECTORS") else { return };
    let (accepted, refused) = check_declaration_file(&json);
    assert!(accepted > 0, "{path} holds declarations");
    println!("{path}: {accepted} declarations decoded to their fields, {refused} refused with their codes");
}

#[test]
fn host_tallies() {
    let Some((path, tallies)) = file("TALLY_PRESENT_VECTORS") else { return };
    let (_, decls) = file("TALLY_DECL_VECTORS").expect("TALLY_PRESENT_VECTORS requires TALLY_DECL_VECTORS");
    let lists = check_tally_file(&tallies, &decls);
    assert!(lists > 0, "{path} holds lists");
    println!("{path}: {lists} lists equal to this crate's");
}

#[test]
fn host_addresses() {
    let Some((path, json)) = file("TALLY_ADDRESS_VECTORS") else { return };
    let top_factory = field(&json, &["factory"]).map(address);
    let top_impl = field(&json, &["implementation"]).map(address);
    let mut checked = 0;
    for c in records(field(&json, &["copies"]).unwrap_or(&Value::Null), &["copies"]) {
        let factory = field(c, &["factory"]).map(address).or(top_factory).expect("a copy vector names its factory");
        let imp =
            field(c, &["implementation"]).map(address).or(top_impl).expect("a copy vector names its implementation");
        // The argument bytes as a hex text: `argsBytes`, or `args` when it is
        // a text and not an object of fields.
        let args_text = field(c, &["argsBytes", "argumentBytes"])
            .or_else(|| field(c, &["args"]).filter(|v| v.is_string()))
            .expect("the argument bytes");
        let args = bytes(args_text);
        let a = tally::Args::decode(&args).unwrap_or_else(|e| panic!("{path}: {e}"));
        assert_eq!(tally::args_bytes(&a), args, "decoded and encoded again");
        let want = lower(field(c, &["address", "copy"]).expect("the copy's address"));
        assert_eq!(hex_text(&tally::copy_address(&factory, &imp, &args)), want, "{path}: a copy address");
        if let Some(h) = field(c, &["argsHash"]) {
            assert_eq!(hex_text(&tally::args_hash(&args)), lower(h));
        }
        checked += 1;
    }
    for r in records(field(&json, &["ruleSets", "rule_sets"]).unwrap_or(&Value::Null), &["ruleSets"]) {
        let factory = field(r, &["factory"]).map(address).or(top_factory).expect("a rule-set vector names its factory");
        let code = bytes(field(r, &["code", "runtimeCode"]).expect("the code of the rule set"));
        let rs = tally::RuleSet::from_code(&code).unwrap_or_else(|e| panic!("{path}: {e}"));
        assert_eq!(rs.code().as_deref(), Ok(code.as_slice()), "{path}: the code read and written again");
        let want = lower(field(r, &["address", "ruleSet"]).expect("the rule set's address"));
        assert_eq!(hex_text(&tally::rule_set_address(&factory, &code)), want, "{path}: a rule-set address");
        checked += 1;
    }
    let file_code = field(&json, &["memoCreationCode"]).map(bytes).or_else(|| {
        std::env::var("TALLY_MEMO_CREATION_CODE").ok().filter(|p| !p.is_empty()).map(|p| {
            form::unhex(std::fs::read_to_string(&p).unwrap_or_else(|e| panic!("{p}: {e}")).trim()).expect("hex digits")
        })
    });
    for m in records(field(&json, &["memos"]).unwrap_or(&Value::Null), &["memos"]) {
        let factory = field(m, &["factory"]).map(address).or(top_factory).expect("a memo vector names its factory");
        let code = field(m, &["creationCode", "memoCreationCode"]).map(bytes).or_else(|| file_code.clone());
        let Some(code) = code else {
            println!("{path}: a memo vector with no creation code of the memo: not compared");
            continue;
        };
        let e = address(field(m, &["evaluator"]).expect("the evaluator"));
        let h = word(field(m, &["codeHash", "evaluatorCodeHash"]).expect("the code hash"));
        let want = lower(field(m, &["address", "memo"]).expect("the memo's address"));
        assert_eq!(hex_text(&tally::memo_address(&factory, &e, &h, &code)), want, "{path}: a memo address");
        checked += 1;
    }
    assert!(checked > 0, "{path} holds address vectors");
    println!("{path}: {checked} addresses equal to this crate's");
}
