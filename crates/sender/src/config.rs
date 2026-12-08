//! The configuration of an instance, the struct `ConfigV3` (`STEPS.md`,
//! section 3): its ABI encoding and decoding, its JSON file, its hash and
//! the address of its instance.
//!
//! The struct has 31 fields, more than the ABI code of the `sol!` macro
//! takes in one tuple, so this module writes its encoding word by word, as
//! the rules of the ABI encoding give it. The struct is dynamic (it holds arrays),
//! so `abi.encode(c)` is one word with the offset 32, then the tuple. The
//! tuple has a head of 35 words (30 fields of one word each, and the 5 words
//! of `runLabels`, a static struct written in place), then the arrays, in
//! field order. Each array's head word is its offset from the start of the
//! tuple.

use alloy::primitives::{Address, B256, U256, keccak256};
use anyhow::{Context, Result, anyhow, bail};
use serde_json::{Map, Value, json};

use crate::abi::{OUTCOMES, Part, ROUTES, RunLabels};

/// The ABI type of the struct, as a selector writes it.
pub const CONFIG_TUPLE: &str = "(bytes32,bytes32,(address,uint256,bytes32,bytes32,bytes32)[],uint8[],uint8,\
bytes32,address,uint128,uint128,uint32,address,uint32,uint128,address,bytes32,uint64,bytes32,address,bytes32,\
bytes32,uint256,(bytes32,bytes32,bytes32,bytes32,bytes32),bytes32[],bytes32[],bytes32[],bytes32[],bytes32,\
bytes32[],uint256,uint256,uint256)";

/// The words in the head of the tuple: 30 fields and the 5 words of
/// `runLabels`.
const HEAD_WORDS: usize = 35;

/// The struct `ConfigV3`, field for field.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConfigV3 {
    pub content: B256,
    pub logic: B256,
    pub parts: Vec<Part>,
    pub outcome_of: Vec<u8>,
    pub route: u8,
    pub rule: B256,
    pub submitter: Address,
    pub submit_bond: u128,
    pub challenge_bond: u128,
    pub challenge_window: u32,
    pub fallback_judge: Address,
    pub fallback_window: u32,
    pub fallback_fee: u128,
    pub evaluator: Address,
    pub evaluator_code_hash: B256,
    pub evaluator_gas: u64,
    pub entry_key: B256,
    pub form_evaluator: Address,
    pub form_evaluator_code_hash: B256,
    pub parts_head: B256,
    pub argument: U256,
    pub run_labels: RunLabels,
    pub kind_words: Vec<B256>,
    pub kind_labels: Vec<B256>,
    pub qualifier_words: Vec<B256>,
    pub qualifier_labels: Vec<B256>,
    pub unruled_label: B256,
    pub verdict_labels: Vec<B256>,
    pub rate_per_part_read: U256,
    pub rate_per_eval_step: U256,
    pub rate_per_forward: U256,
}

/// The first four bytes of keccak256 of a function's signature.
pub fn selector(signature: &str) -> [u8; 4] {
    let h = keccak256(signature.as_bytes());
    [h[0], h[1], h[2], h[3]]
}

/// The calldata of the view `config()`.
pub fn config_call() -> Vec<u8> {
    selector("config()").to_vec()
}

/// The selector of `BundleJudgeV3Factory.addressOf(ConfigV3)`, as the compiled contract has it.
#[cfg(test)]
pub const ADDRESS_OF_SELECTOR: [u8; 4] = [0x04, 0x40, 0x7c, 0x65];

/// The calldata of the factory's view `addressOf(c)`.
pub fn address_of_call(c: &ConfigV3) -> Vec<u8> {
    // The function has one argument, the configuration struct, so its signature has the tuple inside the argument list.
    let mut out = selector(&format!("addressOf({CONFIG_TUPLE})")).to_vec();
    out.extend_from_slice(&c.abi_encode());
    out
}

fn word_u256(v: U256) -> [u8; 32] {
    v.to_be_bytes::<32>()
}

fn word_u128(v: u128) -> [u8; 32] {
    word_u256(U256::from(v))
}

fn word_address(a: Address) -> [u8; 32] {
    let mut w = [0u8; 32];
    w[12..].copy_from_slice(a.as_slice());
    w
}

/// The 160 bytes of a part in an ABI encoding: five words.
pub fn part_words(p: &Part) -> Vec<u8> {
    let mut out = Vec::with_capacity(160);
    out.extend_from_slice(&word_address(p.pools));
    out.extend_from_slice(&word_u256(p.id));
    out.extend_from_slice(p.claim.as_slice());
    out.extend_from_slice(p.kind.as_slice());
    out.extend_from_slice(p.qualifier.as_slice());
    out
}

/// The head and the tail of a tuple while it is written.
struct Writer {
    head: Vec<u8>,
    tail: Vec<u8>,
}

impl Writer {
    fn word(&mut self, w: [u8; 32]) {
        self.head.extend_from_slice(&w);
    }

    /// Writes the offset of an array in the head, and the array (its
    /// length, then its elements) in the tail.
    fn array(&mut self, len: usize, elements: Vec<u8>) {
        let offset = HEAD_WORDS * 32 + self.tail.len();
        self.word(word_u256(U256::from(offset)));
        self.tail.extend_from_slice(&word_u256(U256::from(len)));
        self.tail.extend_from_slice(&elements);
    }

    fn words(&mut self, list: &[B256]) {
        let mut e = Vec::with_capacity(32 * list.len());
        for w in list {
            e.extend_from_slice(w.as_slice());
        }
        self.array(list.len(), e);
    }
}

impl ConfigV3 {
    /// The ABI encoding of the tuple, without the leading offset word.
    pub fn tuple_encoding(&self) -> Vec<u8> {
        let mut w = Writer { head: Vec::with_capacity(HEAD_WORDS * 32), tail: Vec::new() };
        w.word(self.content.0);
        w.word(self.logic.0);
        let mut parts = Vec::with_capacity(160 * self.parts.len());
        for p in &self.parts {
            parts.extend_from_slice(&part_words(p));
        }
        w.array(self.parts.len(), parts);
        let mut outcomes = Vec::with_capacity(32 * self.outcome_of.len());
        for &o in &self.outcome_of {
            outcomes.extend_from_slice(&word_u128(u128::from(o)));
        }
        w.array(self.outcome_of.len(), outcomes);
        w.word(word_u128(u128::from(self.route)));
        w.word(self.rule.0);
        w.word(word_address(self.submitter));
        w.word(word_u128(self.submit_bond));
        w.word(word_u128(self.challenge_bond));
        w.word(word_u128(u128::from(self.challenge_window)));
        w.word(word_address(self.fallback_judge));
        w.word(word_u128(u128::from(self.fallback_window)));
        w.word(word_u128(self.fallback_fee));
        w.word(word_address(self.evaluator));
        w.word(self.evaluator_code_hash.0);
        w.word(word_u128(u128::from(self.evaluator_gas)));
        w.word(self.entry_key.0);
        w.word(word_address(self.form_evaluator));
        w.word(self.form_evaluator_code_hash.0);
        w.word(self.parts_head.0);
        w.word(word_u256(self.argument));
        w.word(self.run_labels.cell.0);
        w.word(self.run_labels.end.0);
        w.word(self.run_labels.record.0);
        w.word(self.run_labels.zero.0);
        w.word(self.run_labels.succ.0);
        w.words(&self.kind_words);
        w.words(&self.kind_labels);
        w.words(&self.qualifier_words);
        w.words(&self.qualifier_labels);
        w.word(self.unruled_label.0);
        w.words(&self.verdict_labels);
        w.word(word_u256(self.rate_per_part_read));
        w.word(word_u256(self.rate_per_eval_step));
        w.word(word_u256(self.rate_per_forward));
        debug_assert_eq!(w.head.len(), HEAD_WORDS * 32);
        let mut out = w.head;
        out.extend_from_slice(&w.tail);
        out
    }

    /// `abi.encode(c)`: the offset word 32, then the tuple.
    pub fn abi_encode(&self) -> Vec<u8> {
        let mut out = word_u256(U256::from(32u8)).to_vec();
        out.extend_from_slice(&self.tuple_encoding());
        out
    }

    /// `configHash`: `keccak256(abi.encode(c))`.
    pub fn hash(&self) -> B256 {
        keccak256(self.abi_encode())
    }

    /// `abi.encode(token, c, feePpm, feeRecipient)`: the constructor's
    /// arguments, which follow the creation code.
    pub fn constructor_args(&self, token: Address, fee_ppm: u32, fee_recipient: Address) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&word_address(token));
        out.extend_from_slice(&word_u256(U256::from(4u8 * 32)));
        out.extend_from_slice(&word_u128(u128::from(fee_ppm)));
        out.extend_from_slice(&word_address(fee_recipient));
        out.extend_from_slice(&self.tuple_encoding());
        out
    }

    /// The address of the instance that a factory at `factory` deploys for
    /// this configuration, with CREATE2 and the salt 0 (`STEPS.md`,
    /// section 3.3).
    pub fn instance_address(
        &self,
        factory: Address,
        creation_code: &[u8],
        token: Address,
        fee_ppm: u32,
        fee_recipient: Address,
    ) -> Address {
        let mut init = creation_code.to_vec();
        init.extend_from_slice(&self.constructor_args(token, fee_ppm, fee_recipient));
        let init_hash = keccak256(init);
        let a = form::key::create2_address(&factory.0.0, &[0u8; 32], &init_hash.0);
        Address::from(a)
    }

    /// Decodes the return data of `config()`: one offset word, then the
    /// tuple.
    pub fn abi_decode(data: &[u8]) -> Result<ConfigV3> {
        let r = Reader { data };
        let base = r.offset(0, "the offset of the configuration")?;
        let t = Reader { data: r.rest(base)? };
        let mut i = 0usize;
        let mut next = || {
            let at = i;
            i += 1;
            at * 32
        };
        let content = t.b256(next())?;
        let logic = t.b256(next())?;
        let parts = t.parts(next())?;
        let outcome_of = t.u8_array(next())?;
        let route = t.small(next(), 8, "route")? as u8;
        let rule = t.b256(next())?;
        let submitter = t.address(next())?;
        let submit_bond = t.small(next(), 128, "submitBond")?;
        let challenge_bond = t.small(next(), 128, "challengeBond")?;
        let challenge_window = t.small(next(), 32, "challengeWindow")? as u32;
        let fallback_judge = t.address(next())?;
        let fallback_window = t.small(next(), 32, "fallbackWindow")? as u32;
        let fallback_fee = t.small(next(), 128, "fallbackFee")?;
        let evaluator = t.address(next())?;
        let evaluator_code_hash = t.b256(next())?;
        let evaluator_gas = t.small(next(), 64, "evaluatorGas")? as u64;
        let entry_key = t.b256(next())?;
        let form_evaluator = t.address(next())?;
        let form_evaluator_code_hash = t.b256(next())?;
        let parts_head = t.b256(next())?;
        let argument = t.u256(next())?;
        let run_labels = RunLabels {
            cell: t.b256(next())?,
            end: t.b256(next())?,
            record: t.b256(next())?,
            zero: t.b256(next())?,
            succ: t.b256(next())?,
        };
        let kind_words = t.b256_array(next())?;
        let kind_labels = t.b256_array(next())?;
        let qualifier_words = t.b256_array(next())?;
        let qualifier_labels = t.b256_array(next())?;
        let unruled_label = t.b256(next())?;
        let verdict_labels = t.b256_array(next())?;
        let rate_per_part_read = t.u256(next())?;
        let rate_per_eval_step = t.u256(next())?;
        let rate_per_forward = t.u256(next())?;
        Ok(ConfigV3 {
            content,
            logic,
            parts,
            outcome_of,
            route,
            rule,
            submitter,
            submit_bond,
            challenge_bond,
            challenge_window,
            fallback_judge,
            fallback_window,
            fallback_fee,
            evaluator,
            evaluator_code_hash,
            evaluator_gas,
            entry_key,
            form_evaluator,
            form_evaluator_code_hash,
            parts_head,
            argument,
            run_labels,
            kind_words,
            kind_labels,
            qualifier_words,
            qualifier_labels,
            unruled_label,
            verdict_labels,
            rate_per_part_read,
            rate_per_eval_step,
            rate_per_forward,
        })
    }
}

/// Reads words from ABI data. Every read checks its bounds.
struct Reader<'a> {
    data: &'a [u8],
}

impl<'a> Reader<'a> {
    fn word(&self, at: usize) -> Result<[u8; 32]> {
        let end = at.checked_add(32).ok_or_else(|| anyhow!("an ABI offset is too large"))?;
        let w = self
            .data
            .get(at..end)
            .ok_or_else(|| anyhow!("the ABI data ends at byte {} before byte {end}", self.data.len()))?;
        let mut out = [0u8; 32];
        out.copy_from_slice(w);
        Ok(out)
    }

    fn u256(&self, at: usize) -> Result<U256> {
        Ok(U256::from_be_bytes(self.word(at)?))
    }

    fn b256(&self, at: usize) -> Result<B256> {
        Ok(B256::from(self.word(at)?))
    }

    /// An unsigned number of at most `bits` bits (at most 128).
    fn small(&self, at: usize, bits: u32, name: &str) -> Result<u128> {
        let v = self.u256(at)?;
        if v.bit_len() > bits as usize {
            bail!("the field {name} does not fit in {bits} bits");
        }
        Ok(v.to::<u128>())
    }

    fn address(&self, at: usize) -> Result<Address> {
        let w = self.word(at)?;
        if w[..12].iter().any(|&b| b != 0) {
            bail!("an address word has bytes above its 20 bytes");
        }
        Ok(Address::from_slice(&w[12..]))
    }

    /// A word that is an offset or a length, as a `usize`.
    fn offset(&self, at: usize, name: &str) -> Result<usize> {
        let v = self.u256(at)?;
        usize::try_from(v).map_err(|_| anyhow!("{name} is too large"))
    }

    fn rest(&self, at: usize) -> Result<&'a [u8]> {
        self.data.get(at..).ok_or_else(|| anyhow!("an ABI offset points after the end of the data"))
    }

    /// The length and the start of the elements of the array whose offset
    /// is at `at`.
    fn array_at(&self, at: usize) -> Result<(usize, usize)> {
        let start = self.offset(at, "an array offset")?;
        let len = self.offset(start, "an array length")?;
        let first = start.checked_add(32).ok_or_else(|| anyhow!("an array offset is too large"))?;
        Ok((len, first))
    }

    fn b256_array(&self, at: usize) -> Result<Vec<B256>> {
        let (len, first) = self.array_at(at)?;
        let mut out = Vec::new();
        for k in 0..len {
            out.push(self.b256(first + 32 * k)?);
        }
        Ok(out)
    }

    fn u8_array(&self, at: usize) -> Result<Vec<u8>> {
        let (len, first) = self.array_at(at)?;
        let mut out = Vec::new();
        for k in 0..len {
            out.push(self.small(first + 32 * k, 8, "an element of outcomeOf")? as u8);
        }
        Ok(out)
    }

    fn parts(&self, at: usize) -> Result<Vec<Part>> {
        let (len, first) = self.array_at(at)?;
        let mut out = Vec::new();
        for k in 0..len {
            let p = first + 160 * k;
            out.push(Part {
                pools: self.address(p)?,
                id: self.u256(p + 32)?,
                claim: self.b256(p + 64)?,
                kind: self.b256(p + 96)?,
                qualifier: self.b256(p + 128)?,
            });
        }
        Ok(out)
    }
}

// ------------------------------------------------------------------ JSON

/// A `bytes32` from a JSON string of `0x` and 64 hex digits.
pub fn json_b256(v: &Value, name: &str) -> Result<B256> {
    let s = v.as_str().ok_or_else(|| anyhow!("{name} must be a string of 0x and 64 hex digits"))?;
    parse_b256(s).with_context(|| format!("reading {name}"))
}

/// A `bytes32` from `0x` and 64 hex digits.
pub fn parse_b256(s: &str) -> Result<B256> {
    let b = form::unhex(s).ok_or_else(|| anyhow!("{s:?} is not hex digits"))?;
    if !s.starts_with("0x") || b.len() != 32 {
        bail!("{s:?} is not 0x and 64 hex digits");
    }
    Ok(B256::from_slice(&b))
}

/// An address from `0x` and 40 hex digits.
pub fn parse_address(s: &str) -> Result<Address> {
    let b = form::unhex(s).ok_or_else(|| anyhow!("{s:?} is not hex digits"))?;
    if !s.starts_with("0x") || b.len() != 20 {
        bail!("{s:?} is not 0x and 40 hex digits");
    }
    Ok(Address::from_slice(&b))
}

/// An unsigned 256-bit number from decimal digits, or `0x` and hex digits.
pub fn parse_u256(s: &str) -> Result<U256> {
    let n = eval::U256::parse(s).ok_or_else(|| anyhow!("{s:?} is not an unsigned 256-bit number"))?;
    Ok(U256::from_be_bytes(n.0))
}

/// A pool from `<pools address>:<pool id>`, the form of the flags
/// `--forward` and `--parent`: an address of `0x` and 40 hex digits, a
/// colon, and the id in decimal digits or `0x` and hex digits. `flag` names
/// the flag in an error.
pub fn parse_pool_pair(s: &str, flag: &str) -> Result<(Address, U256)> {
    let (p, id) = s.split_once(':').ok_or_else(|| anyhow!("{flag} takes <pools address>:<pool id>, not {s:?}"))?;
    let pools = parse_address(p).with_context(|| format!("reading {flag}"))?;
    let id = parse_u256(id).with_context(|| format!("reading {flag}"))?;
    Ok((pools, id))
}

fn json_address(v: &Value, name: &str) -> Result<Address> {
    let s = v.as_str().ok_or_else(|| anyhow!("{name} must be a string of 0x and 40 hex digits"))?;
    parse_address(s).with_context(|| format!("reading {name}"))
}

/// An unsigned number from a JSON string (decimal, or `0x` and hex) or a
/// JSON number.
fn json_u256(v: &Value, name: &str) -> Result<U256> {
    if let Some(n) = v.as_u64() {
        return Ok(U256::from(n));
    }
    let s = v.as_str().ok_or_else(|| anyhow!("{name} must be a number or a string of digits"))?;
    parse_u256(s).with_context(|| format!("reading {name}"))
}

fn json_small(v: &Value, bits: u32, name: &str) -> Result<u128> {
    let n = json_u256(v, name)?;
    if n.bit_len() > bits as usize {
        bail!("{name} does not fit in {bits} bits");
    }
    Ok(n.to::<u128>())
}

/// A number or a name of `names`, as its index.
fn json_named(v: &Value, names: &[&str], name: &str) -> Result<u8> {
    if let Some(i) = v.as_str().and_then(|s| names.iter().position(|n| *n == s)) {
        return Ok(i as u8);
    }
    let n = json_small(v, 8, name)?;
    if n as usize >= names.len() {
        bail!("{name} must be one of {} or a number below {}", names.join(", "), names.len());
    }
    Ok(n as u8)
}

fn json_list<'v>(v: &'v Value, name: &str) -> Result<&'v Vec<Value>> {
    v.as_array().ok_or_else(|| anyhow!("{name} must be a list"))
}

fn json_b256_list(v: &Value, name: &str) -> Result<Vec<B256>> {
    json_list(v, name)?.iter().enumerate().map(|(i, e)| json_b256(e, &format!("{name}[{i}]"))).collect()
}

/// A part from a JSON object with the members `pools`, `id`, `claim`,
/// `kind` and `qualifier`.
pub fn part_from_json(v: &Value, name: &str) -> Result<Part> {
    let o = v.as_object().ok_or_else(|| anyhow!("{name} must be an object"))?;
    let get = |k: &str| o.get(k).ok_or_else(|| anyhow!("{name} has no member {k}"));
    Ok(Part {
        pools: json_address(get("pools")?, &format!("{name}.pools"))?,
        id: json_u256(get("id")?, &format!("{name}.id"))?,
        claim: json_b256(get("claim")?, &format!("{name}.claim"))?,
        kind: json_b256(get("kind")?, &format!("{name}.kind"))?,
        qualifier: json_b256(get("qualifier")?, &format!("{name}.qualifier"))?,
    })
}

/// A part of a parts file as a step sender reads it for a tally copy
/// (`STEPS.md`, section 13.12, the parts): the members `pools`, `id` and
/// `claim`, the words `kind` and `qualifier`, each of which may be `null`,
/// and the places `kindPlace` and `qualifierPlace` when the part has both.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FilePart {
    pub pools: Address,
    pub id: U256,
    pub claim: B256,
    /// The word `kind`, or `None` for `null`.
    pub kind: Option<B256>,
    /// The word `qualifier`, or `None` for `null`.
    pub qualifier: Option<B256>,
    /// `kindPlace` and `qualifierPlace`, when the part has both members.
    pub places: Option<(u32, u32)>,
}

impl FilePart {
    /// The part with its two 32-byte words, or `None` when a word is
    /// `null`.
    pub fn words(&self) -> Option<Part> {
        Some(Part { pools: self.pools, id: self.id, claim: self.claim, kind: self.kind?, qualifier: self.qualifier? })
    }
}

impl From<Part> for FilePart {
    fn from(p: Part) -> FilePart {
        FilePart {
            pools: p.pools,
            id: p.id,
            claim: p.claim,
            kind: Some(p.kind),
            qualifier: Some(p.qualifier),
            places: None,
        }
    }
}

/// A place from a JSON number from 0 to `2^32 − 1`.
fn json_place(v: &Value, name: &str) -> Result<u32> {
    v.as_u64()
        .and_then(|n| u32::try_from(n).ok())
        .ok_or_else(|| anyhow!("{name} must be a JSON number from 0 to 4294967295"))
}

/// A part of a parts file of a tally copy from a JSON object with the
/// members `pools`, `id`, `claim`, `kind` and `qualifier` (each word a
/// 32-byte word or `null`), and optionally both members `kindPlace` and
/// `qualifierPlace` (`STEPS.md`, section 13.12, the parts). A part that has
/// only one of the two places, or that has the word `null` and not both
/// places, is refused.
pub fn file_part_from_json(v: &Value, name: &str) -> Result<FilePart> {
    let o = v.as_object().ok_or_else(|| anyhow!("{name} must be an object"))?;
    let get = |k: &str| o.get(k).ok_or_else(|| anyhow!("{name} has no member {k}"));
    let word = |k: &str| -> Result<Option<B256>> {
        let w = get(k)?;
        if w.is_null() { Ok(None) } else { json_b256(w, &format!("{name}.{k}")).map(Some) }
    };
    let kind = word("kind")?;
    let qualifier = word("qualifier")?;
    let places = match (o.get("kindPlace"), o.get("qualifierPlace")) {
        (Some(k), Some(q)) => {
            Some((json_place(k, &format!("{name}.kindPlace"))?, json_place(q, &format!("{name}.qualifierPlace"))?))
        }
        (None, None) => None,
        _ => bail!("{name} has only one of the members kindPlace and qualifierPlace: give both, or neither"),
    };
    if places.is_none() && (kind.is_none() || qualifier.is_none()) {
        bail!(
            "{name} has the word null as its kind or qualifier and does not have both members kindPlace and qualifierPlace"
        );
    }
    Ok(FilePart {
        pools: json_address(get("pools")?, &format!("{name}.pools"))?,
        id: json_u256(get("id")?, &format!("{name}.id"))?,
        claim: json_b256(get("claim")?, &format!("{name}.claim"))?,
        kind,
        qualifier,
        places,
    })
}

/// A part as a JSON object.
pub fn part_to_json(p: &Part) -> Value {
    json!({
        "pools": format!("{:#x}", p.pools),
        "id": p.id.to_string(),
        "claim": format!("{:#x}", p.claim),
        "kind": format!("{:#x}", p.kind),
        "qualifier": format!("{:#x}", p.qualifier),
    })
}

fn b256_list_json(list: &[B256]) -> Value {
    Value::Array(list.iter().map(|w| Value::String(format!("{w:#x}"))).collect())
}

/// The names of every field, in order.
pub const FIELDS: [&str; 31] = [
    "content",
    "logic",
    "parts",
    "outcomeOf",
    "route",
    "rule",
    "submitter",
    "submitBond",
    "challengeBond",
    "challengeWindow",
    "fallbackJudge",
    "fallbackWindow",
    "fallbackFee",
    "evaluator",
    "evaluatorCodeHash",
    "evaluatorGas",
    "entryKey",
    "formEvaluator",
    "formEvaluatorCodeHash",
    "partsHead",
    "argument",
    "runLabels",
    "kindWords",
    "kindLabels",
    "qualifierWords",
    "qualifierLabels",
    "unruledLabel",
    "verdictLabels",
    "ratePerPartRead",
    "ratePerEvalStep",
    "ratePerForward",
];

impl ConfigV3 {
    /// Reads the configuration file of `STEPS.md` section 3.2. Every field
    /// must be present, and no other member is allowed.
    pub fn from_json(v: &Value) -> Result<ConfigV3> {
        let o = v.as_object().ok_or_else(|| anyhow!("the configuration must be a JSON object"))?;
        for k in o.keys() {
            if !FIELDS.contains(&k.as_str()) {
                bail!("the configuration has a member {k:?}, which is not a field of ConfigV3");
            }
        }
        let get = |k: &str| o.get(k).ok_or_else(|| anyhow!("the configuration has no field {k}"));
        let parts = json_list(get("parts")?, "parts")?
            .iter()
            .enumerate()
            .map(|(i, p)| part_from_json(p, &format!("parts[{i}]")))
            .collect::<Result<Vec<_>>>()?;
        let outcome_of = json_list(get("outcomeOf")?, "outcomeOf")?
            .iter()
            .enumerate()
            .map(|(i, e)| json_named(e, &OUTCOMES, &format!("outcomeOf[{i}]")))
            .collect::<Result<Vec<_>>>()?;
        let labels = get("runLabels")?.as_object().ok_or_else(|| anyhow!("runLabels must be an object"))?;
        let label = |k: &str| -> Result<B256> {
            json_b256(labels.get(k).ok_or_else(|| anyhow!("runLabels has no member {k}"))?, &format!("runLabels.{k}"))
        };
        Ok(ConfigV3 {
            content: json_b256(get("content")?, "content")?,
            logic: json_b256(get("logic")?, "logic")?,
            parts,
            outcome_of,
            route: json_named(get("route")?, &ROUTES, "route")?,
            rule: json_b256(get("rule")?, "rule")?,
            submitter: json_address(get("submitter")?, "submitter")?,
            submit_bond: json_small(get("submitBond")?, 128, "submitBond")?,
            challenge_bond: json_small(get("challengeBond")?, 128, "challengeBond")?,
            challenge_window: json_small(get("challengeWindow")?, 32, "challengeWindow")? as u32,
            fallback_judge: json_address(get("fallbackJudge")?, "fallbackJudge")?,
            fallback_window: json_small(get("fallbackWindow")?, 32, "fallbackWindow")? as u32,
            fallback_fee: json_small(get("fallbackFee")?, 128, "fallbackFee")?,
            evaluator: json_address(get("evaluator")?, "evaluator")?,
            evaluator_code_hash: json_b256(get("evaluatorCodeHash")?, "evaluatorCodeHash")?,
            evaluator_gas: json_small(get("evaluatorGas")?, 64, "evaluatorGas")? as u64,
            entry_key: json_b256(get("entryKey")?, "entryKey")?,
            form_evaluator: json_address(get("formEvaluator")?, "formEvaluator")?,
            form_evaluator_code_hash: json_b256(get("formEvaluatorCodeHash")?, "formEvaluatorCodeHash")?,
            parts_head: json_b256(get("partsHead")?, "partsHead")?,
            argument: json_u256(get("argument")?, "argument")?,
            run_labels: RunLabels {
                cell: label("cell")?,
                end: label("end")?,
                record: label("record")?,
                zero: label("zero")?,
                succ: label("succ")?,
            },
            kind_words: json_b256_list(get("kindWords")?, "kindWords")?,
            kind_labels: json_b256_list(get("kindLabels")?, "kindLabels")?,
            qualifier_words: json_b256_list(get("qualifierWords")?, "qualifierWords")?,
            qualifier_labels: json_b256_list(get("qualifierLabels")?, "qualifierLabels")?,
            unruled_label: json_b256(get("unruledLabel")?, "unruledLabel")?,
            verdict_labels: json_b256_list(get("verdictLabels")?, "verdictLabels")?,
            rate_per_part_read: json_u256(get("ratePerPartRead")?, "ratePerPartRead")?,
            rate_per_eval_step: json_u256(get("ratePerEvalStep")?, "ratePerEvalStep")?,
            rate_per_forward: json_u256(get("ratePerForward")?, "ratePerForward")?,
        })
    }

    /// The configuration as the JSON object of `STEPS.md` section 3.2, with
    /// the fields in order, numbers as decimal strings and enums by name.
    pub fn to_json(&self) -> Value {
        let mut o = Map::new();
        let s = Value::String;
        o.insert("content".into(), s(format!("{:#x}", self.content)));
        o.insert("logic".into(), s(format!("{:#x}", self.logic)));
        o.insert("parts".into(), Value::Array(self.parts.iter().map(part_to_json).collect()));
        o.insert(
            "outcomeOf".into(),
            Value::Array(self.outcome_of.iter().map(|&x| s(crate::abi::name_of(&OUTCOMES, x))).collect()),
        );
        o.insert("route".into(), s(crate::abi::name_of(&ROUTES, self.route)));
        o.insert("rule".into(), s(format!("{:#x}", self.rule)));
        o.insert("submitter".into(), s(format!("{:#x}", self.submitter)));
        o.insert("submitBond".into(), s(self.submit_bond.to_string()));
        o.insert("challengeBond".into(), s(self.challenge_bond.to_string()));
        o.insert("challengeWindow".into(), s(self.challenge_window.to_string()));
        o.insert("fallbackJudge".into(), s(format!("{:#x}", self.fallback_judge)));
        o.insert("fallbackWindow".into(), s(self.fallback_window.to_string()));
        o.insert("fallbackFee".into(), s(self.fallback_fee.to_string()));
        o.insert("evaluator".into(), s(format!("{:#x}", self.evaluator)));
        o.insert("evaluatorCodeHash".into(), s(format!("{:#x}", self.evaluator_code_hash)));
        o.insert("evaluatorGas".into(), s(self.evaluator_gas.to_string()));
        o.insert("entryKey".into(), s(format!("{:#x}", self.entry_key)));
        o.insert("formEvaluator".into(), s(format!("{:#x}", self.form_evaluator)));
        o.insert("formEvaluatorCodeHash".into(), s(format!("{:#x}", self.form_evaluator_code_hash)));
        o.insert("partsHead".into(), s(format!("{:#x}", self.parts_head)));
        o.insert("argument".into(), s(self.argument.to_string()));
        o.insert(
            "runLabels".into(),
            json!({
                "cell": format!("{:#x}", self.run_labels.cell),
                "end": format!("{:#x}", self.run_labels.end),
                "record": format!("{:#x}", self.run_labels.record),
                "zero": format!("{:#x}", self.run_labels.zero),
                "succ": format!("{:#x}", self.run_labels.succ),
            }),
        );
        o.insert("kindWords".into(), b256_list_json(&self.kind_words));
        o.insert("kindLabels".into(), b256_list_json(&self.kind_labels));
        o.insert("qualifierWords".into(), b256_list_json(&self.qualifier_words));
        o.insert("qualifierLabels".into(), b256_list_json(&self.qualifier_labels));
        o.insert("unruledLabel".into(), s(format!("{:#x}", self.unruled_label)));
        o.insert("verdictLabels".into(), b256_list_json(&self.verdict_labels));
        o.insert("ratePerPartRead".into(), s(self.rate_per_part_read.to_string()));
        o.insert("ratePerEvalStep".into(), s(self.rate_per_eval_step.to_string()));
        o.insert("ratePerForward".into(), s(self.rate_per_forward.to_string()));
        Value::Object(o)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloy::sol_types::SolValue;

    #[test]
    fn pool_pairs() {
        let (p, id) = parse_pool_pair("0x00000000000000000000000000000000000000aa:12", "--parent").unwrap();
        assert_eq!(p, Address::with_last_byte(0xaa));
        assert_eq!(id, U256::from(12u8));
        let (_, id) = parse_pool_pair("0x00000000000000000000000000000000000000aa:0x10", "--parent").unwrap();
        assert_eq!(id, U256::from(16u8));
        assert!(parse_pool_pair("0x00000000000000000000000000000000000000aa", "--parent").is_err());
        assert!(parse_pool_pair("aa:1", "--parent").is_err());
    }

    fn sample() -> ConfigV3 {
        let w = |b: u8| B256::repeat_byte(b);
        ConfigV3 {
            content: w(1),
            logic: w(2),
            parts: vec![Part {
                pools: Address::repeat_byte(3),
                id: U256::from(7u8),
                claim: w(4),
                kind: w(5),
                qualifier: B256::ZERO,
            }],
            outcome_of: vec![1, 2, 0],
            route: 2,
            rule: w(6),
            submitter: Address::repeat_byte(7),
            submit_bond: 8,
            challenge_bond: 9,
            challenge_window: 10,
            fallback_judge: Address::repeat_byte(11),
            fallback_window: 12,
            fallback_fee: 13,
            evaluator: Address::repeat_byte(14),
            evaluator_code_hash: w(15),
            evaluator_gas: 16,
            entry_key: w(17),
            form_evaluator: Address::repeat_byte(18),
            form_evaluator_code_hash: w(19),
            parts_head: w(20),
            argument: U256::MAX,
            run_labels: RunLabels { cell: w(21), end: w(22), record: w(23), zero: w(24), succ: w(25) },
            kind_words: vec![w(26), w(27)],
            kind_labels: vec![w(28)],
            qualifier_words: vec![],
            qualifier_labels: vec![w(29)],
            unruled_label: w(30),
            verdict_labels: vec![w(31), w(32), w(33)],
            rate_per_part_read: U256::from(34u8),
            rate_per_eval_step: U256::from(35u8),
            rate_per_forward: U256::from(36u8),
        }
    }

    #[test]
    fn selector_of_a_known_signature() {
        // The ERC-20 call transfer(address,uint256) has the selector a9059cbb.
        assert_eq!(selector("transfer(address,uint256)"), [0xa9, 0x05, 0x9c, 0xbb]);
    }

    #[test]
    fn the_tuple_has_31_fields() {
        let inner = CONFIG_TUPLE.trim_start_matches('(').trim_end_matches(')');
        // Count the top-level commas.
        let mut depth = 0;
        let mut fields = 1;
        for c in inner.chars() {
            match c {
                '(' => depth += 1,
                ')' => depth -= 1,
                ',' if depth == 0 => fields += 1,
                _ => {}
            }
        }
        assert_eq!(fields, 31);
        assert_eq!(FIELDS.len(), 31);
    }

    #[test]
    fn address_of_has_the_selector_of_the_compiled_factory() {
        let c = sample();
        let data = address_of_call(&c);
        assert_eq!(data[..4], ADDRESS_OF_SELECTOR);
        assert_eq!(data[4..], c.abi_encode()[..]);
    }

    #[test]
    fn encoding_round_trips() {
        let c = sample();
        let back = ConfigV3::abi_decode(&c.abi_encode()).unwrap();
        assert_eq!(back, c);
        let mut empty = sample();
        empty.parts.clear();
        empty.outcome_of.clear();
        empty.kind_words.clear();
        empty.verdict_labels.clear();
        assert_eq!(ConfigV3::abi_decode(&empty.abi_encode()).unwrap(), empty);
    }

    #[test]
    fn head_and_offsets() {
        let c = sample();
        let e = c.abi_encode();
        assert_eq!(&e[..32], &word_u256(U256::from(32u8)));
        let t = &e[32..];
        // The offset of `parts` (field 3) is the end of the 35-word head.
        assert_eq!(U256::from_be_bytes::<32>(t[64..96].try_into().unwrap()), U256::from(35 * 32));
        // runLabels starts at word 21.
        assert_eq!(&t[21 * 32..22 * 32], c.run_labels.cell.as_slice());
        assert_eq!(&t[25 * 32..26 * 32], c.run_labels.succ.as_slice());
        // The last head word is ratePerForward.
        assert_eq!(&t[34 * 32..35 * 32], &word_u256(U256::from(36u8)));
    }

    #[test]
    fn arrays_match_the_abi_code_of_alloy() {
        // The tail of `parts` is the length and the elements, as alloy writes
        // abi.encode(Part[]) after its offset word.
        let c = sample();
        let t = c.tuple_encoding();
        let alloy_parts = c.parts.abi_encode();
        let len_and_elements = &alloy_parts[32..];
        assert_eq!(&t[35 * 32..35 * 32 + len_and_elements.len()], len_and_elements);
        let words: Vec<B256> = c.kind_words.clone();
        let alloy_words = words.abi_encode();
        assert_eq!(alloy_words.len(), 32 + 32 + 64);
    }

    #[test]
    fn json_round_trips() {
        let c = sample();
        let v = c.to_json();
        assert_eq!(ConfigV3::from_json(&v).unwrap(), c);
    }

    #[test]
    fn json_refuses_a_missing_or_unknown_field() {
        let mut v = sample().to_json();
        v.as_object_mut().unwrap().remove("ratePerForward");
        assert!(ConfigV3::from_json(&v).is_err());
        let mut v = sample().to_json();
        v.as_object_mut().unwrap().insert("extra".into(), json!(1));
        assert!(ConfigV3::from_json(&v).is_err());
    }

    #[test]
    fn json_takes_numbers_and_names() {
        let mut v = sample().to_json();
        v["route"] = json!(2);
        v["outcomeOf"] = json!([1, "No", 0]);
        v["submitBond"] = json!("0x08");
        let c = ConfigV3::from_json(&v).unwrap();
        assert_eq!(c, sample());
        v["route"] = json!(3);
        assert!(ConfigV3::from_json(&v).is_err());
    }

    #[test]
    fn decode_refuses_short_data_and_wide_values() {
        let e = sample().abi_encode();
        assert!(ConfigV3::abi_decode(&e[..e.len() - 1]).is_err());
        let mut wide = e.clone();
        // The first byte of the route word (field 5, word 4 of the tuple).
        wide[32 + 4 * 32] = 1;
        assert!(ConfigV3::abi_decode(&wide).is_err());
    }

    #[test]
    fn constructor_args_and_address() {
        let c = sample();
        let token = Address::repeat_byte(0xaa);
        let args = c.constructor_args(token, 1000, Address::repeat_byte(0xbb));
        assert_eq!(&args[12..32], token.as_slice());
        assert_eq!(&args[32..64], &word_u256(U256::from(128u8)));
        assert_eq!(&args[128..], c.tuple_encoding().as_slice());
        let a = c.instance_address(Address::repeat_byte(0xcc), &[0x60, 0x00], token, 1000, Address::repeat_byte(0xbb));
        let mut init = vec![0x60, 0x00];
        init.extend_from_slice(&args);
        let mut pre = vec![0xff];
        pre.extend_from_slice(Address::repeat_byte(0xcc).as_slice());
        pre.extend_from_slice(&[0u8; 32]);
        pre.extend_from_slice(keccak256(init).as_slice());
        assert_eq!(a.as_slice(), &keccak256(pre)[12..]);
    }
}
