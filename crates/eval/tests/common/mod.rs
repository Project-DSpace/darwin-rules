//! The fixtures of `fixtures/eval/`: the books, encoded and stored, and the
//! cases of `cases.txt`.

#![allow(dead_code)]

use std::collections::BTreeMap;

use eval::input::{PartBytes, RunLabelBytes, part_hashes};
use eval::{Machine, Part, Status, U256};
use form::{Key, Stored, encode_text, keccak256};

pub const LIB: &str = include_str!("../../../../fixtures/eval/lib.bendtt");
pub const TYPED: &str = include_str!("../../../../fixtures/eval/typed.bendtt");
pub const CASES: &str = include_str!("../../../../fixtures/eval/cases.txt");

/// The entries of `typed.bendtt`.
pub const TYPED_ENTRIES: [&str; 8] = ["Const", "Empty", "Head", "Parity", "IsZero", "Arg", "Rest", "Keep"];

/// The entries of `untyped/`, each with the text of its file.
pub const UNTYPED: [(&str, &str); 7] = [
    ("Loop.self", include_str!("../../../../fixtures/eval/untyped/loop-self.bendtt")),
    ("Loop.let", include_str!("../../../../fixtures/eval/untyped/loop-let.bendtt")),
    ("Erase", include_str!("../../../../fixtures/eval/untyped/erase.bendtt")),
    ("Unused", include_str!("../../../../fixtures/eval/untyped/unused.bendtt")),
    ("Rows", include_str!("../../../../fixtures/eval/untyped/rows.bendtt")),
    ("Partial", include_str!("../../../../fixtures/eval/untyped/partial.bendtt")),
    ("Apply.label", include_str!("../../../../fixtures/eval/untyped/apply-label.bendtt")),
];

/// Every book of the folder as one text.
pub fn all_text() -> String {
    let mut s = String::new();
    s.push_str(LIB);
    s.push('\n');
    s.push_str(TYPED);
    for (_, t) in UNTYPED {
        s.push('\n');
        s.push_str(t);
    }
    s
}

/// What the kernel's evaluator is expected to give on a case.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kernel {
    Same,
    Differ,
    Fuel,
    Skip,
}

/// One line of `cases.txt`.
#[derive(Clone, Debug)]
pub struct Case {
    pub name: String,
    pub entry: String,
    pub argument: U256,
    pub parts: Vec<PartBytes>,
    pub status: Status,
    /// The label hash of the result, or 32 zero bytes.
    pub result: Key,
    pub steps: Option<u64>,
    pub kernel: Kernel,
}

impl Case {
    /// The label hashes of the parts.
    pub fn part_hashes(&self) -> Vec<Part> {
        self.parts.iter().map(part_hashes).collect()
    }

    /// The argument for the naive evaluator and `Term.wnf`, or `None` when
    /// the case says that its input terms are too large to make.
    pub fn small_argument(&self) -> Option<u64> {
        if self.kernel == Kernel::Skip { None } else { self.argument.to_u64() }
    }
}

fn argument(text: &str) -> U256 {
    if let Some(rest) = text.strip_prefix("2^") {
        let (k, minus) = match rest.strip_suffix("-1") {
            Some(k) => (k, true),
            None => (rest, false),
        };
        let k: u32 = k.parse().unwrap_or_else(|_| panic!("not a power of two: {text}"));
        if k == 256 && minus {
            return U256::MAX;
        }
        let p = U256::pow2(k).unwrap_or_else(|| panic!("2^{k} does not fit in 256 bits"));
        return if minus { p.minus_one().expect("a power of two is not zero") } else { p };
    }
    U256::parse(text).unwrap_or_else(|| panic!("not a number: {text}"))
}

fn parts(text: &str) -> Vec<PartBytes> {
    let mut out: Vec<PartBytes> = Vec::new();
    if text == "-" {
        return out;
    }
    for item in text.split(',') {
        let (n, part) = match item.split_once('*') {
            Some((n, p)) => (n.parse::<usize>().unwrap_or_else(|_| panic!("not a count: {item}")), p),
            None => (1, item),
        };
        let labels: Vec<&str> = part.split('/').collect();
        assert_eq!(labels.len(), 3, "a part has three labels: {part}");
        let p: PartBytes =
            [labels[0].as_bytes().to_vec(), labels[1].as_bytes().to_vec(), labels[2].as_bytes().to_vec()];
        for _ in 0..n {
            out.push(p.clone());
        }
    }
    out
}

/// The run labels and the cases of `cases.txt`.
pub fn manifest() -> (RunLabelBytes, Vec<Case>) {
    let mut labels: Option<RunLabelBytes> = None;
    let mut cases: Vec<Case> = Vec::new();
    for line in CASES.lines() {
        let line = line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let f: Vec<&str> = line.split_whitespace().collect();
        if f[0] == "labels" {
            assert_eq!(f.len(), 6, "the labels line has five labels");
            let b = |i: usize| f[i].as_bytes();
            labels = Some(RunLabelBytes::new(b(1), b(2), b(3), b(4), b(5)));
            continue;
        }
        assert_eq!(f.len(), 8, "a case has eight fields: {line}");
        let status = match f[4] {
            "Value" => Status::Value,
            "Stuck" => Status::Stuck,
            s => panic!("not a status: {s}"),
        };
        let result = if f[5] == "-" { [0; 32] } else { keccak256(f[5].as_bytes()) };
        let steps = if f[6] == "-" { None } else { Some(f[6].parse::<u64>().expect("a step count")) };
        let kernel = match f[7] {
            "same" => Kernel::Same,
            "differ" => Kernel::Differ,
            "fuel" => Kernel::Fuel,
            "skip" => Kernel::Skip,
            k => panic!("not a kernel answer: {k}"),
        };
        cases.push(Case {
            name: f[0].to_string(),
            entry: f[1].to_string(),
            argument: argument(f[2]),
            parts: parts(f[3]),
            status,
            result,
            steps,
            kernel,
        });
    }
    (labels.expect("cases.txt has a labels line"), cases)
}

/// Encodes the definition `entry` of `text` and stores its groups, with
/// the store's checks. Returns the entry's key.
pub fn store_entry(store: &mut Stored, text: &str, entry: &str) -> Key {
    let form = encode_text(text.as_bytes(), entry).unwrap_or_else(|e| panic!("{entry} does not encode: {e}"));
    for g in &form.groups {
        store.store(&g.bytes).unwrap_or_else(|r| panic!("{entry}: the store refuses a group: {r}"));
    }
    form.entry
}

/// The stored fixtures and the cases.
pub struct Fixtures {
    pub store: Stored,
    pub keys: BTreeMap<String, Key>,
    pub labels: RunLabelBytes,
    pub cases: Vec<Case>,
}

impl Fixtures {
    /// The key of an entry of the cases.
    pub fn key(&self, entry: &str) -> Key {
        self.keys[entry]
    }

    /// A machine at the start of a case's run.
    pub fn machine(&self, c: &Case) -> Machine<'_> {
        Machine::begin(&self.store, self.key(&c.entry), c.argument, self.labels.hashes(), c.part_hashes())
            .unwrap_or_else(|e| panic!("{}: {e}", c.name))
    }
}

/// Reads the cases and stores the form of every entry they name.
pub fn fixtures() -> Fixtures {
    let text = all_text();
    let (labels, cases) = manifest();
    let mut store = Stored::new();
    let mut keys: BTreeMap<String, Key> = BTreeMap::new();
    for c in &cases {
        if !keys.contains_key(&c.entry) {
            let key = store_entry(&mut store, &text, &c.entry);
            keys.insert(c.entry.clone(), key);
        }
    }
    Fixtures { store, keys, labels, cases }
}
