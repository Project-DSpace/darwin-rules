//! The inputs of a run (`MACHINE.md`, section 2), the two lazy values
//! (section 4.2) and their expansions (section 7).
//!
//! A run has a 256-bit argument, the five run labels and a list of parts.
//! Each part is three label hashes, in the order in which the contract
//! call `partLabels(i)` gives them. Every label is kept as its label hash,
//! the keccak256 of its bytes (`FORMAT.md`, section 3).

use std::fmt;

use form::{Key, hex, keccak256};

/// An unsigned 256-bit number, as 32 bytes with the most significant byte
/// first (the order of an EVM word).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct U256(pub [u8; 32]);

impl U256 {
    /// The number 0.
    pub const ZERO: U256 = U256([0; 32]);
    /// The number 2^256 − 1.
    pub const MAX: U256 = U256([0xff; 32]);

    /// The number of a `u128`.
    pub fn from_u128(v: u128) -> U256 {
        let mut b = [0u8; 32];
        b[16..].copy_from_slice(&v.to_be_bytes());
        U256(b)
    }

    /// The number 2^k, for k from 0 to 255. `None` for a larger k.
    pub fn pow2(k: u32) -> Option<U256> {
        if k > 255 {
            return None;
        }
        let mut b = [0u8; 32];
        b[31 - (k / 8) as usize] = 1u8 << (k % 8);
        Some(U256(b))
    }

    /// Whether the number is 0.
    pub fn is_zero(&self) -> bool {
        self.0.iter().all(|&b| b == 0)
    }

    /// The number minus 1. `None` for 0.
    pub fn minus_one(&self) -> Option<U256> {
        if self.is_zero() {
            return None;
        }
        let mut out = self.0;
        for b in out.iter_mut().rev() {
            if *b == 0 {
                *b = 0xff;
            } else {
                *b -= 1;
                break;
            }
        }
        Some(U256(out))
    }

    /// The number as a `u64`, or `None` when it is 2^64 or more.
    pub fn to_u64(&self) -> Option<u64> {
        if self.0[..24].iter().any(|&b| b != 0) {
            return None;
        }
        let mut low = [0u8; 8];
        low.copy_from_slice(&self.0[24..]);
        Some(u64::from_be_bytes(low))
    }

    /// `self × m + a`, or `None` when the result is 2^256 or more. `m` and
    /// `a` are at most 16, the base of the largest number text read here.
    fn mul_add(&self, m: u32, a: u32) -> Option<U256> {
        let mut out = [0u8; 32];
        let mut carry = a;
        for (o, &b) in out.iter_mut().rev().zip(self.0.iter().rev()) {
            let v = u32::from(b) * m + carry;
            *o = (v & 0xff) as u8;
            carry = v >> 8;
        }
        if carry == 0 { Some(U256(out)) } else { None }
    }

    /// Reads a number from decimal digits, or from hex digits after `0x`.
    /// `None` for any other text, for an empty text, and for a number of
    /// 2^256 or more.
    pub fn parse(text: &str) -> Option<U256> {
        let (digits, base) = match text.strip_prefix("0x") {
            Some(h) => (h, 16u32),
            None => (text, 10u32),
        };
        if digits.is_empty() {
            return None;
        }
        let mut n = U256::ZERO;
        for c in digits.chars() {
            let d = c.to_digit(base)?;
            n = n.mul_add(base, d)?;
        }
        Some(n)
    }
}

impl fmt::Display for U256 {
    /// `0x` and the 64 lowercase hex digits of the number.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "0x{}", hex(&self.0))
    }
}

/// The label hash of the label `()`, which `MACHINE.md` calls U.
pub fn unit_label() -> Key {
    keccak256(b"()")
}

/// The label hash of the labels `Q0`, `Q1` and `Q2`, which `MACHINE.md`
/// calls H0, H1 and H2 (the labels of the rule `meet`, bendtt.lean:189).
pub fn quantity_labels() -> [Key; 3] {
    [keccak256(b"Q0"), keccak256(b"Q1"), keccak256(b"Q2")]
}

/// The five run labels, each a label hash: the fields of the contract's
/// `RunLabels` (`MACHINE.md`, section 2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RunLabels {
    /// The label of a list cell.
    pub cell: Key,
    /// The label of the end of a list.
    pub end: Key,
    /// The label of a part's record.
    pub record: Key,
    /// The label of the natural number zero.
    pub zero: Key,
    /// The label of the successor of a natural number.
    pub succ: Key,
}

impl RunLabels {
    /// The run labels of five labels given by their bytes.
    pub fn of_labels(cell: &[u8], end: &[u8], record: &[u8], zero: &[u8], succ: &[u8]) -> RunLabels {
        RunLabels {
            cell: keccak256(cell),
            end: keccak256(end),
            record: keccak256(record),
            zero: keccak256(zero),
            succ: keccak256(succ),
        }
    }
}

/// One part: three label hashes, in the order of `partLabels(i)`.
pub type Part = [Key; 3];

/// The part of three labels given by their bytes.
pub fn part_of_labels(first: &[u8], second: &[u8], third: &[u8]) -> Part {
    [keccak256(first), keccak256(second), keccak256(third)]
}

/// The five run labels by their bytes. A program that builds the terms of
/// the inputs (the naive evaluator, the kernel's evaluator) needs the
/// labels themselves; the machine needs only their label hashes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RunLabelBytes {
    pub cell: Vec<u8>,
    pub end: Vec<u8>,
    pub record: Vec<u8>,
    pub zero: Vec<u8>,
    pub succ: Vec<u8>,
}

impl RunLabelBytes {
    /// The run labels of five labels given by their bytes.
    pub fn new(cell: &[u8], end: &[u8], record: &[u8], zero: &[u8], succ: &[u8]) -> RunLabelBytes {
        RunLabelBytes {
            cell: cell.to_vec(),
            end: end.to_vec(),
            record: record.to_vec(),
            zero: zero.to_vec(),
            succ: succ.to_vec(),
        }
    }

    /// The label hashes of the five labels.
    pub fn hashes(&self) -> RunLabels {
        RunLabels::of_labels(&self.cell, &self.end, &self.record, &self.zero, &self.succ)
    }
}

/// A part by the bytes of its three labels.
pub type PartBytes = [Vec<u8>; 3];

/// The label hashes of a part given by the bytes of its labels.
pub fn part_hashes(p: &PartBytes) -> Part {
    part_of_labels(&p[0], &p[1], &p[2])
}

/// A lazy value (`MACHINE.md`, section 4.2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Lazy {
    /// The lazy number `m`: Bend's natural number `m`.
    Number(U256),
    /// The lazy list from index `i`: the list of parts `i` to `n − 1`.
    List(u64),
}

/// The shape of an expansion: labels, lazy values and pairs. Every pair of
/// an expansion is at quantity `Q1` and has the data flag true
/// (`MACHINE.md`, section 7).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Shape {
    Label(Key),
    Lazy(Lazy),
    Pair(Box<Shape>, Box<Shape>),
}

fn pair(a: Shape, b: Shape) -> Shape {
    Shape::Pair(Box::new(a), Box::new(b))
}

/// The inputs of one run (`MACHINE.md`, section 2). The number of parts
/// `n` is the length of `parts`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Inputs {
    pub argument: U256,
    pub labels: RunLabels,
    pub parts: Vec<Part>,
}

impl Inputs {
    /// The number of parts, `n`.
    pub fn count(&self) -> u64 {
        self.parts.len() as u64
    }

    /// The expansion of a lazy value (`MACHINE.md`, section 7). It holds
    /// labels, pairs and at most one other lazy value.
    pub fn expand(&self, v: Lazy) -> Shape {
        let unit = || Shape::Label(unit_label());
        let field = |h: Key| pair(Shape::Label(h), Shape::Label(unit_label()));
        match v {
            Lazy::Number(m) => match m.minus_one() {
                None => pair(Shape::Label(self.labels.zero), unit()),
                Some(less) => pair(Shape::Label(self.labels.succ), pair(Shape::Lazy(Lazy::Number(less)), unit())),
            },
            Lazy::List(i) if i < self.count() => {
                let [x, y, z] = self.parts[i as usize];
                let record =
                    pair(Shape::Label(self.labels.record), pair(field(x), pair(field(y), pair(field(z), unit()))));
                let rest = pair(Shape::Lazy(Lazy::List(i + 1)), unit());
                pair(Shape::Label(self.labels.cell), pair(record, rest))
            }
            Lazy::List(_) => pair(Shape::Label(self.labels.end), unit()),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn word(text: &str) -> U256 {
        U256::parse(text).expect("a number")
    }

    #[test]
    fn numbers_read_and_count_down() {
        assert_eq!(word("0"), U256::ZERO);
        assert_eq!(word("255"), U256::from_u128(255));
        assert_eq!(word("0xff"), U256::from_u128(255));
        assert_eq!(word("0xFF"), U256::from_u128(255));
        assert_eq!(word("18446744073709551616"), U256::from_u128(1u128 << 64));
        let max = format!("0x{}", "f".repeat(64));
        assert_eq!(word(&max), U256::MAX);
        let max_dec = "115792089237316195423570985008687907853269984665640564039457584007913129639935";
        assert_eq!(word(max_dec), U256::MAX);
        let over = "115792089237316195423570985008687907853269984665640564039457584007913129639936";
        assert_eq!(U256::parse(over), None);
        assert_eq!(U256::parse(""), None);
        assert_eq!(U256::parse("0x"), None);
        assert_eq!(U256::parse("12a"), None);
        assert_eq!(U256::parse("-1"), None);
        assert_eq!(U256::pow2(0), Some(U256::from_u128(1)));
        assert_eq!(U256::pow2(9), Some(U256::from_u128(512)));
        assert_eq!(U256::pow2(256), None);
        let top = U256::pow2(255).unwrap();
        assert_eq!(top.0[0], 0x80);
        assert_eq!(top.minus_one().unwrap().0[0], 0x7f);
        assert_eq!(top.minus_one().unwrap().0[31], 0xff);
        assert_eq!(U256::ZERO.minus_one(), None);
        assert_eq!(U256::from_u128(1).minus_one(), Some(U256::ZERO));
        assert_eq!(U256::from_u128(256).minus_one(), Some(U256::from_u128(255)));
        assert_eq!(U256::from_u128(7).to_u64(), Some(7));
        assert_eq!(U256::MAX.to_u64(), None);
        assert_eq!(U256::from_u128(255).to_string(), format!("0x{}ff", "0".repeat(62)));
    }

    #[test]
    fn the_constants_of_machine_md() {
        assert_eq!(hex(&unit_label()), "861731d50c3880a2ca1994d5ec287b94b2f4bd832a67d3e41c08177bdd5674fe");
        let [h0, h1, h2] = quantity_labels();
        assert_eq!(hex(&h0), "486ae9bb832dcd7e3f55ca8343cce851e67d0c081c5de35a1fab86f2d63dfea4");
        assert_eq!(hex(&h1), "b2f912b4047b734180970feaadfa8c61ac3599eda687195d1975ff444e5ccb78");
        assert_eq!(hex(&h2), "077c631b4adba29ee04e53952bdf71225db5e5041eae90184f1b231cb45c6f60");
        // FORMAT.md, section 3.
        assert_eq!(hex(&keccak256(b"Zero")), "3983b4460d01879651d35150379070ca757b73fbb4d27d8b95411fbe423d6c71");
        assert_eq!(hex(&keccak256(b"Succ")), "e72ba0b6e99c265e3bd152b67d9228743addf7b083f0bc95a51269b8cc0b3b4c");
    }

    fn inputs(argument: U256, parts: Vec<Part>) -> Inputs {
        Inputs { argument, labels: RunLabels::of_labels(b"Cons", b"Nil", b"Item", b"Zero", b"Succ"), parts }
    }

    fn label(text: &[u8]) -> Shape {
        Shape::Label(keccak256(text))
    }

    #[test]
    fn expansions_of_section_7() {
        let i = inputs(U256::ZERO, vec![part_of_labels(b"Red", b"Green", b"Blue")]);
        assert_eq!(i.expand(Lazy::Number(U256::ZERO)), pair(label(b"Zero"), label(b"()")));
        let top = U256::pow2(255).unwrap();
        assert_eq!(
            i.expand(Lazy::Number(top)),
            pair(label(b"Succ"), pair(Shape::Lazy(Lazy::Number(top.minus_one().unwrap())), label(b"()")))
        );
        assert_eq!(i.expand(Lazy::List(1)), pair(label(b"Nil"), label(b"()")));
        let f = |t: &[u8]| pair(label(t), label(b"()"));
        let record = pair(label(b"Item"), pair(f(b"Red"), pair(f(b"Green"), pair(f(b"Blue"), label(b"()")))));
        assert_eq!(
            i.expand(Lazy::List(0)),
            pair(label(b"Cons"), pair(record, pair(Shape::Lazy(Lazy::List(1)), label(b"()"))))
        );
        // With no parts, the list from 0 is the end.
        assert_eq!(inputs(U256::ZERO, vec![]).expand(Lazy::List(0)), pair(label(b"Nil"), label(b"()")));
    }
}
