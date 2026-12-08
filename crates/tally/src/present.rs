//! The presented list (`FORMAT.md` sections 17 and 18), the number of words
//! of the answer table (`STEPS.md` section 13.10) and the list hash
//! (section 13.9).
//!
//! A list is given two ways: by the places `[k, q, v]` of each entry, and by
//! the label triple of each entry, `[kinds[k], qualifiers[q], verdicts[v]]`.

use std::fmt;

use eval::U256;
use form::{Key, keccak256};

use crate::decl::{Mode, RuleSet};
use crate::{Address, address_word, u128_word};

/// Why a list cannot be made.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PresentError {
    /// The counters are not one for each class: `K × Q × V` of the rule set.
    CountsLength { classes: u128, counts: usize },
    /// The rule set is in the mode `Listed`: its list is the parts list.
    Listed,
    /// The binary-count encoding requires at least 2 kinds, 1 qualifier and
    /// 4 verdicts.
    BinaryLists,
    /// The list has more entries than this machine can hold in memory.
    TooLong,
}

impl fmt::Display for PresentError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            PresentError::CountsLength { classes, counts } => {
                write!(f, "the rule set has {classes} classes, and {counts} counters are given")
            }
            PresentError::Listed => write!(f, "a rule set in the mode Listed has no list of counts"),
            PresentError::BinaryLists => {
                write!(f, "the binary-count encoding requires at least 2 kinds, 1 qualifier and 4 verdicts")
            }
            PresentError::TooLong => write!(f, "the list has more entries than this machine can hold"),
        }
    }
}

impl std::error::Error for PresentError {}

/// A present class after the projection, and its count.
struct Class {
    place: [u32; 3],
    count: u128,
}

/// The present classes after the projection, in class order (`FORMAT.md`
/// sections 17.1 and 17.2). A count after the projection is the sum of at
/// most `K × Q` counters of 64 bits, so it is below 2^128.
fn classes(rs: &RuleSet, counts: &[u64]) -> Result<Vec<Class>, PresentError> {
    let (k, q, v) = rs.lengths();
    let all = k as u128 * q as u128 * v as u128;
    if all != counts.len() as u128 {
        return Err(PresentError::CountsLength { classes: all, counts: counts.len() });
    }
    let k2 = if rs.keep_kind { k } else { k.min(1) };
    let q2 = if rs.keep_qualifier { q } else { q.min(1) };
    let mut out = Vec::new();
    for kp in 0..k2 {
        let ks = if rs.keep_kind { kp..kp + 1 } else { 0..k };
        for qp in 0..q2 {
            let qs = if rs.keep_qualifier { qp..qp + 1 } else { 0..q };
            for vp in 0..v {
                let mut count = 0u128;
                for kk in ks.clone() {
                    for qq in qs.clone() {
                        count += u128::from(counts[(kk * q + qq) * v + vp]);
                    }
                }
                if count > 0 {
                    out.push(Class { place: [kp as u32, qp as u32, vp as u32], count });
                }
            }
        }
    }
    Ok(out)
}

/// `min(count, bound)` for a 256-bit bound.
fn min_u256(count: u128, bound: &U256) -> u128 {
    if bound.0[..16].iter().any(|&b| b != 0) {
        return count;
    }
    let mut low = [0u8; 16];
    low.copy_from_slice(&bound.0[16..]);
    count.min(u128::from_be_bytes(low))
}

/// The entries that a class gives in a list of one entry for each counted
/// part up to a bound: `min(count, cap)`, `min(count, argument)` or `count`.
fn entries(rs: &RuleSet, argument: &U256, count: u128) -> u128 {
    match rs.mode {
        Mode::Capped => min_u256(count, &rs.cap),
        Mode::CappedByArgument => min_u256(count, argument),
        Mode::Sorted | Mode::BinaryCounts | Mode::Listed => count,
    }
}

/// The base-4 digits of a 256-bit number, the most significant first, with
/// no leading zero digit; the one digit 0 for 0 (`FORMAT.md` section 18.1).
pub fn digits(n: &U256) -> Vec<u8> {
    let mut out = Vec::new();
    for &b in &n.0 {
        for shift in [6u32, 4, 2, 0] {
            let d = (b >> shift) & 3;
            if d != 0 || !out.is_empty() {
                out.push(d);
            }
        }
    }
    if out.is_empty() {
        out.push(0);
    }
    out
}

fn len_of(n: u128) -> Result<usize, PresentError> {
    usize::try_from(n).map_err(|_| PresentError::TooLong)
}

/// The list of Bend's `Tally.present`, by places: for each present class
/// in class order, after the projection, `min(count, cap)` entries in the
/// mode `Capped`, `min(count, argument)` in the mode `CappedByArgument`, and
/// `count` in the modes `Sorted` and `BinaryCounts`. In the modes `Capped`,
/// `CappedByArgument` and `Sorted` this is the presented list. In the mode
/// `BinaryCounts` it is the sorted list, not the presented list, which is
/// [`encode_counts_places`]'s. `counts` holds one counter for each class
/// index `(k × Q + q) × V + v`, before the projection.
pub fn present_places(rs: &RuleSet, argument: &U256, counts: &[u64]) -> Result<Vec<[u32; 3]>, PresentError> {
    if rs.mode == Mode::Listed {
        return Err(PresentError::Listed);
    }
    let cs = classes(rs, counts)?;
    let mut total = 0u128;
    for c in &cs {
        total = total.checked_add(entries(rs, argument, c.count)).ok_or(PresentError::TooLong)?;
    }
    let mut out = Vec::new();
    out.try_reserve_exact(len_of(total)?).map_err(|_| PresentError::TooLong)?;
    for c in &cs {
        for _ in 0..entries(rs, argument, c.count) {
            out.push(c.place);
        }
    }
    Ok(out)
}

/// The binary-count encoding of the argument and the counts, by places
/// (`FORMAT.md` section 18): the base-4 digits of `argument`, then for each
/// present class in class order, after the projection, a header with the
/// places of the class and the base-4 digits of its count. A digit `d` has
/// the places `(0, 0, d)` when another digit of the same number follows it,
/// and `(1, 0, d)` on the last digit. It is the presented list of the mode
/// `BinaryCounts`; it reads the lists and the projection of the rule set in
/// any mode but `Listed`.
pub fn encode_counts_places(rs: &RuleSet, argument: &U256, counts: &[u64]) -> Result<Vec<[u32; 3]>, PresentError> {
    if rs.mode == Mode::Listed {
        return Err(PresentError::Listed);
    }
    let (k, q, v) = rs.lengths();
    if k < 2 || q < 1 || v < 4 {
        return Err(PresentError::BinaryLists);
    }
    let cs = classes(rs, counts)?;
    let mut out = Vec::new();
    let number = |out: &mut Vec<[u32; 3]>, n: &U256| {
        let ds = digits(n);
        let last = ds.len() - 1;
        for (i, d) in ds.into_iter().enumerate() {
            out.push([u32::from(i == last), 0, u32::from(d)]);
        }
    };
    number(&mut out, argument);
    for c in &cs {
        out.push(c.place);
        number(&mut out, &U256::from_u128(c.count));
    }
    Ok(out)
}

/// The label triple of each entry of a list of places.
fn labels(rs: &RuleSet, places: &[[u32; 3]]) -> Vec<[Key; 3]> {
    let l = &rs.lists;
    places.iter().map(|[k, q, v]| [l.kinds[*k as usize], l.qualifiers[*q as usize], l.verdicts[*v as usize]]).collect()
}

/// [`present_places`], as label triples.
pub fn present(rs: &RuleSet, argument: &U256, counts: &[u64]) -> Result<Vec<[Key; 3]>, PresentError> {
    Ok(labels(rs, &present_places(rs, argument, counts)?))
}

/// [`encode_counts_places`], as label triples.
pub fn encode_counts(rs: &RuleSet, argument: &U256, counts: &[u64]) -> Result<Vec<[Key; 3]>, PresentError> {
    Ok(labels(rs, &encode_counts_places(rs, argument, counts)?))
}

/// The presented list of a frozen copy, by places: [`encode_counts_places`]
/// in the mode `BinaryCounts`, else [`present_places`]. The copy's
/// `presented()`, its memo key and its answer table use this list.
pub fn presented_places(rs: &RuleSet, argument: &U256, counts: &[u64]) -> Result<Vec<[u32; 3]>, PresentError> {
    if rs.mode == Mode::BinaryCounts {
        encode_counts_places(rs, argument, counts)
    } else {
        present_places(rs, argument, counts)
    }
}

/// [`presented_places`], as label triples.
pub fn presented(rs: &RuleSet, argument: &U256, counts: &[u64]) -> Result<Vec<[Key; 3]>, PresentError> {
    Ok(labels(rs, &presented_places(rs, argument, counts)?))
}

/// `a + b` for 256-bit numbers kept as four 64-bit limbs, the least
/// significant first. The sums of this module are below 2^256.
fn add(a: &mut [u64; 4], b: u128) {
    let mut carry = b;
    for limb in a.iter_mut() {
        let s = u128::from(*limb) + (carry & u128::from(u64::MAX));
        *limb = s as u64;
        carry = (carry >> 64) + (s >> 64);
        if carry == 0 {
            break;
        }
    }
}

pub(crate) fn limbs_u256(a: &[u64; 4]) -> U256 {
    let mut b = [0u8; 32];
    for (i, limb) in a.iter().enumerate() {
        b[24 - 8 * i..32 - 8 * i].copy_from_slice(&limb.to_be_bytes());
    }
    U256(b)
}

/// `m`, the length of the presented list, without the list: the sum of the
/// entries of each present class in the modes `Capped`, `CappedByArgument`
/// and `Sorted`, and `D(a)` plus `1 + D(count)` for each present class in
/// the mode `BinaryCounts`, where `D(n)` is the number of base-4 digits of
/// `n` (`FORMAT.md` sections 17.3 and 18.2). In the mode `Sorted`, `m` can be
/// above 2^128.
pub fn size(rs: &RuleSet, argument: &U256, counts: &[u64]) -> Result<U256, PresentError> {
    if rs.mode == Mode::Listed {
        return Err(PresentError::Listed);
    }
    let mut m = [0u64; 4];
    if rs.mode == Mode::BinaryCounts {
        let (k, q, v) = rs.lengths();
        if k < 2 || q < 1 || v < 4 {
            return Err(PresentError::BinaryLists);
        }
        add(&mut m, digits(argument).len() as u128);
        for c in classes(rs, counts)? {
            add(&mut m, 1 + digits(&U256::from_u128(c.count)).len() as u128);
        }
    } else {
        for c in classes(rs, counts)? {
            add(&mut m, entries(rs, argument, c.count));
        }
    }
    Ok(limbs_u256(&m))
}

/// `w`, the number of storage words of the answer table that the first step
/// call writes (`STEPS.md` section 13.10): in the modes `Capped`,
/// `CappedByArgument` and `Sorted`, one word for each class that gives one
/// or more entries; in the mode `BinaryCounts`, `ceil(m / 2)`; in the mode
/// `Listed`, 0.
pub fn answer_words(rs: &RuleSet, argument: &U256, counts: &[u64]) -> Result<u128, PresentError> {
    match rs.mode {
        Mode::Listed => Ok(0),
        Mode::BinaryCounts => {
            let m = size(rs, argument, counts)?;
            // m is below 2^128: at most 128 digits of the argument and, for
            // each of fewer than 2^96 classes, a header and at most 64 digits.
            let mut low = [0u8; 16];
            low.copy_from_slice(&m.0[16..]);
            Ok(u128::from_be_bytes(low).div_ceil(2))
        }
        _ => Ok(classes(rs, counts)?.iter().filter(|c| entries(rs, argument, c.count) > 0).count() as u128),
    }
}

/// The `listHash` of the events `Frozen` and `Settled`:
/// `keccak256(abi.encode(ruleSet, argument, counts))`, with `counts` the
/// `uint64[]` of `tally()` (`STEPS.md` section 13.9). It is 0 in the mode
/// `Listed`, which the caller knows from the rule set.
pub fn list_hash(rule_set: &Address, argument: &U256, counts: &[u64]) -> Key {
    let mut b = Vec::with_capacity(32 * (4 + counts.len()));
    b.extend_from_slice(&address_word(rule_set));
    b.extend_from_slice(&argument.0);
    b.extend_from_slice(&u128_word(0x60));
    b.extend_from_slice(&u128_word(counts.len() as u128));
    for c in counts {
        b.extend_from_slice(&u128_word(u128::from(*c)));
    }
    keccak256(&b)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::decl::{LabelLists, Maps};
    use eval::RunLabels;

    fn h(s: &str) -> Key {
        keccak256(s.as_bytes())
    }

    fn rs(mode: Mode, cap: u128, k: usize, q: usize, v: usize) -> RuleSet {
        RuleSet {
            mode,
            keep_kind: true,
            keep_qualifier: true,
            reading_of: [0; 4],
            lists: LabelLists {
                kinds: (0..k).map(|i| h(&format!("K{i}"))).collect(),
                qualifiers: (0..q).map(|i| h(&format!("Q{i}"))).collect(),
                verdicts: (0..v).map(|i| h(&format!("V{i}"))).collect(),
            },
            maps: Maps::default(),
            evaluator: [0; 20],
            evaluator_code_hash: [0; 32],
            declaration: [0; 32],
            entry_key: [0; 32],
            counts_key: [0; 32],
            cap: U256::from_u128(cap),
            run_labels: RunLabels { cell: [0; 32], end: [0; 32], record: [0; 32], zero: [0; 32], succ: [0; 32] },
        }
    }

    /// The counts of the example of `FORMAT.md` section 17.3: K 2, Q 1, V 4;
    /// 5 of (0, 0, 0), 2 of (0, 0, 1), 1 of (1, 0, 3).
    fn example_counts() -> Vec<u64> {
        let mut c = vec![0u64; 8];
        c[0] = 5;
        c[1] = 2;
        c[7] = 1;
        c
    }

    #[test]
    fn the_example_of_section_17_3() {
        let c = example_counts();
        let a2 = U256::from_u128(2);
        let r = rs(Mode::Capped, 1, 2, 1, 4);
        assert_eq!(present_places(&r, &U256::ZERO, &c).unwrap(), vec![[0, 0, 0], [0, 0, 1], [1, 0, 3]]);
        let r = rs(Mode::CappedByArgument, 0, 2, 1, 4);
        assert_eq!(present_places(&r, &a2, &c).unwrap(), vec![[0, 0, 0], [0, 0, 0], [0, 0, 1], [0, 0, 1], [1, 0, 3]]);
        let r = rs(Mode::Sorted, 0, 2, 1, 4);
        let sorted = present_places(&r, &U256::ZERO, &c).unwrap();
        assert_eq!(sorted.len(), 8);
        assert_eq!(sorted[4], [0, 0, 0]);
        assert_eq!(sorted[5], [0, 0, 1]);
        assert_eq!(sorted[7], [1, 0, 3]);
        let mut r = rs(Mode::Capped, 1, 2, 1, 4);
        r.keep_kind = false;
        assert_eq!(present_places(&r, &U256::ZERO, &c).unwrap(), vec![[0, 0, 0], [0, 0, 1], [0, 0, 3]]);
        // The words of the answer table (STEPS.md section 13.10).
        assert_eq!(answer_words(&rs(Mode::Capped, 1, 2, 1, 4), &U256::ZERO, &c).unwrap(), 3);
        assert_eq!(answer_words(&rs(Mode::CappedByArgument, 0, 2, 1, 4), &a2, &c).unwrap(), 3);
        assert_eq!(answer_words(&rs(Mode::Sorted, 0, 2, 1, 4), &U256::ZERO, &c).unwrap(), 3);
        let r0 = rs(Mode::Capped, 0, 2, 1, 4);
        assert_eq!(present_places(&r0, &U256::ZERO, &c).unwrap(), Vec::<[u32; 3]>::new());
        assert_eq!(answer_words(&r0, &U256::ZERO, &c).unwrap(), 0);
        assert_eq!(size(&r0, &U256::ZERO, &c).unwrap(), U256::ZERO);
    }

    #[test]
    fn worked_example_5() {
        let r = rs(Mode::BinaryCounts, 0, 2, 1, 4);
        let c = example_counts();
        let want: [[u32; 3]; 9] =
            [[0, 0, 1], [1, 0, 2], [0, 0, 0], [0, 0, 1], [1, 0, 1], [0, 0, 1], [1, 0, 2], [1, 0, 3], [1, 0, 1]];
        let six = U256::from_u128(6);
        assert_eq!(encode_counts_places(&r, &six, &c).unwrap(), want);
        assert_eq!(presented_places(&r, &six, &c).unwrap(), want);
        assert_eq!(size(&r, &six, &c).unwrap(), U256::from_u128(9));
        assert_eq!(answer_words(&r, &six, &c).unwrap(), 5);
        // present in the mode BinaryCounts is the sorted list.
        assert_eq!(present_places(&r, &six, &c).unwrap().len(), 8);
        let labels = encode_counts(&r, &six, &c).unwrap();
        assert_eq!(labels[0], [h("K0"), h("Q0"), h("V1")]);
        assert_eq!(labels[1], [h("K1"), h("Q0"), h("V2")]);
    }

    #[test]
    fn worked_example_6() {
        let mut r = rs(Mode::BinaryCounts, 0, 2, 5, 4);
        let idx = |k: usize, q: usize, v: usize| (k * 5 + q) * 4 + v;
        let mut c = [0u64; 40];
        c[idx(0, 1, 0)] = 1;
        c[idx(1, 0, 0)] = 600;
        c[idx(1, 0, 2)] = 100;
        c[idx(1, 2, 1)] = 250;
        c[idx(1, 3, 3)] = 50;
        let want: [[u32; 3]; 23] = [
            [1, 0, 0],
            [0, 1, 0],
            [1, 0, 1],
            [1, 0, 0],
            [0, 0, 2],
            [0, 0, 1],
            [0, 0, 1],
            [0, 0, 2],
            [1, 0, 0],
            [1, 0, 2],
            [0, 0, 1],
            [0, 0, 2],
            [0, 0, 1],
            [1, 0, 0],
            [1, 2, 1],
            [0, 0, 3],
            [0, 0, 3],
            [0, 0, 2],
            [1, 0, 2],
            [1, 3, 3],
            [0, 0, 3],
            [0, 0, 0],
            [1, 0, 2],
        ];
        assert_eq!(encode_counts_places(&r, &U256::ZERO, &c).unwrap(), want);
        // With keepQualifier false: 1 of (0,0,0), 600 of (1,0,0), 250 of
        // (1,0,1), 100 of (1,0,2) and 50 of (1,0,3), in this order.
        r.keep_qualifier = false;
        let l = encode_counts_places(&r, &U256::ZERO, &c).unwrap();
        // The counts 250 and 100 both have four digits, so the headers keep
        // the 0-based places 1, 3, 9, 14 and 19 of the list above.
        assert_eq!(l.len(), 23);
        let headers = [l[1], l[3], l[9], l[14], l[19]];
        assert_eq!(headers, [[0, 0, 0], [1, 0, 0], [1, 0, 1], [1, 0, 2], [1, 0, 3]]);
    }

    #[test]
    fn digits_and_large_numbers() {
        assert_eq!(digits(&U256::ZERO), vec![0]);
        assert_eq!(digits(&U256::from_u128(3)), vec![3]);
        assert_eq!(digits(&U256::from_u128(4)), vec![1, 0]);
        assert_eq!(digits(&U256::from_u128(600)), vec![2, 1, 1, 2, 0]);
        assert_eq!(digits(&U256::MAX), vec![3; 128]);
        // Counts summed by the projection do not wrap at 64 bits.
        let mut r = rs(Mode::BinaryCounts, 0, 2, 1, 4);
        r.keep_kind = false;
        let mut c = [0u64; 8];
        c[0] = u64::MAX;
        c[4] = u64::MAX;
        let l = encode_counts_places(&r, &U256::ZERO, &c).unwrap();
        // 2 × (2^64 − 1) = 2^65 − 2 has 33 base-4 digits.
        assert_eq!(l.len(), 1 + 1 + 33);
        // The mode Sorted: m above 2^64 without the list.
        let r = rs(Mode::Sorted, 0, 2, 1, 4);
        let c = [u64::MAX; 8];
        assert_eq!(size(&r, &U256::ZERO, &c).unwrap(), U256::from_u128(8 * u128::from(u64::MAX)));
        // A cap above 2^128 caps nothing.
        let mut r = rs(Mode::Capped, 0, 2, 1, 4);
        r.cap = U256::MAX;
        assert_eq!(size(&r, &U256::ZERO, &example_counts()).unwrap(), U256::from_u128(8));
        let mut m = [u64::MAX, u64::MAX, 0, 0];
        add(&mut m, 1);
        assert_eq!(m, [0, 0, 1, 0]);
    }

    #[test]
    fn refusals() {
        let r = rs(Mode::Capped, 1, 2, 1, 4);
        assert_eq!(present(&r, &U256::ZERO, &[0; 7]), Err(PresentError::CountsLength { classes: 8, counts: 7 }));
        assert_eq!(
            encode_counts(&rs(Mode::BinaryCounts, 0, 2, 1, 3), &U256::ZERO, &[0; 6]),
            Err(PresentError::BinaryLists)
        );
        assert_eq!(present(&rs(Mode::Listed, 0, 2, 1, 4), &U256::ZERO, &[0; 8]), Err(PresentError::Listed));
        assert_eq!(answer_words(&rs(Mode::Listed, 0, 2, 1, 4), &U256::ZERO, &[]).unwrap(), 0);
        // Empty lists: no class, an empty list.
        assert_eq!(present(&rs(Mode::Sorted, 0, 0, 0, 0), &U256::ZERO, &[]).unwrap(), Vec::<[Key; 3]>::new());
    }

    #[test]
    fn the_list_hash() {
        let a = [0x11u8; 20];
        let mut b = Vec::new();
        b.extend_from_slice(&address_word(&a));
        b.extend_from_slice(&U256::from_u128(6).0);
        b.extend_from_slice(&U256::from_u128(0x60).0);
        b.extend_from_slice(&U256::from_u128(2).0);
        b.extend_from_slice(&U256::from_u128(5).0);
        b.extend_from_slice(&U256::from_u128(u128::from(u64::MAX)).0);
        assert_eq!(list_hash(&a, &U256::from_u128(6), &[5, u64::MAX]), keccak256(&b));
    }
}
