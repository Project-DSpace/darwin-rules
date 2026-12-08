//! The packed part, the places of a part's words, the hash chain of a parts
//! list (`STEPS.md` section 13.6) and the snapshot hash (section 13.8).

use std::fmt;

use eval::U256;
use form::{Key, keccak256};

use crate::Address;

/// One part of a copy's parts list, with its kind and qualifier already
/// given as places in the rule set's lists ([`kind_place`],
/// [`qualifier_place`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PackedPart {
    /// The Pools contract.
    pub pools: Address,
    /// The pool id.
    pub id: U256,
    /// The claim word: it must equal the pool's `content`.
    pub claim: Key,
    /// The kind place `k`.
    pub kind: u32,
    /// The qualifier place `q`.
    pub qualifier: u32,
}

/// Why a list cannot be packed or read back.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PackError {
    /// `id_width` is not 1 to 32.
    IdWidth(u8),
    /// A kind or qualifier width is not 1 to 4.
    PlaceWidth(u8),
    /// The pool id of part `index` does not fit in `id_width` bytes.
    IdTooLarge { index: usize },
    /// The kind place of part `index` does not fit in its width.
    KindTooLarge { index: usize },
    /// The qualifier place of part `index` does not fit in its width.
    QualifierTooLarge { index: usize },
    /// The length of the packed bytes is not a whole number of packed parts,
    /// or the length of a packed part is 0.
    NotWholeParts { len: usize, part_len: usize },
}

impl fmt::Display for PackError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            PackError::IdWidth(w) => write!(f, "the id width {w} is not 1 to 32"),
            PackError::PlaceWidth(w) => write!(f, "the place width {w} is not 1 to 4"),
            PackError::IdTooLarge { index } => write!(f, "the pool id of part {index} does not fit in the id width"),
            PackError::KindTooLarge { index } => write!(f, "the kind place of part {index} does not fit in its width"),
            PackError::QualifierTooLarge { index } => {
                write!(f, "the qualifier place of part {index} does not fit in its width")
            }
            PackError::NotWholeParts { len, part_len } => {
                write!(f, "{len} bytes are not a whole number of packed parts of {part_len} bytes")
            }
        }
    }
}

impl std::error::Error for PackError {}

/// The width of a list of `len` entries: the fewest bytes `w`, 1 or more,
/// such that `len < 2^(8w)`. 1 byte for 0 to 255 entries, 2 bytes for 256
/// to 65,535, and so on. A list length of the rule set is a `u32`, so the
/// width of a list of the rule set is 1 to 4.
pub fn width(len: u64) -> u8 {
    let mut w = 1u8;
    while w < 8 && len >> (8 * u32::from(w)) != 0 {
        w += 1;
    }
    w
}

/// The bytes of one packed part: `P = 52 + id_width + kind_width +
/// qualifier_width`.
pub fn part_len(id_width: u8, kind_width: u8, qualifier_width: u8) -> usize {
    52 + usize::from(id_width) + usize::from(kind_width) + usize::from(qualifier_width)
}

/// The place of a part's `kind` word: the lowest `j` below
/// `min(kind_words.len(), kinds)` where `kind_words[j]` equals the word, or
/// `kinds` when there is none (`STEPS.md` section 13.6). The words are
/// compared as they are, with no hash.
pub fn kind_place(word: &Key, kind_words: &[Key], kinds: u32) -> u32 {
    let n = kind_words.len().min(kinds as usize);
    kind_words[..n].iter().position(|w| w == word).map_or(kinds, |j| j as u32)
}

/// The place of a part's `qualifier` word: 0 for the word 0 when
/// `qualifiers` is 1 or more; else the lowest `j` below
/// `min(qualifier_words.len(), qualifiers)` where `qualifier_words[j]`
/// equals the word; else `qualifiers` (`STEPS.md` section 13.6).
pub fn qualifier_place(word: &Key, qualifier_words: &[Key], qualifiers: u32) -> u32 {
    if *word == [0u8; 32] && qualifiers >= 1 {
        return 0;
    }
    let n = qualifier_words.len().min(qualifiers as usize);
    qualifier_words[..n].iter().position(|w| w == word).map_or(qualifiers, |j| j as u32)
}

fn check_widths(id_width: u8, kind_width: u8, qualifier_width: u8) -> Result<(), PackError> {
    if !(1..=32).contains(&id_width) {
        return Err(PackError::IdWidth(id_width));
    }
    for w in [kind_width, qualifier_width] {
        if !(1..=4).contains(&w) {
            return Err(PackError::PlaceWidth(w));
        }
    }
    Ok(())
}

/// The packed parts, one after the other: for each part, `pools` (20
/// bytes), `id` (`id_width` bytes), `claim` (32 bytes), the kind place
/// (`kind_width` bytes) and the qualifier place (`qualifier_width` bytes),
/// big-endian, with no padding (`STEPS.md` section 13.6). A pool id or a
/// place that does not fit in its width is refused.
pub fn pack(parts: &[PackedPart], id_width: u8, kind_width: u8, qualifier_width: u8) -> Result<Vec<u8>, PackError> {
    check_widths(id_width, kind_width, qualifier_width)?;
    let p = part_len(id_width, kind_width, qualifier_width);
    let mut out = Vec::with_capacity(p * parts.len());
    let (iw, kw, qw) = (usize::from(id_width), usize::from(kind_width), usize::from(qualifier_width));
    for (index, part) in parts.iter().enumerate() {
        if part.id.0[..32 - iw].iter().any(|&b| b != 0) {
            return Err(PackError::IdTooLarge { index });
        }
        let k = part.kind.to_be_bytes();
        if k[..4 - kw].iter().any(|&b| b != 0) {
            return Err(PackError::KindTooLarge { index });
        }
        let q = part.qualifier.to_be_bytes();
        if q[..4 - qw].iter().any(|&b| b != 0) {
            return Err(PackError::QualifierTooLarge { index });
        }
        out.extend_from_slice(&part.pools);
        out.extend_from_slice(&part.id.0[32 - iw..]);
        out.extend_from_slice(&part.claim);
        out.extend_from_slice(&k[4 - kw..]);
        out.extend_from_slice(&q[4 - qw..]);
    }
    Ok(out)
}

/// The parts of packed bytes: the inverse of [`pack`].
pub fn unpack(packed: &[u8], id_width: u8, kind_width: u8, qualifier_width: u8) -> Result<Vec<PackedPart>, PackError> {
    check_widths(id_width, kind_width, qualifier_width)?;
    let p = part_len(id_width, kind_width, qualifier_width);
    if !packed.len().is_multiple_of(p) {
        return Err(PackError::NotWholeParts { len: packed.len(), part_len: p });
    }
    let (iw, kw, qw) = (usize::from(id_width), usize::from(kind_width), usize::from(qualifier_width));
    let mut out = Vec::with_capacity(packed.len() / p);
    for b in packed.chunks(p) {
        let mut pools = [0u8; 20];
        pools.copy_from_slice(&b[..20]);
        let mut id = [0u8; 32];
        id[32 - iw..].copy_from_slice(&b[20..20 + iw]);
        let mut claim = [0u8; 32];
        claim.copy_from_slice(&b[20 + iw..52 + iw]);
        let mut k = [0u8; 4];
        k[4 - kw..].copy_from_slice(&b[52 + iw..52 + iw + kw]);
        let mut q = [0u8; 4];
        q[4 - qw..].copy_from_slice(&b[52 + iw + kw..p]);
        out.push(PackedPart {
            pools,
            id: U256(id),
            claim,
            kind: u32::from_be_bytes(k),
            qualifier: u32::from_be_bytes(q),
        });
    }
    Ok(out)
}

/// The hash chain of packed parts: `h_0` to `h_n`, where `h_n = 0` and
/// `h_i = keccak256(part_i ‖ h_(i+1))`. Entry `i` of the result is `h_i`,
/// the hash of the cursor at part `i` and the tail of a chunk that ends
/// before part `i`.
pub fn parts_chain(packed: &[u8], part_len: usize) -> Result<Vec<Key>, PackError> {
    if part_len == 0 || !packed.len().is_multiple_of(part_len) {
        return Err(PackError::NotWholeParts { len: packed.len(), part_len });
    }
    let n = packed.len() / part_len;
    let mut chain = vec![[0u8; 32]; n + 1];
    let mut buf = Vec::with_capacity(part_len + 32);
    for i in (0..n).rev() {
        buf.clear();
        buf.extend_from_slice(&packed[i * part_len..(i + 1) * part_len]);
        buf.extend_from_slice(&chain[i + 1]);
        chain[i] = keccak256(&buf);
    }
    Ok(chain)
}

/// The parts head `h_0` of packed parts; 0 for an empty list.
pub fn parts_head(packed: &[u8], part_len: usize) -> Result<Key, PackError> {
    Ok(parts_chain(packed, part_len)?[0])
}

/// The snapshot hash after one read call that counts one or more parts:
/// `keccak256(abi.encode(s, start, count, outcomes))`, where `s` is the
/// value before and `start`, `count` and `outcomes` are the fields of that
/// call's `PartsRead` event (`STEPS.md` sections 13.8 and 13.9). The
/// snapshot hash is 0 before the first such call.
pub fn snapshot_next(s: &Key, start: &U256, count: &U256, outcomes: &[u8]) -> Key {
    let words = outcomes.len().div_ceil(32);
    let mut b = Vec::with_capacity(32 * (5 + words));
    b.extend_from_slice(s);
    b.extend_from_slice(&start.0);
    b.extend_from_slice(&count.0);
    b.extend_from_slice(&crate::u128_word(0x80));
    b.extend_from_slice(&crate::u128_word(outcomes.len() as u128));
    b.extend_from_slice(outcomes);
    b.resize(32 * (5 + words), 0);
    keccak256(&b)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn part(pools: u8, id: u128, kind: u32, qualifier: u32) -> PackedPart {
        PackedPart { pools: [pools; 20], id: U256::from_u128(id), claim: [0xcc; 32], kind, qualifier }
    }

    #[test]
    fn widths() {
        assert_eq!(width(0), 1);
        assert_eq!(width(255), 1);
        assert_eq!(width(256), 2);
        assert_eq!(width(65_535), 2);
        assert_eq!(width(65_536), 3);
        assert_eq!(width(u64::from(u32::MAX)), 4);
        assert_eq!(width(u64::MAX), 8);
        assert_eq!(part_len(32, 1, 1), 86);
    }

    #[test]
    fn places_of_the_example_of_section_13_6() {
        let kinds = [keccak256(b"Red"), keccak256(b"Green")];
        let quals = [keccak256(b"Light")];
        assert_eq!(kind_place(&keccak256(b"Green"), &kinds, 2), 1);
        assert_eq!(kind_place(&keccak256(b"Blue"), &kinds, 2), 2);
        assert_eq!(qualifier_place(&[0u8; 32], &quals, 1), 0);
        assert_eq!(qualifier_place(&keccak256(b"Light"), &quals, 1), 0);
        assert_eq!(qualifier_place(&keccak256(b"Dark"), &quals, 1), 1);
        // A qualifier of 0 with no qualifier list has no place.
        assert_eq!(qualifier_place(&[0u8; 32], &[], 0), 0);
        // Only the first min(KW, K) words are read; the lowest j is taken.
        let words = [keccak256(b"A"), keccak256(b"B"), keccak256(b"A")];
        assert_eq!(kind_place(&keccak256(b"B"), &words, 1), 1);
        assert_eq!(kind_place(&keccak256(b"A"), &words, 3), 0);
        // The parts end in the bytes 01 00 and 02 00.
        let packed = pack(&[part(1, 7, 1, 0), part(1, 7, 2, 0)], 1, 1, 1).unwrap();
        let p = part_len(1, 1, 1);
        assert_eq!(packed[p - 2..p], [0x01, 0x00]);
        assert_eq!(packed[2 * p - 2..], [0x02, 0x00]);
    }

    #[test]
    fn pack_and_unpack() {
        let parts = [part(1, 0x1234, 3, 0), part(2, 0, 0, 300), part(3, u128::from(u16::MAX), 1, 2)];
        let packed = pack(&parts, 2, 1, 2).unwrap();
        assert_eq!(packed.len(), 3 * part_len(2, 1, 2));
        assert_eq!(packed[..20], [1u8; 20]);
        assert_eq!(packed[20..22], [0x12, 0x34]);
        assert_eq!(packed[22..54], [0xcc; 32]);
        assert_eq!(packed[54..57], [0x03, 0x00, 0x00]);
        assert_eq!(unpack(&packed, 2, 1, 2).unwrap(), parts.to_vec());
        assert_eq!(pack(&[part(1, 0x1_0000, 0, 0)], 2, 1, 1), Err(PackError::IdTooLarge { index: 0 }));
        assert_eq!(pack(&[part(1, 1, 256, 0)], 2, 1, 1), Err(PackError::KindTooLarge { index: 0 }));
        assert_eq!(pack(&[part(1, 1, 0, 256)], 2, 1, 1), Err(PackError::QualifierTooLarge { index: 0 }));
        assert_eq!(pack(&[], 0, 1, 1), Err(PackError::IdWidth(0)));
        assert_eq!(pack(&[], 33, 1, 1), Err(PackError::IdWidth(33)));
        assert_eq!(pack(&[], 1, 5, 1), Err(PackError::PlaceWidth(5)));
        assert_eq!(pack(&[], 32, 4, 4), Ok(Vec::new()));
        assert!(unpack(&packed[1..], 2, 1, 2).is_err());
        // A pool id of 32 bytes.
        let big = PackedPart { pools: [9; 20], id: U256::MAX, claim: [1; 32], kind: u32::MAX, qualifier: 0 };
        let packed = pack(&[big], 32, 4, 1).unwrap();
        assert_eq!(unpack(&packed, 32, 4, 1).unwrap(), vec![big]);
    }

    #[test]
    fn the_chain() {
        let p = part_len(1, 1, 1);
        assert_eq!(parts_head(&[], p).unwrap(), [0u8; 32]);
        assert_eq!(parts_chain(&[], p).unwrap(), vec![[0u8; 32]]);
        let packed = pack(&[part(1, 1, 0, 0), part(2, 2, 1, 0)], 1, 1, 1).unwrap();
        let chain = parts_chain(&packed, p).unwrap();
        assert_eq!(chain.len(), 3);
        assert_eq!(chain[2], [0u8; 32]);
        let mut b = packed[p..].to_vec();
        b.extend_from_slice(&[0u8; 32]);
        assert_eq!(chain[1], keccak256(&b));
        let mut b = packed[..p].to_vec();
        b.extend_from_slice(&chain[1]);
        assert_eq!(chain[0], keccak256(&b));
        assert_eq!(parts_head(&packed, p).unwrap(), chain[0]);
        assert!(parts_head(&packed[1..], p).is_err());
        assert!(parts_head(&packed, 0).is_err());
    }

    #[test]
    fn the_snapshot_encoding() {
        let s = [7u8; 32];
        let out = [1u8, 2, 3];
        let mut b = Vec::new();
        b.extend_from_slice(&s);
        b.extend_from_slice(&U256::from_u128(5).0);
        b.extend_from_slice(&U256::from_u128(3).0);
        b.extend_from_slice(&U256::from_u128(0x80).0);
        b.extend_from_slice(&U256::from_u128(3).0);
        let mut last = [0u8; 32];
        last[..3].copy_from_slice(&out);
        b.extend_from_slice(&last);
        assert_eq!(snapshot_next(&s, &U256::from_u128(5), &U256::from_u128(3), &out), keccak256(&b));
        // No outcome byte: no data word.
        let mut b = Vec::new();
        b.extend_from_slice(&s);
        b.extend_from_slice(&[0u8; 64]);
        b.extend_from_slice(&U256::from_u128(0x80).0);
        b.extend_from_slice(&[0u8; 32]);
        assert_eq!(snapshot_next(&s, &U256::ZERO, &U256::ZERO, &[]), keccak256(&b));
    }
}
