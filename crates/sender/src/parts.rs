//! The parts list and its hash chain (`STEPS.md`, section 4), the parts
//! file, the snapshot hash and fund ids.

use std::collections::BTreeMap;
use std::path::Path;

use alloy::primitives::{Address, B256, U256, keccak256};
use anyhow::{Context, Result, anyhow, bail};
use serde_json::{Value, json};

use crate::abi::{Part, PartView};
use crate::config::{FilePart, file_part_from_json, part_from_json, part_to_json, part_words};

/// `keccak256(abi.encode(part, next))`: one link of the hash chain.
pub fn link(part: &Part, next: B256) -> B256 {
    let mut b = part_words(part);
    b.extend_from_slice(next.as_slice());
    keccak256(b)
}

/// The hashes `h_0` to `h_n` of a list of `n` parts: `h_n = 0` and
/// `h_i = link(part_i, h_(i+1))`. The list has `n + 1` hashes.
pub fn hashes(parts: &[Part]) -> Vec<B256> {
    let mut h = vec![B256::ZERO; parts.len() + 1];
    for i in (0..parts.len()).rev() {
        h[i] = link(&parts[i], h[i + 1]);
    }
    h
}

/// The parts head `h_0` of a list; 0 for an empty list.
pub fn head(parts: &[Part]) -> B256 {
    hashes(parts)[0]
}

/// Folds `parts` back from `tail`, from the last part to the first, as the
/// instance checks a chunk: the hash of the chunk's first index.
pub fn fold(parts: &[Part], tail: B256) -> B256 {
    parts.iter().rev().fold(tail, |h, p| link(p, h))
}

/// The hashes `h_0` to `h_p` of the first `p` parts of a list, from the
/// hash `h_p` that follows them (for example the publish cursor's hash).
pub fn prefix_hashes(prefix: &[Part], after: B256) -> Vec<B256> {
    let mut h = vec![B256::ZERO; prefix.len() + 1];
    h[prefix.len()] = after;
    for i in (0..prefix.len()).rev() {
        h[i] = link(&prefix[i], h[i + 1]);
    }
    h
}

/// The parts that a tool has, with the hash of every index from 0 to the
/// last part it has: the whole list from a parts file, or the published
/// parts from the logs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Known {
    /// The parts `part_0` to `part_(k-1)`.
    pub parts: Vec<Part>,
    /// The hashes `h_0` to `h_k`.
    pub hashes: Vec<B256>,
    /// Whether the parts are the whole list (`h_k` is 0).
    pub whole: bool,
}

impl Known {
    /// The whole list, checked against the parts head.
    pub fn whole(parts: Vec<Part>, parts_head: B256) -> Result<Known> {
        let hashes = hashes(&parts);
        if hashes[0] != parts_head {
            bail!(
                "the parts give the parts head {:#x}, and the instance's partsHead is {parts_head:#x}: the parts are not the instance's list",
                hashes[0]
            );
        }
        Ok(Known { parts, hashes, whole: true })
    }

    /// The first parts of the list, which end at the hash `after` (the
    /// publish cursor's hash), checked against the parts head.
    pub fn prefix(parts: Vec<Part>, after: B256, parts_head: B256) -> Result<Known> {
        let hashes = prefix_hashes(&parts, after);
        if hashes[0] != parts_head {
            bail!(
                "the {} and the publish cursor's hash give {:#x}, and the instance's partsHead is {parts_head:#x}",
                crate::counted_after_the(parts.len(), "published part", "published parts"),
                hashes[0]
            );
        }
        Ok(Known { parts, whole: after == B256::ZERO, hashes })
    }

    /// The number of parts known.
    pub fn len(&self) -> usize {
        self.parts.len()
    }

    /// Whether no part is known.
    pub fn is_empty(&self) -> bool {
        self.parts.is_empty()
    }

    /// The chunk of the parts from index `from` to `to` (not included) and
    /// its tail `h_to`.
    pub fn chunk(&self, from: usize, to: usize) -> (Vec<Part>, B256) {
        (self.parts[from..to].to_vec(), self.hashes[to])
    }
}

/// The parts of `PartPublished` logs, given as `(index, part)` pairs in any
/// order, as one list from index 0. Two logs of one index must give the
/// same part, and no index may be missing.
pub fn from_published(logs: &[(U256, Part)]) -> Result<Vec<Part>> {
    let mut by_index: BTreeMap<U256, Part> = BTreeMap::new();
    for (i, p) in logs {
        if let Some(old) = by_index.get(i) {
            if old != p {
                bail!("two PartPublished logs give different parts for index {i}");
            }
        } else {
            by_index.insert(*i, p.clone());
        }
    }
    let mut out = Vec::with_capacity(by_index.len());
    for (k, (i, p)) in by_index.into_iter().enumerate() {
        if i != U256::from(k) {
            bail!("no PartPublished log gives index {k}");
        }
        out.push(p);
    }
    Ok(out)
}

/// Reads a parts file (`STEPS.md`, section 4.2): a JSON object whose member
/// `parts` is a list of parts. A member `partsHead`, when present, must be
/// the head of the list. Each part has the 32-byte words `kind` and
/// `qualifier`; a part with the word `null` is refused. The members
/// `kindPlace` and `qualifierPlace` of a parts file of a tally copy are not
/// read here, as no member other than those of section 4.2 is.
pub fn read_file(path: &Path) -> Result<Vec<Part>> {
    let (list, given) = read_json(path)?;
    let parts = list
        .iter()
        .enumerate()
        .map(|(i, p)| {
            if p.get("kind").is_some_and(Value::is_null) || p.get("qualifier").is_some_and(Value::is_null) {
                bail!(
                    "parts[{i}] of {} has the word null as its kind or qualifier: each part of a parts file of a BundleJudgeV3 has 32-byte words kind and qualifier",
                    path.display()
                );
            }
            part_from_json(p, &format!("parts[{i}]"))
        })
        .collect::<Result<Vec<_>>>()?;
    if let Some(given) = given
        && given != head(&parts)
    {
        bail!("the partsHead of {} is not the head of its parts", path.display());
    }
    Ok(parts)
}

/// The list `parts` of a parts file, and its member `partsHead` when it has
/// one, with no check of that head.
fn read_json(path: &Path) -> Result<(Vec<Value>, Option<B256>)> {
    let text = std::fs::read_to_string(path).with_context(|| format!("reading the parts file {}", path.display()))?;
    let v: Value = serde_json::from_str(&text).with_context(|| format!("{} is not JSON", path.display()))?;
    let list = v
        .get("parts")
        .and_then(Value::as_array)
        .ok_or_else(|| anyhow!("{} has no list \"parts\"", path.display()))?
        .clone();
    let given = v.get("partsHead").map(|h| crate::config::json_b256(h, "partsHead")).transpose()?;
    Ok((list, given))
}

/// Reads the parts of a parts file (`STEPS.md`, sections 4.2 and 13.12),
/// and its member `partsHead` when it has one, with no check of that head.
/// Each part has its words `kind` and `qualifier`, each of which may be
/// `null`, and its places `kindPlace` and `qualifierPlace` when it has both
/// ([`file_part_from_json`]). A tally copy has another hash chain (section
/// 13.6), so its caller checks the head ([`crate::tally::from_file`]);
/// [`read_file`] reads the file for a `BundleJudgeV3`.
pub fn read_list(path: &Path) -> Result<(Vec<FilePart>, Option<B256>)> {
    let (list, given) = read_json(path)?;
    let parts = list
        .iter()
        .enumerate()
        .map(|(i, p)| file_part_from_json(p, &format!("parts[{i}]")))
        .collect::<Result<Vec<_>>>()?;
    Ok((parts, given))
}

/// A parts file as JSON, with the head of the list.
pub fn file_json(parts: &[Part]) -> Value {
    json!({
        "partsHead": format!("{:#x}", head(parts)),
        "parts": parts.iter().map(part_to_json).collect::<Vec<_>>(),
    })
}

/// One step of the snapshot hash: `keccak256(abi.encode(s, view))`.
pub fn snapshot_step(s: B256, view: &PartView) -> B256 {
    let mut b = Vec::with_capacity(192);
    b.extend_from_slice(s.as_slice());
    for v in [u64::from(view.stage), u64::from(view.outcome), u64::from(view.settled), view.lock, view.ruleBy] {
        b.extend_from_slice(&U256::from(v).to_be_bytes::<32>());
    }
    keccak256(b)
}

/// The snapshot hash of a list of recorded parts' views.
pub fn snapshot(views: &[PartView]) -> B256 {
    views.iter().fold(B256::ZERO, snapshot_step)
}

/// The fund id of the forward fund of `(pools, id)`:
/// `keccak256(abi.encode(pools, id))`. The step fund's id is 0.
pub fn fund_id(pools: Address, id: U256) -> B256 {
    let mut b = [0u8; 64];
    b[12..32].copy_from_slice(pools.as_slice());
    b[32..].copy_from_slice(&id.to_be_bytes::<32>());
    keccak256(b)
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloy::sol_types::SolValue;

    fn part(n: u8) -> Part {
        Part {
            pools: Address::repeat_byte(n),
            id: U256::from(n),
            claim: B256::repeat_byte(n.wrapping_add(1)),
            kind: B256::repeat_byte(n.wrapping_add(2)),
            qualifier: B256::ZERO,
        }
    }

    #[test]
    fn empty_list_has_head_zero() {
        assert_eq!(head(&[]), B256::ZERO);
        assert_eq!(hashes(&[]), vec![B256::ZERO]);
    }

    #[test]
    fn link_is_abi_encode_of_part_and_hash() {
        let p = part(3);
        let next = B256::repeat_byte(9);
        let want = keccak256((p.clone(), next).abi_encode_params());
        assert_eq!(link(&p, next), want);
    }

    #[test]
    fn chunks_fold_to_their_cursor() {
        let parts: Vec<Part> = (0..7).map(part).collect();
        let known = Known::whole(parts.clone(), head(&parts)).unwrap();
        for from in 0..=7 {
            for to in from..=7 {
                let (chunk, tail) = known.chunk(from, to);
                // The chunk folds to the hash of the list that starts at `from`.
                assert_eq!(fold(&chunk, tail), head(&parts[from..]));
            }
        }
        assert_eq!(known.hashes[7], B256::ZERO);
    }

    #[test]
    fn a_wrong_list_is_refused() {
        let parts: Vec<Part> = (0..3).map(part).collect();
        let mut other = parts.clone();
        other[1].kind = B256::repeat_byte(0xee);
        assert!(Known::whole(other, head(&parts)).is_err());
    }

    #[test]
    fn a_published_prefix_is_checked_against_the_head() {
        let parts: Vec<Part> = (0..5).map(part).collect();
        let h = hashes(&parts);
        let known = Known::prefix(parts[..2].to_vec(), h[2], h[0]).unwrap();
        assert!(!known.whole);
        assert_eq!(known.hashes, h[..3].to_vec());
        assert!(Known::prefix(parts[..2].to_vec(), h[3], h[0]).is_err());
        let refused = |n: usize| Known::prefix(parts[..n].to_vec(), h[3], h[0]).unwrap_err().to_string();
        assert!(refused(1).starts_with("the published part and the publish cursor's hash give 0x"), "{}", refused(1));
        assert!(
            refused(2).starts_with("the 2 published parts and the publish cursor's hash give 0x"),
            "{}",
            refused(2)
        );
        let all = Known::prefix(parts.clone(), B256::ZERO, h[0]).unwrap();
        assert!(all.whole);
        let none = Known::prefix(vec![], h[0], h[0]).unwrap();
        assert!(none.is_empty());
    }

    #[test]
    fn published_logs_in_any_order() {
        let logs = vec![(U256::from(1), part(1)), (U256::from(0), part(0)), (U256::from(1), part(1))];
        assert_eq!(from_published(&logs).unwrap(), vec![part(0), part(1)]);
        let gap = vec![(U256::from(0), part(0)), (U256::from(2), part(2))];
        assert!(from_published(&gap).is_err());
        let differ = vec![(U256::from(0), part(0)), (U256::from(0), part(5))];
        assert!(from_published(&differ).is_err());
    }

    #[test]
    fn parts_file_round_trips() {
        let parts: Vec<Part> = (0..3).map(part).collect();
        let dir = std::env::temp_dir().join(format!("rules-parts-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("parts.json");
        std::fs::write(&path, file_json(&parts).to_string()).unwrap();
        assert_eq!(read_file(&path).unwrap(), parts);
        let mut v = file_json(&parts);
        v["partsHead"] = json!(format!("{:#x}", B256::repeat_byte(1)));
        std::fs::write(&path, v.to_string()).unwrap();
        assert!(read_file(&path).is_err());
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn a_part_of_a_copy_file_has_its_words_or_null_and_both_places() {
        let p = part(1);
        let base = part_to_json(&p);
        // Words only: the part as today.
        let read = file_part_from_json(&base, "p").unwrap();
        assert_eq!(read.words(), Some(p.clone()));
        assert_eq!(read.places, None);
        // Both places, and the word kind null: read, with no word.
        let mut v = base.clone();
        v["kind"] = Value::Null;
        v["kindPlace"] = json!(2);
        v["qualifierPlace"] = json!(0);
        let read = file_part_from_json(&v, "p").unwrap();
        assert_eq!(read.places, Some((2, 0)));
        assert_eq!(read.kind, None);
        assert_eq!(read.qualifier, Some(p.qualifier));
        assert_eq!(read.words(), None);
        // The word null without both places is refused.
        let mut w = base.clone();
        w["qualifier"] = Value::Null;
        assert!(file_part_from_json(&w, "p").is_err());
        w["kindPlace"] = json!(1);
        // Only one of the two places is refused.
        assert!(file_part_from_json(&w, "p").is_err());
        let mut w = base.clone();
        w["qualifierPlace"] = json!(1);
        assert!(file_part_from_json(&w, "p").is_err());
        // A place above 2^32 − 1, or a place that is not a JSON number, is
        // refused.
        let mut w = base.clone();
        w["kindPlace"] = json!(4_294_967_296u64);
        w["qualifierPlace"] = json!(0);
        assert!(file_part_from_json(&w, "p").is_err());
        w["kindPlace"] = json!("1");
        assert!(file_part_from_json(&w, "p").is_err());
        w["kindPlace"] = json!(4_294_967_295u64);
        assert_eq!(file_part_from_json(&w, "p").unwrap().places, Some((u32::MAX, 0)));
        // A BundleJudgeV3 file keeps refusing a part with the word null.
        let dir = std::env::temp_dir().join(format!("rules-parts-null-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("parts.json");
        std::fs::write(&path, json!({ "parts": [v] }).to_string()).unwrap();
        assert!(read_file(&path).is_err());
        assert_eq!(read_list(&path).unwrap().0.len(), 1);
        // A BundleJudgeV3 file reads a part with both words and only one of
        // the places, and ignores the place.
        let mut one = base.clone();
        one["kindPlace"] = json!(1);
        std::fs::write(&path, json!({ "parts": [one] }).to_string()).unwrap();
        assert_eq!(read_file(&path).unwrap(), vec![p.clone()]);
        assert!(read_list(&path).is_err());
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn snapshot_and_fund_id_are_abi_encodings() {
        let v = PartView { stage: 3, outcome: 1, settled: true, lock: 10, ruleBy: 20 };
        let want = keccak256((B256::ZERO, v.clone()).abi_encode_params());
        assert_eq!(snapshot_step(B256::ZERO, &v), want);
        assert_eq!(snapshot(std::slice::from_ref(&v)), want);
        let pools = Address::repeat_byte(4);
        let id = U256::from(77u8);
        assert_eq!(fund_id(pools, id), keccak256((pools, id).abi_encode_params()));
    }
}
