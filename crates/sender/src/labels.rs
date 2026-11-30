//! The label maps of a configuration and the short-name rule (`STEPS.md`,
//! section 5).

use std::collections::BTreeSet;

use alloy::primitives::{B256, keccak256};
use form::{Group, Kind};

use crate::config::ConfigV3;

/// What the instance makes of a part at its read step.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reading {
    /// The part is recorded with these three label hashes, in the order of
    /// `partLabels`: kind, qualifier, verdict.
    Labels([B256; 3]),
    /// The part's outcome has no reading: the cause `NoReading`.
    NoReading,
    /// The part's kind or qualifier is not in the maps: the cause
    /// `UnknownWord`.
    UnknownWord,
}

/// The label hash of a kind word, or `None` when it is unknown.
pub fn kind_label(c: &ConfigV3, kind: B256) -> Option<B256> {
    // `zip` stops at the shorter list: j below min(kindWords, kindLabels).
    c.kind_words.iter().zip(&c.kind_labels).find(|(w, _)| **w == kind).map(|(_, l)| *l)
}

/// The label hash of a qualifier word, or `None` when it is unknown. The
/// qualifier 0 gives `qualifierLabels[0]`.
pub fn qualifier_label(c: &ConfigV3, qualifier: B256) -> Option<B256> {
    if qualifier == B256::ZERO {
        return c.qualifier_labels.first().copied();
    }
    c.qualifier_words.iter().zip(&c.qualifier_labels).find(|(w, _)| **w == qualifier).map(|(_, l)| *l)
}

/// The label hash of a settled part's outcome (0 `None`, 1 `Yes`, 2 `No`,
/// 3 `Void`), or `None` when it has no reading.
pub fn outcome_label(c: &ConfigV3, outcome: u8) -> Option<B256> {
    if outcome == 0 {
        return Some(c.unruled_label);
    }
    // `zip` stops at the shorter list: j below nv.
    let mut found = None;
    for (o, l) in c.outcome_of.iter().zip(&c.verdict_labels) {
        if *o == outcome && *l != c.unruled_label {
            if found.is_some() {
                return None;
            }
            found = Some(*l);
        }
    }
    found
}

/// What the instance makes of a settled part with this kind, qualifier and
/// outcome: the outcome is read first, then the two words.
pub fn reading(c: &ConfigV3, kind: B256, qualifier: B256, outcome: u8) -> Reading {
    let Some(verdict) = outcome_label(c, outcome) else {
        return Reading::NoReading;
    };
    match (kind_label(c, kind), qualifier_label(c, qualifier)) {
        (Some(k), Some(q)) => Reading::Labels([k, q, verdict]),
        _ => Reading::UnknownWord,
    }
}

/// The verdict index of a run's value `r` (`STEPS.md`, section 6.1):
/// `Some(j)` when the instance ends `Final` with `verdict()` equal to `j`,
/// `None` when it ends `Undecided`.
pub fn verdict_of(c: &ConfigV3, r: B256) -> Option<usize> {
    if r == c.unruled_label {
        return None;
    }
    let j = c.verdict_labels.iter().zip(&c.outcome_of).position(|(l, _)| *l == r)?;
    (c.outcome_of[j] != 0).then_some(j)
}

/// Every label of the groups (of `Lab`, `Mat` and `Enu` nodes), each once,
/// in byte order.
pub fn labels_of(groups: &[Group]) -> Vec<Vec<u8>> {
    let mut set = BTreeSet::new();
    for g in groups {
        for n in g.nodes() {
            match &n.kind {
                Kind::Lab(r) | Kind::Mat(r) => {
                    set.insert(g.label(r).to_vec());
                }
                Kind::Enu(rs) => {
                    for r in rs {
                        set.insert(g.label(r).to_vec());
                    }
                }
                _ => {}
            }
        }
    }
    set.into_iter().collect()
}

/// Why the short-name rule gives no label for a word.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WordError {
    /// No label has the word as its short name.
    None,
    /// More than one label has the word as its short name.
    Many(Vec<Vec<u8>>),
}

impl std::fmt::Display for WordError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            WordError::None => write!(f, "no label of the stored definitions has this short name"),
            WordError::Many(ls) => {
                let names: Vec<String> = ls.iter().map(|l| String::from_utf8_lossy(l).into_owned()).collect();
                write!(f, "more than one label has this short name: {}", names.join(", "))
            }
        }
    }
}

/// The short-name rule: the one label of `labels` whose short name is
/// `word`.
pub fn label_for_word(labels: &[Vec<u8>], word: &[u8]) -> Result<Vec<u8>, WordError> {
    let found: Vec<Vec<u8>> = labels.iter().filter(|l| form::short_name(l) == word).cloned().collect();
    match found.len() {
        0 => Err(WordError::None),
        1 => Ok(found.into_iter().next().unwrap_or_default()),
        _ => Err(WordError::Many(found)),
    }
}

/// One entry of a label map: `(keccak256(word), keccak256(label))`.
pub fn map_entry(labels: &[Vec<u8>], word: &[u8]) -> Result<(B256, B256), WordError> {
    let label = label_for_word(labels, word)?;
    Ok((keccak256(word), keccak256(label)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::abi::{Part, RunLabels};
    use alloy::primitives::{Address, U256};

    fn h(s: &str) -> B256 {
        keccak256(s.as_bytes())
    }

    fn config() -> ConfigV3 {
        ConfigV3 {
            content: B256::ZERO,
            logic: B256::ZERO,
            parts: Vec::<Part>::new(),
            outcome_of: vec![1, 2, 0, 3],
            route: 2,
            rule: B256::ZERO,
            submitter: Address::ZERO,
            submit_bond: 0,
            challenge_bond: 0,
            challenge_window: 0,
            fallback_judge: Address::ZERO,
            fallback_window: 0,
            fallback_fee: 0,
            evaluator: Address::ZERO,
            evaluator_code_hash: B256::ZERO,
            evaluator_gas: 0,
            entry_key: B256::ZERO,
            form_evaluator: Address::ZERO,
            form_evaluator_code_hash: B256::ZERO,
            parts_head: B256::ZERO,
            argument: U256::ZERO,
            run_labels: RunLabels {
                cell: B256::ZERO,
                end: B256::ZERO,
                record: B256::ZERO,
                zero: B256::ZERO,
                succ: B256::ZERO,
            },
            kind_words: vec![h("Red"), h("Green"), h("Red")],
            kind_labels: vec![h("Color.Red"), h("Color.Green")],
            qualifier_words: vec![h("Plus")],
            qualifier_labels: vec![h("Mark.None"), h("Mark.Plus")],
            unruled_label: h("Answer.Open"),
            verdict_labels: vec![h("Answer.Yes"), h("Answer.No"), h("Answer.Never"), h("Answer.Open")],
            rate_per_part_read: U256::ZERO,
            rate_per_eval_step: U256::ZERO,
            rate_per_forward: U256::ZERO,
        }
    }

    #[test]
    fn the_maps() {
        let c = config();
        assert_eq!(kind_label(&c, h("Red")), Some(h("Color.Red")));
        assert_eq!(kind_label(&c, h("Green")), Some(h("Color.Green")));
        // Index 2 is past the shorter list.
        assert_eq!(kind_label(&c, h("Blue")), None);
        assert_eq!(qualifier_label(&c, B256::ZERO), Some(h("Mark.None")));
        let mut empty = config();
        empty.qualifier_labels.clear();
        assert_eq!(qualifier_label(&empty, B256::ZERO), None);
    }

    #[test]
    fn qualifier_words_map_by_index() {
        let c = config();
        // qualifierWords[0] = Plus maps to qualifierLabels[0].
        assert_eq!(qualifier_label(&c, h("Plus")), Some(h("Mark.None")));
        assert_eq!(qualifier_label(&c, h("Minus")), None);
    }

    #[test]
    fn outcomes() {
        let c = config();
        assert_eq!(outcome_label(&c, 0), Some(h("Answer.Open")));
        assert_eq!(outcome_label(&c, 1), Some(h("Answer.Yes")));
        assert_eq!(outcome_label(&c, 2), Some(h("Answer.No")));
        // outcomeOf[3] = Void, but its label is the unruled label: no reading.
        assert_eq!(outcome_label(&c, 3), None);
        let mut two = config();
        two.outcome_of = vec![1, 1];
        assert_eq!(outcome_label(&two, 1), None);
    }

    #[test]
    fn readings_and_verdicts() {
        let c = config();
        assert_eq!(
            reading(&c, h("Red"), B256::ZERO, 1),
            Reading::Labels([h("Color.Red"), h("Mark.None"), h("Answer.Yes")])
        );
        assert_eq!(reading(&c, h("Blue"), B256::ZERO, 3), Reading::NoReading);
        assert_eq!(reading(&c, h("Blue"), B256::ZERO, 1), Reading::UnknownWord);
        assert_eq!(verdict_of(&c, h("Answer.Yes")), Some(0));
        assert_eq!(verdict_of(&c, h("Answer.No")), Some(1));
        // outcomeOf[2] is None.
        assert_eq!(verdict_of(&c, h("Answer.Never")), None);
        assert_eq!(verdict_of(&c, h("Answer.Open")), None);
        assert_eq!(verdict_of(&c, h("Other")), None);
    }

    #[test]
    fn the_short_name_rule() {
        let labels: Vec<Vec<u8>> =
            vec![b"Color.Red".to_vec(), b"Color.Green".to_vec(), b"Light.Red".to_vec(), b"Blue".to_vec()];
        assert_eq!(label_for_word(&labels, b"Green"), Ok(b"Color.Green".to_vec()));
        assert_eq!(label_for_word(&labels, b"Blue"), Ok(b"Blue".to_vec()));
        assert_eq!(label_for_word(&labels, b"Black"), Err(WordError::None));
        assert!(matches!(label_for_word(&labels, b"Red"), Err(WordError::Many(_))));
        assert_eq!(map_entry(&labels, b"Green"), Ok((h("Green"), h("Color.Green"))));
    }

    #[test]
    fn labels_of_a_book() {
        let text = "Color : *(.Q2) =\n  Σx0 : <Red, Green, Blue> -> <()>\n\nPick : Color =\n  (.Red, ())\n";
        let f = form::encode_text(text.as_bytes(), "Pick").unwrap();
        let groups: Vec<Group> = f.groups.iter().map(|g| form::decode(&g.bytes).unwrap()).collect();
        let labels = labels_of(&groups);
        for l in ["Red", "Green", "Blue", "()", "Q2"] {
            assert!(labels.contains(&l.as_bytes().to_vec()), "{l}");
        }
        assert_eq!(label_for_word(&labels, b"Green"), Ok(b"Green".to_vec()));
    }
}
