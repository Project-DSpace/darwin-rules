//! The memo key and the address of a memo (`STEPS.md` section 13.4).

use eval::{RunLabels, U256};
use form::{Key, keccak256};

use crate::decl::{Mode, RuleSet};
use crate::{Address, address_word, u128_word};

/// The key of a run's inputs: `keccak256(abi.encode(evaluator,
/// evaluatorCodeHash, entryKey, argument, runLabels, m, list))`, with `m`
/// the number of entries of `list`. Its input is `352 + 32 + 96 × m` bytes:
/// the evaluator left-padded with zeros, the code hash, the entry key, the
/// argument, the five run labels, `m`, `0x160` (the offset of the list),
/// `m` again (the length of the list), then the kind, qualifier and verdict
/// of each entry (`STEPS.md` section 13.4).
pub fn memo_key(
    evaluator: &Address,
    code_hash: &Key,
    entry_key: &Key,
    argument: &U256,
    run_labels: &RunLabels,
    list: &[[Key; 3]],
) -> Key {
    let m = u128_word(list.len() as u128);
    let mut b = Vec::with_capacity(384 + 96 * list.len());
    b.extend_from_slice(&address_word(evaluator));
    b.extend_from_slice(code_hash);
    b.extend_from_slice(entry_key);
    b.extend_from_slice(&argument.0);
    for k in [&run_labels.cell, &run_labels.end, &run_labels.record, &run_labels.zero, &run_labels.succ] {
        b.extend_from_slice(k);
    }
    b.extend_from_slice(&m);
    b.extend_from_slice(&u128_word(0x160));
    b.extend_from_slice(&m);
    for e in list {
        for k in e {
            b.extend_from_slice(k);
        }
    }
    keccak256(&b)
}

/// The entry and the argument that a copy's run uses: the rule set's
/// `entryKey` with the copy's argument, or, in the mode `BinaryCounts`, the
/// rule set's `countsKey` with the argument 0, because the list holds the
/// argument (`STEPS.md` section 13.4).
pub fn run_inputs(rs: &RuleSet, argument: &U256) -> (Key, U256) {
    if rs.mode == Mode::BinaryCounts { (rs.counts_key, U256::ZERO) } else { (rs.entry_key, *argument) }
}

/// The salt of the memo of the evaluator `evaluator` and the code hash
/// `code_hash`: `keccak256(abi.encode(evaluator, code_hash))`.
pub fn memo_salt(evaluator: &Address, code_hash: &Key) -> Key {
    let mut b = [0u8; 64];
    b[..32].copy_from_slice(&address_word(evaluator));
    b[32..].copy_from_slice(code_hash);
    keccak256(&b)
}

/// The address of the memo of the evaluator `evaluator` and the code hash
/// `code_hash` that the factory at `factory` makes: CREATE2 with the salt
/// of [`memo_salt`] over the memo's creation code followed by
/// `abi.encode(evaluator, code_hash)` (`STEPS.md` section 13.4). This crate
/// holds no creation code: the caller gives the creation code of the memo
/// of the factory that it reads.
pub fn memo_address(factory: &Address, evaluator: &Address, code_hash: &Key, memo_creation_code: &[u8]) -> Address {
    let mut init = Vec::with_capacity(memo_creation_code.len() + 64);
    init.extend_from_slice(memo_creation_code);
    init.extend_from_slice(&address_word(evaluator));
    init.extend_from_slice(code_hash);
    crate::create2(factory, &memo_salt(evaluator, code_hash), &init)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_key_words() {
        let e = [0xaau8; 20];
        let labels = RunLabels { cell: [1; 32], end: [2; 32], record: [3; 32], zero: [4; 32], succ: [5; 32] };
        let list = [[[6u8; 32], [7; 32], [8; 32]], [[9; 32], [10; 32], [11; 32]]];
        let mut b = Vec::new();
        b.extend_from_slice(&[0u8; 12]);
        b.extend_from_slice(&e);
        b.extend_from_slice(&[0xcc; 32]);
        b.extend_from_slice(&[0xdd; 32]);
        b.extend_from_slice(&U256::from_u128(6).0);
        for i in 1..=5u8 {
            b.extend_from_slice(&[i; 32]);
        }
        b.extend_from_slice(&U256::from_u128(2).0);
        b.extend_from_slice(&U256::from_u128(352).0);
        b.extend_from_slice(&U256::from_u128(2).0);
        for i in 6..=11u8 {
            b.extend_from_slice(&[i; 32]);
        }
        assert_eq!(b.len(), 352 + 32 + 96 * 2);
        assert_eq!(memo_key(&e, &[0xcc; 32], &[0xdd; 32], &U256::from_u128(6), &labels, &list), keccak256(&b));
        // The empty list: m 0, no entry word.
        let k0 = memo_key(&e, &[0xcc; 32], &[0xdd; 32], &U256::ZERO, &labels, &[]);
        assert_ne!(k0, memo_key(&e, &[0xcc; 32], &[0xdd; 32], &U256::from_u128(1), &labels, &[]));
    }

    #[test]
    fn the_address() {
        let f = [0x10u8; 20];
        let e = [0x20u8; 20];
        let h = [0x30u8; 32];
        let creation = [0x60u8, 0x80, 0x60, 0x40];
        let mut enc = [0u8; 64];
        enc[12..32].copy_from_slice(&e);
        enc[32..].copy_from_slice(&h);
        assert_eq!(memo_salt(&e, &h), keccak256(&enc));
        let mut init = creation.to_vec();
        init.extend_from_slice(&enc);
        let mut pre = vec![0xffu8];
        pre.extend_from_slice(&f);
        pre.extend_from_slice(&keccak256(&enc));
        pre.extend_from_slice(&keccak256(&init));
        assert_eq!(memo_address(&f, &e, &h, &creation)[..], keccak256(&pre)[12..]);
    }
}
