//! The bytes of the tally judge (`STEPS.md` section 13, `FORMAT.md`
//! sections 16 to 18).
//!
//! - [`parts`]: the packed part, the places of a part's words, and the hash
//!   chain of a parts list (`STEPS.md` section 13.6), and the snapshot hash
//!   (section 13.8).
//! - [`args`]: the gas table, the argument bytes of a copy, its code and its
//!   address (section 13.5).
//! - [`decl`]: the declaration decoder (`FORMAT.md` section 16), the rule
//!   set, its code and its address (`STEPS.md` sections 13.2 and 13.3).
//! - [`present`]: the presented list of each mode and the binary-count
//!   encoding (`FORMAT.md` sections 17 and 18), the number of words of the
//!   answer table and the list hash (`STEPS.md` sections 13.9 and 13.10).
//! - [`memo`]: the memo key and the address of a memo (section 13.4).
//! - [`plan`]: the size of the calls of a copy and the thresholds of its gas
//!   table (section 13.10), and the size of the first step call: `w_max`
//!   and `F_1` (sections 13.10 and 13.11).
//!
//! The crate reads no chain and holds no contract code. A function that
//! needs the creation code of a contract takes it as an argument.

pub mod args;
pub mod decl;
pub mod memo;
pub mod parts;
pub mod plan;
pub mod present;

pub use args::{
    ARGS_LEN, Args, ArgsError, COPY_CODE_LEN, GasTable, args_bytes, args_hash, copy_address, copy_code, copy_init_code,
};
pub use decl::{
    DeclError, Declaration, LabelLists, Maps, Mode, RuleSet, RuleSetError, reading_of, rule_set_address,
    rule_set_code_len, rule_set_init_code,
};
pub use eval::{RunLabels, U256};
pub use form::Key;
pub use memo::{memo_address, memo_key, memo_salt, run_inputs};
pub use parts::{
    PackError, PackedPart, kind_place, pack, part_len, parts_chain, parts_head, qualifier_place, snapshot_next, unpack,
    width,
};
pub use plan::{
    FeePlan, MeasuredCalls, WordsOf, answer_words_max, checked_entries, class_words, first_step_gas,
    read_fixed_above_limit, read_parts_max, reading_classes, steps_max,
};
pub use present::{
    PresentError, answer_words, digits, encode_counts, encode_counts_places, list_hash, present, present_places,
    presented, presented_places, size,
};

/// A 20-byte account address.
pub type Address = [u8; 20];

/// The 32-byte word of an address: 12 zero bytes, then the address (the ABI
/// encoding of an `address`).
pub(crate) fn address_word(a: &Address) -> Key {
    let mut w = [0u8; 32];
    w[12..].copy_from_slice(a);
    w
}

/// The 32-byte big-endian word of a `u128`.
pub(crate) fn u128_word(v: u128) -> Key {
    U256::from_u128(v).0
}

/// The CREATE2 address rule: the last 20 bytes of
/// `keccak256(0xff ‖ deployer ‖ salt ‖ keccak256(init))`.
pub(crate) fn create2(deployer: &Address, salt: &Key, init: &[u8]) -> Address {
    form::key::create2_address(deployer, salt, &form::keccak256(init))
}

/// The loader of `FORMAT.md` section 12.4 for a runtime code of `len`
/// bytes: `0x63 ‖ len:u32 ‖ 0x80 0x60 0x0e 0x60 0x00 0x39 0x60 0x00 0xf3`.
/// `None` when `len` is not in the range of a `u32`.
pub(crate) fn loader(len: usize) -> Option<[u8; 14]> {
    let r = u32::try_from(len).ok()?.to_be_bytes();
    Some([0x63, r[0], r[1], r[2], r[3], 0x80, 0x60, 0x0e, 0x60, 0x00, 0x39, 0x60, 0x00, 0xf3])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn words_and_loader() {
        let a = [0xabu8; 20];
        let w = address_word(&a);
        assert_eq!(&w[..12], &[0u8; 12]);
        assert_eq!(&w[12..], &a);
        assert_eq!(u128_word(0x160)[30..], [0x01, 0x60]);
        assert_eq!(
            loader(330).unwrap(),
            [0x63, 0, 0, 0x01, 0x4a, 0x80, 0x60, 0x0e, 0x60, 0x00, 0x39, 0x60, 0x00, 0xf3]
        );
    }
}
