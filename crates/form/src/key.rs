//! Keys, label hashes and the address of a group's code (FORMAT.md
//! sections 3, 9 and 12.4).

use crate::group::{Group, Key};
use crate::keccak::keccak256;

/// The group hash: keccak256 of all the bytes of the group (section 9).
pub fn group_hash(group: &[u8]) -> Key {
    keccak256(group)
}

/// The key of member `position` of the group with this group hash:
/// keccak256 of the 32 bytes of the group hash, then `position` as a `u32`
/// (section 9).
pub fn member_key(group_hash: &Key, position: u32) -> Key {
    let mut b = [0u8; 36];
    b[..32].copy_from_slice(group_hash);
    b[32..].copy_from_slice(&position.to_be_bytes());
    keccak256(&b)
}

/// The key of each member of a decoded group, in position order.
pub fn key_of(group: &Group) -> Vec<Key> {
    group.keys()
}

/// The label hash of a label: keccak256 of its bytes, without the length
/// (section 3).
pub fn label_hash(label: &[u8]) -> Key {
    keccak256(label)
}

/// The short name of a label: its bytes after the last dot, or the whole
/// label when it has no dot (section 3).
pub fn short_name(label: &[u8]) -> &[u8] {
    match label.iter().rposition(|&b| b == b'.') {
        Some(i) => &label[i + 1..],
        None => label,
    }
}

/// The creation code that a store gives CREATE2 for a group (section
/// 12.4): the 14-byte loader, then the runtime code `0x00 ‖ group`. `None`
/// when the length of the runtime code is not in the range of a `u32`.
pub fn creation_code(group: &[u8]) -> Option<Vec<u8>> {
    let r = u32::try_from(group.len().checked_add(1)?).ok()?;
    let mut c = Vec::with_capacity(14 + 1 + group.len());
    c.push(0x63);
    c.extend_from_slice(&r.to_be_bytes());
    c.extend_from_slice(&[0x80, 0x60, 0x0e, 0x60, 0x00, 0x39, 0x60, 0x00, 0xf3]);
    c.push(0x00);
    c.extend_from_slice(group);
    Some(c)
}

/// The address of a group's code, for a store at the address `store`: the
/// last 20 bytes of `keccak256(0xff ‖ store ‖ groupHash ‖
/// keccak256(creation))`, the address rule of CREATE2 (section 12.4).
pub fn code_address(store: &[u8; 20], group: &[u8]) -> Option<[u8; 20]> {
    let creation = creation_code(group)?;
    Some(create2_address(store, &group_hash(group), &keccak256(&creation)))
}

/// The CREATE2 address rule: the last 20 bytes of
/// `keccak256(0xff ‖ deployer ‖ salt ‖ initCodeHash)`.
pub fn create2_address(deployer: &[u8; 20], salt: &Key, init_code_hash: &Key) -> [u8; 20] {
    let mut b = [0u8; 85];
    b[0] = 0xff;
    b[1..21].copy_from_slice(deployer);
    b[21..53].copy_from_slice(salt);
    b[53..85].copy_from_slice(init_code_hash);
    let h = keccak256(&b);
    let mut a = [0u8; 20];
    a.copy_from_slice(&h[12..]);
    a
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn short_names() {
        assert_eq!(short_name(b"Color.Red"), b"Red");
        assert_eq!(short_name(b"A.B.C"), b"C");
        assert_eq!(short_name(b"()"), b"()");
        assert_eq!(short_name(b"A."), b"");
    }

    #[test]
    fn the_loader() {
        let c = creation_code(&[0x01, 0x02]).unwrap();
        assert_eq!(c, vec![0x63, 0, 0, 0, 3, 0x80, 0x60, 0x0e, 0x60, 0x00, 0x39, 0x60, 0x00, 0xf3, 0x00, 0x01, 0x02]);
    }

    #[test]
    fn create2_rule() {
        // EIP-1014, example 0: deployer 0, salt 0, init code 0x00.
        let a = create2_address(&[0u8; 20], &[0u8; 32], &keccak256(&[0x00]));
        assert_eq!(crate::hex(&a), "4d1a2e2bb4f88f0250f26ffff098b0b30b26bf38");
        // A group's code address uses the group hash as the salt and the
        // hash of the creation code.
        let store = [0x11u8; 20];
        let g = [0x01u8, 0, 0, 0, 1];
        let want = create2_address(&store, &group_hash(&g), &keccak256(&creation_code(&g).unwrap()));
        assert_eq!(code_address(&store, &g), Some(want));
    }
}
