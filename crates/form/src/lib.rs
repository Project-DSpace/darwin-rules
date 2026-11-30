//! The form wire format of `FORMAT.md`: the bytes of stored BendTT
//! definitions, their keys, and the checks of a store.
//!
//! - [`encode::encode`]: from a book and an entry to the form of the entry,
//!   its list of groups (FORMAT.md section 10).
//! - [`decode::decode`]: the bytes of a group to a [`Group`], or the refusal
//!   "decode" (section 6).
//! - [`key::key_of`], [`key::member_key`], [`key::group_hash`]: keys
//!   (section 9); [`key::code_address`]: the address of a group's code
//!   (section 12.4).
//! - [`check::check`]: the checks of a store, in their order, with the
//!   refusal codes and positions of section 12.1. The same group, with the
//!   same stored keys, gets the same answer as from the store contract.
//! - [`typecheck::typecheck`]: Bend's type check on stored definitions.
//! - [`show::show`]: a text view of a group in BendTT syntax.
//!
//! The crate sets no limit of its own on the size or the depth of a form.
//! Decoding, encoding, keys, the seven checks and the text view walk the
//! nodes with loops and explicit stacks, so they run on any thread. Check 7
//! follows the work method of FORMAT.md section 12.2 ([`live`]), as the
//! store contract does. The type check, and [`check::check_live_kernel`],
//! run the kernel's functions of the BendTT port, which recurse on the
//! native stack as the Lean kernel does; a program that runs them on very
//! deep terms gives them a thread with a large stack, as Bend runs its
//! kernel with a 4 GB stack (`bendtt_check::fuel::NATIVE_STACK_BYTES`).

pub mod check;
pub mod decode;
pub mod encode;
pub mod group;
pub mod keccak;
pub mod key;
pub mod live;
pub mod show;
pub mod term;
pub mod typecheck;

pub use check::{check, check_decoded};
pub use decode::decode;
pub use encode::{EncodeError, Form, FormGroup, Order, encode, encode_text};
pub use group::{Code, Group, Key, Kind, Member, Node, Refusal, Stored};
pub use keccak::keccak256;
pub use key::{code_address, group_hash, key_of, label_hash, member_key, short_name};
pub use show::{show, show_all};
pub use typecheck::{TypeFail, typecheck, typecheck_form};

/// The lowercase hex digits of some bytes, two for each byte, with no
/// prefix.
pub fn hex(bytes: &[u8]) -> String {
    const DIGITS: &[u8; 16] = b"0123456789abcdef";
    let mut s = String::with_capacity(2 * bytes.len());
    for &b in bytes {
        s.push(DIGITS[usize::from(b >> 4)] as char);
        s.push(DIGITS[usize::from(b & 0x0f)] as char);
    }
    s
}

/// The bytes of hex digits, two for each byte, upper or lower case, with an
/// optional `0x` prefix. `None` for any other text.
pub fn unhex(text: &str) -> Option<Vec<u8>> {
    let t = text.strip_prefix("0x").unwrap_or(text).as_bytes();
    if !t.len().is_multiple_of(2) {
        return None;
    }
    let digit = |c: u8| -> Option<u8> {
        match c {
            b'0'..=b'9' => Some(c - b'0'),
            b'a'..=b'f' => Some(c - b'a' + 10),
            b'A'..=b'F' => Some(c - b'A' + 10),
            _ => None,
        }
    };
    t.chunks(2).map(|p| Some(digit(p[0])? << 4 | digit(p[1])?)).collect()
}

#[cfg(test)]
mod tests {
    use super::{hex, unhex};

    #[test]
    fn hex_both_ways() {
        assert_eq!(hex(&[0x00, 0xab, 0x7f]), "00ab7f");
        assert_eq!(unhex("00ab7F"), Some(vec![0x00, 0xab, 0x7f]));
        assert_eq!(unhex("0x01"), Some(vec![0x01]));
        assert_eq!(unhex("abc"), None);
        assert_eq!(unhex("zz"), None);
        assert_eq!(unhex(""), Some(vec![]));
    }
}
