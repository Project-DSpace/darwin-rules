//! The key file: one private key, read one time and never shown.
//!
//! The file holds 64 hex digits, with or without `0x`, and nothing else
//! but spaces and line ends before or after them. An error names only the
//! file, never what it holds.

use std::path::Path;

use alloy::primitives::hex;
use alloy::signers::local::PrivateKeySigner;
use anyhow::{Result, anyhow};
use zeroize::Zeroizing;

/// Reads the private key in the file at `path`.
pub fn read_key(path: &Path) -> Result<PrivateKeySigner> {
    let text = Zeroizing::new(
        std::fs::read_to_string(path).map_err(|e| anyhow!("reading the key file {}: {}", path.display(), e.kind()))?,
    );
    parse(text.trim()).map_err(|why| anyhow!("the key file {} {why}", path.display()))
}

/// A key from 64 hex digits, with or without `0x`; or why it is not one.
fn parse(value: &str) -> std::result::Result<PrivateKeySigner, &'static str> {
    const NOT_HEX: &str = "does not hold one private key as 64 hex digits";
    let digits = value.strip_prefix("0x").unwrap_or(value);
    if digits.len() != 64 || !digits.bytes().all(|b| b.is_ascii_hexdigit()) {
        return Err(NOT_HEX);
    }
    let mut bytes = Zeroizing::new([0u8; 32]);
    hex::decode_to_slice(digits, bytes.as_mut_slice()).map_err(|_| NOT_HEX)?;
    PrivateKeySigner::from_slice(bytes.as_slice())
        .map_err(|_| "does not hold a valid private key: it is 0, or too large")
}

#[cfg(test)]
mod tests {
    use super::*;

    const KEY: &str = "4c0883a69102937d6231471b5dbb6204fe5129617082792ae468d01a3f362318";

    fn write(name: &str, text: &str) -> std::path::PathBuf {
        let dir = std::env::temp_dir().join(format!("rules-key-{}-{name}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let p = dir.join("key");
        std::fs::write(&p, text).unwrap();
        p
    }

    #[test]
    fn reads_a_key_with_or_without_0x() {
        let a = read_key(&write("a", &format!("{KEY}\n"))).unwrap();
        let b = read_key(&write("b", &format!("  0x{KEY}  "))).unwrap();
        assert_eq!(a.address(), b.address());
    }

    #[test]
    fn errors_never_show_the_file() {
        let bad = format!("{KEY}00");
        let e = read_key(&write("c", &bad)).unwrap_err().to_string();
        assert!(!e.contains(KEY));
        let e = read_key(&write("d", &format!("SECRET={KEY}"))).unwrap_err().to_string();
        assert!(!e.contains(KEY));
        let zero = "0".repeat(64);
        assert!(read_key(&write("e", &zero)).is_err());
    }
}
