//! keccak256, as the Ethereum virtual machine computes it: Keccak-f[1600]
//! with a rate of 136 bytes and the original Keccak padding (a byte 0x01
//! after the input, and 0x80 in the last byte of the block), not the
//! SHA3-256 padding (FORMAT.md section 1).

const RATE: usize = 136;

/// The round constants of Keccak-f[1600].
const RC: [u64; 24] = [
    0x0000_0000_0000_0001,
    0x0000_0000_0000_8082,
    0x8000_0000_0000_808A,
    0x8000_0000_8000_8000,
    0x0000_0000_0000_808B,
    0x0000_0000_8000_0001,
    0x8000_0000_8000_8081,
    0x8000_0000_0000_8009,
    0x0000_0000_0000_008A,
    0x0000_0000_0000_0088,
    0x0000_0000_8000_8009,
    0x0000_0000_8000_000A,
    0x0000_0000_8000_808B,
    0x8000_0000_0000_008B,
    0x8000_0000_0000_8089,
    0x8000_0000_0000_8003,
    0x8000_0000_0000_8002,
    0x8000_0000_0000_0080,
    0x0000_0000_0000_800A,
    0x8000_0000_8000_000A,
    0x8000_0000_8000_8081,
    0x8000_0000_0000_8080,
    0x0000_0000_8000_0001,
    0x8000_0000_8000_8008,
];

/// The rotation of each lane in the combined rho and pi step, in the
/// order of `PI`.
const RHO: [u32; 24] = [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 2, 14, 27, 41, 56, 8, 25, 43, 62, 18, 39, 61, 20, 44];

/// The lane that each step of the combined rho and pi step writes, lane
/// `x + 5y` of the state.
const PI: [usize; 24] = [10, 7, 11, 17, 18, 3, 5, 16, 8, 21, 24, 4, 15, 23, 19, 13, 12, 2, 20, 14, 22, 9, 6, 1];

/// The permutation Keccak-f[1600] on a state of 25 lanes, lane `x + 5y`.
fn keccak_f(a: &mut [u64; 25]) {
    for rc in RC {
        // theta
        let mut c = [0u64; 5];
        for x in 0..5 {
            c[x] = a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20];
        }
        for x in 0..5 {
            let d = c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1);
            for y in 0..5 {
                a[5 * y + x] ^= d;
            }
        }
        // rho and pi
        let mut last = a[1];
        for i in 0..24 {
            let j = PI[i];
            let next = a[j];
            a[j] = last.rotate_left(RHO[i]);
            last = next;
        }
        // chi
        for y in 0..5 {
            let row = [a[5 * y], a[5 * y + 1], a[5 * y + 2], a[5 * y + 3], a[5 * y + 4]];
            for x in 0..5 {
                a[5 * y + x] = row[x] ^ ((!row[(x + 1) % 5]) & row[(x + 2) % 5]);
            }
        }
        // iota
        a[0] ^= rc;
    }
}

/// XORs one block of `RATE` bytes into the state, eight bytes a lane,
/// little-endian.
fn absorb(a: &mut [u64; 25], block: &[u8]) {
    for i in 0..RATE / 8 {
        let mut w = [0u8; 8];
        w.copy_from_slice(&block[8 * i..8 * i + 8]);
        a[i] ^= u64::from_le_bytes(w);
    }
}

/// keccak256 of `data`.
pub fn keccak256(data: &[u8]) -> [u8; 32] {
    let mut a = [0u64; 25];
    let (blocks, rest) = data.as_chunks::<RATE>();
    for block in blocks {
        absorb(&mut a, block);
        keccak_f(&mut a);
    }
    let mut last = [0u8; RATE];
    last[..rest.len()].copy_from_slice(rest);
    last[rest.len()] ^= 0x01;
    last[RATE - 1] ^= 0x80;
    absorb(&mut a, &last);
    keccak_f(&mut a);
    let mut out = [0u8; 32];
    for i in 0..4 {
        out[8 * i..8 * i + 8].copy_from_slice(&a[i].to_le_bytes());
    }
    out
}

#[cfg(test)]
mod tests {
    use super::keccak256;
    use crate::hex;

    #[test]
    fn known_values() {
        // FORMAT.md section 1.
        assert_eq!(hex(&keccak256(b"")), "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470");
        assert_eq!(hex(&keccak256(b"abc")), "4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45");
        // FORMAT.md section 3 and MACHINE.md section 1.
        assert_eq!(hex(&keccak256(b"()")), "861731d50c3880a2ca1994d5ec287b94b2f4bd832a67d3e41c08177bdd5674fe");
        assert_eq!(hex(&keccak256(b"Zero")), "3983b4460d01879651d35150379070ca757b73fbb4d27d8b95411fbe423d6c71");
        assert_eq!(hex(&keccak256(b"Succ")), "e72ba0b6e99c265e3bd152b67d9228743addf7b083f0bc95a51269b8cc0b3b4c");
        assert_eq!(hex(&keccak256(b"Q0")), "486ae9bb832dcd7e3f55ca8343cce851e67d0c081c5de35a1fab86f2d63dfea4");
        assert_eq!(hex(&keccak256(b"Q1")), "b2f912b4047b734180970feaadfa8c61ac3599eda687195d1975ff444e5ccb78");
        assert_eq!(hex(&keccak256(b"Q2")), "077c631b4adba29ee04e53952bdf71225db5e5041eae90184f1b231cb45c6f60");
    }

    #[test]
    fn block_edges_differ() {
        // 135, 136 and 137 bytes: the padding in one block, a full block
        // with a padding block after it, and a second block.
        let a = keccak256(&[7u8; 135]);
        let b = keccak256(&[7u8; 136]);
        let c = keccak256(&[7u8; 137]);
        assert_ne!(a, b);
        assert_ne!(b, c);
        assert_ne!(a, c);
    }
}
