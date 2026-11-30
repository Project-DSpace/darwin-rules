//! Decoding (FORMAT.md section 6): a group's bytes to a [`Group`], or the
//! refusal "decode" with its offset.
//!
//! Decoding is one loop over the bytes, with no recursion, so a term of any
//! depth decodes.

use std::ops::Range;

use crate::group::{Code, Group, Key, Kind, Member, Node, Refusal, VERSION, quan_of_byte, tag};
use crate::keccak::keccak256;

fn refuse(at: u64) -> Refusal {
    Refusal::new(Code::Decode, at)
}

/// Reads the `u32` at offset `i` (big-endian). The caller has checked that
/// four bytes are there.
fn u32_at(b: &[u8], i: usize) -> u32 {
    u32::from_be_bytes([b[i], b[i + 1], b[i + 2], b[i + 3]])
}

/// Reads the fields of one node. Every read fails, with `None`, when a byte
/// would be at offset `L` or later (step 5.2).
struct Cursor<'a> {
    b: &'a [u8],
    i: usize,
}

impl Cursor<'_> {
    fn take(&mut self, n: usize) -> Option<Range<usize>> {
        let end = self.i.checked_add(n)?;
        if end > self.b.len() {
            return None;
        }
        let r = self.i..end;
        self.i = end;
        Some(r)
    }

    fn u8(&mut self) -> Option<u8> {
        let r = self.take(1)?;
        Some(self.b[r.start])
    }

    fn u32(&mut self) -> Option<u32> {
        let r = self.take(4)?;
        Some(u32_at(self.b, r.start))
    }

    fn key(&mut self) -> Option<Key> {
        let r = self.take(32)?;
        let mut k = [0u8; 32];
        k.copy_from_slice(&self.b[r]);
        Some(k)
    }

    fn label(&mut self) -> Option<Range<usize>> {
        let n = self.u32()?;
        self.take(n as usize)
    }

    /// A quantity byte; a byte above 0x02 is refused (step 5.3).
    fn quan(&mut self) -> Option<bendtt_check::Quan> {
        quan_of_byte(self.u8()?)
    }
}

/// The child distances of a node, at most three.
struct Dists {
    d: [u32; 3],
    n: usize,
}

impl Dists {
    fn new() -> Dists {
        Dists { d: [0; 3], n: 0 }
    }

    fn read(&mut self, c: &mut Cursor<'_>) -> Option<()> {
        self.d[self.n] = c.u32()?;
        self.n += 1;
        Some(())
    }
}

/// Reads the fields of the node whose tag byte is at `c.i`: its kind and
/// its child distances. `None` when step 5.1, 5.2, 5.3 or 5.4 refuses it.
fn read_fields(c: &mut Cursor<'_>, k: u64) -> Option<(Kind, Dists)> {
    let t = c.u8()?;
    let mut d = Dists::new();
    let kind = match t {
        tag::VAR => Kind::Var(c.u32()?),
        tag::KEY => Kind::Key(c.key()?),
        tag::ANN => {
            d.read(c)?;
            d.read(c)?;
            Kind::Ann
        }
        tag::LET => {
            let q = c.quan()?;
            d.read(c)?;
            d.read(c)?;
            Kind::Let(q)
        }
        tag::TYP => {
            d.read(c)?;
            Kind::Typ
        }
        tag::MIN => {
            d.read(c)?;
            d.read(c)?;
            Kind::Min
        }
        tag::ALL | tag::APP | tag::SIG | tag::TUP => {
            let q = c.quan()?;
            d.read(c)?;
            d.read(c)?;
            match t {
                tag::ALL => Kind::All(q),
                tag::APP => Kind::App(q),
                tag::SIG => Kind::Sig(q),
                _ => Kind::Tup(q),
            }
        }
        tag::LAM => {
            let q = c.quan()?;
            d.read(c)?;
            Kind::Lam(q)
        }
        tag::PRJ => {
            d.read(c)?;
            Kind::Prj
        }
        tag::ENU => {
            let count = c.u32()?;
            let mut labels = Vec::new();
            for _ in 0..count {
                labels.push(c.label()?);
            }
            Kind::Enu(labels)
        }
        tag::LAB => Kind::Lab(c.label()?),
        tag::MAT => {
            d.read(c)?;
            d.read(c)?;
            Kind::Mat(c.label()?)
        }
        tag::EFQ => Kind::Efq,
        tag::EQL | tag::RWT => {
            d.read(c)?;
            d.read(c)?;
            d.read(c)?;
            if t == tag::EQL { Kind::Eql } else { Kind::Rwt }
        }
        tag::RFL => Kind::Rfl,
        tag::MEMBER => {
            let p = c.u32()?;
            if u64::from(p) >= k {
                return None;
            }
            Kind::Member(p)
        }
        _ => return None,
    };
    Some((kind, d))
}

/// Decodes a group (FORMAT.md section 6): the group, or the refusal
/// "decode" at the offset that section 6 gives.
pub fn decode(bytes: &[u8]) -> Result<Group, Refusal> {
    let l = bytes.len();
    // Step 1.
    if l == 0 || bytes[0] != VERSION {
        return Err(refuse(0));
    }
    // Step 2.
    if l < 5 {
        return Err(refuse(1));
    }
    let k = u64::from(u32_at(bytes, 1));
    if k == 0 {
        return Err(refuse(1));
    }
    // Step 3.
    let n0 = 5 + 9 * k;
    if (l as u64) < n0 {
        return Err(refuse(5));
    }
    let k_us = k as usize;
    let n0 = n0 as usize;
    // Step 4.
    for p in 0..k_us {
        let f = bytes[5 + 9 * p];
        if f != 0x00 && f != 0x01 {
            return Err(refuse((5 + 9 * p) as u64));
        }
    }
    // Step 5: `s` holds the indexes, in `nodes`, of the roots so far.
    let mut nodes: Vec<Node> = Vec::new();
    let mut s: Vec<usize> = Vec::new();
    let mut o = n0;
    while o < l {
        let mut c = Cursor { b: bytes, i: o };
        let (kind, d) = read_fields(&mut c, k).ok_or(refuse(o as u64))?;
        // Step 5.5.
        if s.len() < d.n {
            return Err(refuse(o as u64));
        }
        let first = s.len() - d.n;
        for j in 0..d.n {
            let r = nodes[s[first + j]].offset;
            if (o - r) as u64 != u64::from(d.d[j]) {
                return Err(refuse(o as u64));
            }
        }
        let kids: Vec<usize> = s.drain(first..).collect();
        // Step 5.6.
        s.push(nodes.len());
        nodes.push(Node::new(o, c.i - o, kind, &kids));
        o = c.i;
    }
    // Step 6.
    if s.len() as u64 != 2 * k {
        return Err(refuse(l as u64));
    }
    let mut members = Vec::with_capacity(k_us);
    for p in 0..k_us {
        let e = 5 + 9 * p;
        let type_field = u64::from(u32_at(bytes, e + 1));
        let body_field = u64::from(u32_at(bytes, e + 5));
        let type_root = s[2 * p];
        let body_root = s[2 * p + 1];
        if nodes[type_root].offset as u64 != type_field {
            return Err(refuse((e + 1) as u64));
        }
        if nodes[body_root].offset as u64 != body_field {
            return Err(refuse((e + 5) as u64));
        }
        let first = if p == 0 { 0 } else { s[2 * p - 1] + 1 };
        let range = nodes[first].offset..nodes[body_root].end();
        members.push(Member { opaque: bytes[e] == 0x01, first, type_root, body_root, range });
    }
    Ok(Group { bytes: bytes.to_vec(), hash: keccak256(bytes), members, nodes })
}

#[cfg(test)]
mod tests {
    use super::decode;
    use crate::group::{Code, Kind, Refusal};

    fn at(bytes: &[u8]) -> u64 {
        match decode(bytes) {
            Err(Refusal { code: Code::Decode, at }) => at,
            Err(r) => panic!("another refusal: {r}"),
            Ok(_) => panic!("decoded"),
        }
    }

    /// A group of one member, type `*2` (`Lab "Q2"`, `Typ`), body `Efq`.
    fn small() -> Vec<u8> {
        let mut b = vec![0x01, 0, 0, 0, 1, 0x00, 0, 0, 0, 21, 0, 0, 0, 26];
        b.extend_from_slice(&[0x0d, 0, 0, 0, 2, b'Q', b'2']); // 14: Lab Q2
        b.extend_from_slice(&[0x04, 0, 0, 0, 7]); // 21: Typ, child at 14
        b.push(0x0f); // 26: Efq
        b
    }

    #[test]
    fn a_small_group_decodes() {
        let g = decode(&small()).unwrap();
        assert_eq!(g.len(), 1);
        assert_eq!(g.nodes().len(), 3);
        assert_eq!(g.node(1).children(), &[0]);
        assert_eq!(g.members()[0].type_root, 1);
        assert_eq!(g.members()[0].body_root, 2);
        assert_eq!(g.members()[0].range, 14..27);
        assert!(matches!(g.node(2).kind, Kind::Efq));
        assert_eq!(g.index_at(21), Some(1));
        assert_eq!(g.index_at(22), None);
    }

    #[test]
    fn steps_one_to_four() {
        assert_eq!(at(&[]), 0);
        let mut b = small();
        b[0] = 0x02;
        assert_eq!(at(&b), 0);
        assert_eq!(at(&[0x01, 0, 0, 0]), 1);
        let mut b = small();
        b[4] = 0; // k = 0
        assert_eq!(at(&b), 1);
        assert_eq!(at(&[0x01, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]), 5); // 13 bytes, N0 = 14
        let mut b = small();
        b[5] = 0x02; // flags
        assert_eq!(at(&b), 5);
    }

    #[test]
    fn step_five() {
        // An unknown tag, and the two tags that are never stored.
        for t in [0x14u8, 0x15, 0x16, 0xff] {
            let mut b = small();
            b[26] = t;
            assert_eq!(at(&b), 26, "tag {t:#x}");
        }
        // A node that does not fit: the last node cut short.
        let mut b = small();
        b.truncate(25);
        assert_eq!(at(&b), 21);
        // A label longer than the bytes left.
        let mut b = small();
        b[15] = 0x10;
        assert_eq!(at(&b), 14);
        // A child distance that does not reach the child's root.
        let mut b = small();
        b[25] = 6;
        assert_eq!(at(&b), 21);
        // A node with a child when no root is open.
        let b = vec![0x01, 0, 0, 0, 1, 0x00, 0, 0, 0, 14, 0, 0, 0, 14, 0x04, 0, 0, 0, 1];
        assert_eq!(at(&b), 14);
    }

    #[test]
    fn step_six() {
        // Three roots for one member.
        let mut b = small();
        b.push(0x0f);
        let l = b.len() as u64;
        assert_eq!(at(&b), l);
        // A type field that is not the type's root.
        let mut b = small();
        b[9] = 14;
        assert_eq!(at(&b), 6);
        // A body field that is not the body's root.
        let mut b = small();
        b[13] = 21;
        assert_eq!(at(&b), 10);
    }
}
