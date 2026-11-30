//! The types of the format: a decoded group with its members and nodes,
//! the refusal of a store, and a set of stored groups.

use std::collections::BTreeMap;
use std::fmt;
use std::ops::Range;

use bendtt_check::Quan;

use crate::key::member_key;

/// A key, or any other 32-byte value of the format (FORMAT.md section 2).
pub type Key = [u8; 32];

/// The version byte of a group (FORMAT.md section 5).
pub const VERSION: u8 = 0x01;

/// The tag bytes of the nodes (FORMAT.md section 4.1 and section 11).
pub mod tag {
    pub const VAR: u8 = 0x00;
    /// `Ref` by key.
    pub const KEY: u8 = 0x01;
    pub const ANN: u8 = 0x02;
    pub const LET: u8 = 0x03;
    pub const TYP: u8 = 0x04;
    pub const MIN: u8 = 0x05;
    pub const ALL: u8 = 0x06;
    pub const LAM: u8 = 0x07;
    pub const APP: u8 = 0x08;
    pub const SIG: u8 = 0x09;
    pub const TUP: u8 = 0x0A;
    pub const PRJ: u8 = 0x0B;
    pub const ENU: u8 = 0x0C;
    pub const LAB: u8 = 0x0D;
    pub const MAT: u8 = 0x0E;
    pub const EFQ: u8 = 0x0F;
    pub const EQL: u8 = 0x10;
    pub const RFL: u8 = 0x11;
    pub const RWT: u8 = 0x12;
    /// `Ref` to a member of the same group.
    pub const MEMBER: u8 = 0x13;
    /// The lazy list node of a run. Never stored: decoding refuses it.
    pub const LAZY_LIST: u8 = 0x14;
    /// The lazy number node of a run. Never stored: decoding refuses it.
    pub const LAZY_NUMBER: u8 = 0x15;
}

/// The byte of a quantity (FORMAT.md section 4.1).
pub fn quan_byte(q: Quan) -> u8 {
    match q {
        Quan::Q0 => 0x00,
        Quan::Q1 => 0x01,
        Quan::Q2 => 0x02,
    }
}

/// The quantity of a byte, or `None` for a byte above 0x02.
pub fn quan_of_byte(b: u8) -> Option<Quan> {
    match b {
        0x00 => Some(Quan::Q0),
        0x01 => Some(Quan::Q1),
        0x02 => Some(Quan::Q2),
        _ => None,
    }
}

/// What a node is, with the fields of its tag other than child distances.
/// A label is the range of its bytes in the group, without the length.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Kind {
    Var(u32),
    /// `Ref` by key (tag 0x01).
    Key(Key),
    Ann,
    Let(Quan),
    Typ,
    Min,
    All(Quan),
    Lam(Quan),
    App(Quan),
    Sig(Quan),
    Tup(Quan),
    Prj,
    Enu(Vec<Range<usize>>),
    Lab(Range<usize>),
    Mat(Range<usize>),
    Efq,
    Eql,
    Rfl,
    Rwt,
    /// `Ref` to the member at this position of the same group (tag 0x13).
    Member(u32),
}

impl Kind {
    /// The tag byte of this kind.
    pub fn tag(&self) -> u8 {
        match self {
            Kind::Var(_) => tag::VAR,
            Kind::Key(_) => tag::KEY,
            Kind::Ann => tag::ANN,
            Kind::Let(_) => tag::LET,
            Kind::Typ => tag::TYP,
            Kind::Min => tag::MIN,
            Kind::All(_) => tag::ALL,
            Kind::Lam(_) => tag::LAM,
            Kind::App(_) => tag::APP,
            Kind::Sig(_) => tag::SIG,
            Kind::Tup(_) => tag::TUP,
            Kind::Prj => tag::PRJ,
            Kind::Enu(_) => tag::ENU,
            Kind::Lab(_) => tag::LAB,
            Kind::Mat(_) => tag::MAT,
            Kind::Efq => tag::EFQ,
            Kind::Eql => tag::EQL,
            Kind::Rfl => tag::RFL,
            Kind::Rwt => tag::RWT,
            Kind::Member(_) => tag::MEMBER,
        }
    }
}

/// One node of a decoded group.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Node {
    /// The offset of the node's tag byte in the group.
    pub offset: usize,
    /// The number of bytes of the node.
    pub len: usize,
    pub kind: Kind,
    children: [usize; 3],
    count: u8,
}

impl Node {
    pub(crate) fn new(offset: usize, len: usize, kind: Kind, kids: &[usize]) -> Node {
        let mut children = [0usize; 3];
        children[..kids.len()].copy_from_slice(kids);
        Node { offset, len, kind, children, count: kids.len() as u8 }
    }

    /// The indexes, in [`Group::nodes`], of the roots of the node's
    /// children, in the order of FORMAT.md section 4.1.
    pub fn children(&self) -> &[usize] {
        &self.children[..self.count as usize]
    }

    /// The offset of the first byte after the node.
    pub fn end(&self) -> usize {
        self.offset + self.len
    }
}

/// One member of a decoded group.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Member {
    /// The opaque flag.
    pub opaque: bool,
    /// The index, in [`Group::nodes`], of the first node of the member's
    /// type.
    pub first: usize,
    /// The index of the root node of the member's type.
    pub type_root: usize,
    /// The index of the root node of the member's body.
    pub body_root: usize,
    /// The member's range: the bytes from the first node of its type to
    /// the last byte of its body root node (FORMAT.md section 5).
    pub range: Range<usize>,
}

impl Member {
    /// The indexes of the nodes of the member's type.
    pub fn type_nodes(&self) -> Range<usize> {
        self.first..self.type_root + 1
    }

    /// The indexes of the nodes of the member's body.
    pub fn body_nodes(&self) -> Range<usize> {
        self.type_root + 1..self.body_root + 1
    }

    /// The indexes of all nodes of the member, type then body.
    pub fn nodes(&self) -> Range<usize> {
        self.first..self.body_root + 1
    }
}

/// A group that decoding accepted: its bytes, its group hash, its members
/// and its nodes. Make one with [`crate::decode::decode`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Group {
    pub(crate) bytes: Vec<u8>,
    pub(crate) hash: Key,
    pub(crate) members: Vec<Member>,
    pub(crate) nodes: Vec<Node>,
}

impl Group {
    /// The bytes of the group.
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    /// The group hash: keccak256 of all the bytes (FORMAT.md section 9).
    pub fn hash(&self) -> Key {
        self.hash
    }

    /// The members, in position order.
    pub fn members(&self) -> &[Member] {
        &self.members
    }

    /// The number of members, `k`.
    pub fn len(&self) -> usize {
        self.members.len()
    }

    /// Always false: a group has one member or more.
    pub fn is_empty(&self) -> bool {
        self.members.is_empty()
    }

    /// The nodes, in offset order. A node's children have smaller indexes
    /// than the node.
    pub fn nodes(&self) -> &[Node] {
        &self.nodes
    }

    /// The node at index `i` of [`Group::nodes`].
    pub fn node(&self, i: usize) -> &Node {
        &self.nodes[i]
    }

    /// The index of the node whose tag byte is at `offset`, if a node
    /// starts there.
    pub fn index_at(&self, offset: usize) -> Option<usize> {
        self.nodes.binary_search_by(|n| n.offset.cmp(&offset)).ok()
    }

    /// The bytes of a label of a node.
    pub fn label(&self, r: &Range<usize>) -> &[u8] {
        &self.bytes[r.clone()]
    }

    /// The key of the member at `position` (FORMAT.md section 9).
    pub fn key(&self, position: u32) -> Key {
        member_key(&self.hash, position)
    }

    /// The key of each member, in position order.
    pub fn keys(&self) -> Vec<Key> {
        (0..self.members.len()).map(|p| self.key(p as u32)).collect()
    }

    /// The keys that the group names outside itself (its tag 0x01 nodes),
    /// in offset order, each once.
    pub fn named_keys(&self) -> Vec<Key> {
        let mut seen = std::collections::BTreeSet::new();
        let mut out = Vec::new();
        for n in &self.nodes {
            if let Kind::Key(k) = &n.kind
                && seen.insert(*k)
            {
                out.push(*k);
            }
        }
        out
    }
}

/// A refusal code (FORMAT.md section 12.1). The numbers are the codes; they
/// are not the order of the checks.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum Code {
    Decode = 1,
    UnknownKey = 2,
    NotClosed = 3,
    NotLive = 4,
    Opaque = 5,
    NotCanonical = 6,
    Tied = 7,
}

impl Code {
    /// The code's number, from 1 to 7, as the store's error `Refused` gives
    /// it.
    pub fn number(self) -> u8 {
        self as u8
    }

    /// The code of a number, or `None` for a number that is not a code.
    pub fn from_number(n: u8) -> Option<Code> {
        match n {
            1 => Some(Code::Decode),
            2 => Some(Code::UnknownKey),
            3 => Some(Code::NotClosed),
            4 => Some(Code::NotLive),
            5 => Some(Code::Opaque),
            6 => Some(Code::NotCanonical),
            7 => Some(Code::Tied),
            _ => None,
        }
    }

    /// The code's name in FORMAT.md.
    pub fn name(self) -> &'static str {
        match self {
            Code::Decode => "decode",
            Code::UnknownKey => "unknown key",
            Code::NotClosed => "not closed",
            Code::NotLive => "not live",
            Code::Opaque => "opaque",
            Code::NotCanonical => "not canonical",
            Code::Tied => "tied",
        }
    }
}

/// A store's refusal of a group: a code and a position `at`. For "decode"
/// and "unknown key", `at` is a byte offset in the group; for the other
/// codes it is a member position (FORMAT.md section 12.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Refusal {
    pub code: Code,
    pub at: u64,
}

impl Refusal {
    pub fn new(code: Code, at: u64) -> Refusal {
        Refusal { code, at }
    }
}

impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let what = match self.code {
            Code::Decode | Code::UnknownKey => "offset",
            _ => "position",
        };
        write!(f, "refused: {} (code {}), at {} {}", self.code.name(), self.code.number(), what, self.at)
    }
}

impl std::error::Error for Refusal {}

/// A set of stored groups, found by the key of any member: what a store
/// holds, or what a tool takes as stored.
#[derive(Clone, Debug, Default)]
pub struct Stored {
    groups: Vec<Group>,
    keys: BTreeMap<Key, (usize, u32)>,
}

impl Stored {
    /// An empty set.
    pub fn new() -> Stored {
        Stored::default()
    }

    /// Runs the store's checks on `group` (FORMAT.md section 12.1), with the
    /// keys of this set as the stored keys, and adds the group when every
    /// check passes. Returns the key of each member. Storing a group again
    /// returns the same keys and changes nothing.
    pub fn store(&mut self, group: &[u8]) -> Result<Vec<Key>, Refusal> {
        let g = crate::decode::decode(group)?;
        crate::check::check_decoded(&g, &|k: &Key| self.contains(k))?;
        let keys = g.keys();
        self.add(g);
        Ok(keys)
    }

    /// Adds a group without the store's checks, for example the group of an
    /// opaque definition that a tool type-checks. Returns false, and changes
    /// nothing, when the set holds the group already.
    pub fn add(&mut self, group: Group) -> bool {
        let first = group.key(0);
        if self.keys.contains_key(&first) {
            return false;
        }
        let at = self.groups.len();
        for (p, k) in group.keys().into_iter().enumerate() {
            self.keys.insert(k, (at, p as u32));
        }
        self.groups.push(group);
        true
    }

    /// Whether `key` names a member of a group of the set.
    pub fn contains(&self, key: &Key) -> bool {
        self.keys.contains_key(key)
    }

    /// The group of `key` and the member's position.
    pub fn find(&self, key: &Key) -> Option<(&Group, u32)> {
        self.keys.get(key).map(|&(g, p)| (&self.groups[g], p))
    }

    /// The groups, in the order in which they were added.
    pub fn groups(&self) -> &[Group] {
        &self.groups
    }
}
