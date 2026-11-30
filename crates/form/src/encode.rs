//! The encoder (FORMAT.md section 10): from a book and one of its
//! definitions, the entry, to the form of the entry, the list of groups of
//! the entry and of every definition that it reaches.
//!
//! The encoder walks terms with loops and explicit stacks, never with
//! recursion, so a term of any depth encodes.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use bendtt_check::types::{Book, Term, Tm};
use bendtt_check::{ParseError, Quan};

use crate::group::{Key, VERSION, quan_byte, tag};
use crate::key::{group_hash, member_key};

/// How the members of a group were ordered (FORMAT.md section 8.3).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Order {
    /// The canonical order. A store can accept the group.
    Canonical,
    /// At some step, two or more ready members shared the smallest
    /// placeholder encoding. The encoder placed the one that comes first in
    /// the book; a store refuses the group with "tied".
    Tied,
    /// At some step no member was ready: the callees form a cycle. The
    /// encoder placed the member with the smallest placeholder encoding; a
    /// store refuses the group with "not canonical".
    Cycle,
}

/// One group of a form.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FormGroup {
    /// The bytes of the group (FORMAT.md section 5).
    pub bytes: Vec<u8>,
    /// The group hash.
    pub hash: Key,
    /// The key of each member, in position order.
    pub keys: Vec<Key>,
    /// The name in the book of the definition at each position. When two
    /// components gave the same bytes, these are the names of the one that
    /// the encoder built first.
    pub names: Vec<String>,
    /// How the members were ordered.
    pub order: Order,
    /// Whether a member has the opaque flag. A store refuses such a group.
    pub opaque: bool,
}

/// The form of an entry (FORMAT.md section 10, step 4): its groups, each
/// after every group that it names, and the entry's key.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Form {
    pub groups: Vec<FormGroup>,
    pub entry: Key,
}

/// Why a book gives no form.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EncodeError {
    /// The text is not a book: Bend's parser refused it.
    Parse(ParseError),
    /// No definition of the book has the entry's name.
    NoEntry(String),
    /// A reached reference names no definition of the book.
    UnknownName(String),
    /// A number does not fit in the four bytes the format gives it: a
    /// variable index, a label length, a label count, a child distance, a
    /// member count or the offset of a root.
    TooLarge(&'static str),
}

impl fmt::Display for EncodeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            EncodeError::Parse(ParseError::NotUtf8) => write!(f, "the text is not valid UTF-8"),
            EncodeError::Parse(ParseError::Msg(m)) => write!(f, "the text is not a BendTT book: {m}"),
            EncodeError::NoEntry(n) => write!(f, "no definition has the name {n}"),
            EncodeError::UnknownName(n) => write!(f, "a reference names {n}, and no definition has that name"),
            EncodeError::TooLarge(what) => write!(f, "{what} does not fit in four bytes"),
        }
    }
}

impl std::error::Error for EncodeError {}

/// Parses BendTT text with Bend's parser and encodes the definition named
/// `entry`.
pub fn encode_text(text: &[u8], entry: &str) -> Result<Form, EncodeError> {
    let book = bendtt_check::parse_book(text).map_err(EncodeError::Parse)?;
    encode(&book, entry)
}

/// The form of the definition named `entry` in `book` (FORMAT.md section
/// 10). A name means the first definition of the book with that name.
pub fn encode(book: &Book, entry: &str) -> Result<Form, EncodeError> {
    let first = index_of(book, entry).ok_or_else(|| EncodeError::NoEntry(entry.to_string()))?;
    let reached = reach(book, first)?;
    let comps = components(&reached.edges);
    Writer::new(book, &reached, &comps).run(first)
}

/// The index in `book.defs` of the first definition named `name`.
fn index_of(book: &Book, name: &str) -> Option<usize> {
    book.lib.get(name).map(|e| e.0 as usize)
}

/// The children of a term, in the order of FORMAT.md section 4.1.
fn kids(t: &Term) -> ([Option<&Tm>; 3], usize) {
    match t {
        Term::Ann(a, b)
        | Term::Let(_, a, b)
        | Term::Min(a, b)
        | Term::All(_, a, b)
        | Term::App(_, a, b)
        | Term::Sig(_, a, b)
        | Term::Tup(_, a, b)
        | Term::Mat(_, a, b) => ([Some(a), Some(b), None], 2),
        Term::Typ(a) | Term::Lam(_, a) | Term::Prj(a) => ([Some(a), None, None], 1),
        Term::Eql(a, b, c) | Term::Rwt(a, b, c) => ([Some(a), Some(b), Some(c)], 3),
        Term::Var(_) | Term::Ref(_) | Term::Enu(_) | Term::Lab(_) | Term::Efq | Term::Rfl => ([None, None, None], 0),
    }
}

/// Whether child `j` of a live term is live (FORMAT.md section 7.1).
fn kid_live(t: &Term, j: usize) -> bool {
    let live = |q: &Quan| *q != Quan::Q0;
    match t {
        Term::Ann(..) => j == 0,
        Term::Let(q, ..) => j == 1 || live(q),
        Term::Lam(..) | Term::Prj(..) | Term::Mat(..) | Term::Min(..) => true,
        Term::App(q, ..) => j == 0 || live(q),
        Term::Tup(q, ..) => j == 1 || live(q),
        Term::Rwt(..) => j != 1,
        _ => false,
    }
}

/// Every name that a term names, in the order the walk meets them.
fn names_in<'t>(t: &'t Tm, out: &mut Vec<&'t str>) {
    let mut work: Vec<&'t Tm> = vec![t];
    while let Some(t) = work.pop() {
        if let Term::Ref(k) = &**t {
            out.push(k);
        }
        let (ks, n) = kids(t);
        for c in ks.into_iter().take(n).flatten() {
            work.push(c);
        }
    }
}

/// The reached definitions (section 10, step 2), as indexes into
/// `book.defs`, and the edges between them.
struct Reached {
    /// The reached definitions, in the order the walk found them.
    defs: Vec<usize>,
    /// `dense[d]`: the place in `defs` of the definition at index `d`.
    dense: BTreeMap<usize, usize>,
    /// `edges[i]`: the places in `defs` of the definitions that `defs[i]`
    /// names in its type or body, each once.
    edges: Vec<Vec<usize>>,
}

fn reach(book: &Book, first: usize) -> Result<Reached, EncodeError> {
    let mut defs = vec![first];
    let mut dense = BTreeMap::new();
    dense.insert(first, 0usize);
    let mut edges: Vec<Vec<usize>> = Vec::new();
    let mut i = 0;
    while i < defs.len() {
        let d = &book.defs[defs[i]];
        let mut names = Vec::new();
        names_in(&d.ty, &mut names);
        names_in(&d.v, &mut names);
        let mut out = BTreeSet::new();
        for k in names {
            let j = index_of(book, k).ok_or_else(|| EncodeError::UnknownName(k.to_string()))?;
            let at = match dense.get(&j) {
                Some(&at) => at,
                None => {
                    let at = defs.len();
                    defs.push(j);
                    dense.insert(j, at);
                    at
                }
            };
            out.insert(at);
        }
        edges.push(out.into_iter().collect());
        i += 1;
    }
    Ok(Reached { defs, dense, edges })
}

/// The strongly connected components of a graph (section 10, step 3), by
/// Tarjan's algorithm with an explicit stack. Each component lists its
/// vertices in increasing order.
fn components(edges: &[Vec<usize>]) -> Vec<Vec<usize>> {
    const NONE: usize = usize::MAX;
    let n = edges.len();
    let mut index = vec![NONE; n];
    let mut low = vec![0usize; n];
    let mut on = vec![false; n];
    let mut stack: Vec<usize> = Vec::new();
    let mut comps: Vec<Vec<usize>> = Vec::new();
    let mut next = 0usize;
    for s in 0..n {
        if index[s] != NONE {
            continue;
        }
        index[s] = next;
        low[s] = next;
        next += 1;
        stack.push(s);
        on[s] = true;
        let mut call: Vec<(usize, usize)> = vec![(s, 0)];
        while let Some(&(v, e)) = call.last() {
            if e < edges[v].len() {
                let top = call.len() - 1;
                call[top].1 += 1;
                let w = edges[v][e];
                if index[w] == NONE {
                    index[w] = next;
                    low[w] = next;
                    next += 1;
                    stack.push(w);
                    on[w] = true;
                    call.push((w, 0));
                } else if on[w] {
                    low[v] = low[v].min(index[w]);
                }
            } else {
                call.pop();
                if let Some(&(u, _)) = call.last() {
                    low[u] = low[u].min(low[v]);
                }
                if low[v] == index[v] {
                    let mut comp = Vec::new();
                    loop {
                        let w = stack.pop().expect("v is on the stack");
                        on[w] = false;
                        comp.push(w);
                        if w == v {
                            break;
                        }
                    }
                    comp.sort_unstable();
                    comps.push(comp);
                }
            }
        }
    }
    comps
}

fn put_u32(out: &mut Vec<u8>, v: u32) {
    out.extend_from_slice(&v.to_be_bytes());
}

fn put_dists(out: &mut Vec<u8>, d: &[u32]) {
    for &x in d {
        put_u32(out, x);
    }
}

fn fit(v: usize, what: &'static str) -> Result<u32, EncodeError> {
    u32::try_from(v).map_err(|_| EncodeError::TooLarge(what))
}

fn put_label(out: &mut Vec<u8>, label: &str) -> Result<(), EncodeError> {
    put_u32(out, fit(label.len(), "a label length")?);
    out.extend_from_slice(label.as_bytes());
    Ok(())
}

/// What a reference becomes in the group being written.
enum Target {
    /// A member of the same component, by its slot.
    Member(usize),
    /// A definition of a group already written, by its key.
    Key(Key),
}

/// The encoding of one member, with every tag 0x13 position written as
/// zero (its placeholder encoding, after the flags byte).
struct MemberCode {
    flags: u8,
    /// The nodes of the type, then the nodes of the body.
    bytes: Vec<u8>,
    type_root: usize,
    body_root: usize,
    /// For each tag 0x13 node: the offset in `bytes` of its four position
    /// bytes, and the slot of the member it names.
    refs: Vec<(usize, usize)>,
    /// The slots of the members that the body calls at live positions,
    /// other than the member itself.
    callees: BTreeSet<usize>,
}

impl MemberCode {
    fn placeholder(&self) -> Vec<u8> {
        let mut p = Vec::with_capacity(1 + self.bytes.len());
        p.push(self.flags);
        p.extend_from_slice(&self.bytes);
        p
    }
}

/// Writes the nodes of one term in post-order (FORMAT.md section 4.2) at
/// the end of `code.bytes`, and returns the offset of its root.
fn write_term(
    code: &mut MemberCode,
    t: &Tm,
    live: bool,
    me: usize,
    resolve: &dyn Fn(&str) -> Result<Target, EncodeError>,
) -> Result<usize, EncodeError> {
    enum Step<'t> {
        Enter(&'t Tm, bool),
        Leave(&'t Tm, bool),
    }
    let mut work: Vec<Step<'_>> = vec![Step::Enter(t, live)];
    let mut roots: Vec<usize> = Vec::new();
    while let Some(step) = work.pop() {
        match step {
            Step::Enter(t, l) => {
                work.push(Step::Leave(t, l));
                let (ks, n) = kids(t);
                for j in (0..n).rev() {
                    if let Some(c) = ks[j] {
                        work.push(Step::Enter(c, l && kid_live(t, j)));
                    }
                }
            }
            Step::Leave(t, l) => {
                let (_, n) = kids(t);
                let at = code.bytes.len();
                let from = roots.len() - n;
                let mut d = [0u32; 3];
                for j in 0..n {
                    d[j] = fit(at - roots[from + j], "a child distance")?;
                }
                roots.truncate(from);
                write_node(code, t, l, me, &d[..n], resolve)?;
                roots.push(at);
            }
        }
    }
    Ok(roots[0])
}

/// Writes one node, its tag and fields, with the child distances `d`.
fn write_node(
    code: &mut MemberCode,
    t: &Term,
    live: bool,
    me: usize,
    d: &[u32],
    resolve: &dyn Fn(&str) -> Result<Target, EncodeError>,
) -> Result<(), EncodeError> {
    let out = &mut code.bytes;
    match t {
        Term::Var(i) => {
            out.push(tag::VAR);
            let i = u32::try_from(*i).map_err(|_| EncodeError::TooLarge("a variable index"))?;
            put_u32(out, i);
        }
        Term::Ref(k) => match resolve(k)? {
            Target::Member(slot) => {
                out.push(tag::MEMBER);
                code.refs.push((out.len(), slot));
                put_u32(out, 0);
                if live && slot != me {
                    code.callees.insert(slot);
                }
            }
            Target::Key(key) => {
                out.push(tag::KEY);
                out.extend_from_slice(&key);
            }
        },
        Term::Ann(..) => {
            out.push(tag::ANN);
            put_dists(out, d);
        }
        Term::Let(q, ..) => {
            out.push(tag::LET);
            out.push(quan_byte(*q));
            put_dists(out, d);
        }
        Term::Typ(..) => {
            out.push(tag::TYP);
            put_dists(out, d);
        }
        Term::Min(..) => {
            out.push(tag::MIN);
            put_dists(out, d);
        }
        Term::All(q, ..) | Term::Lam(q, ..) | Term::App(q, ..) | Term::Sig(q, ..) | Term::Tup(q, ..) => {
            let t8 = match t {
                Term::All(..) => tag::ALL,
                Term::Lam(..) => tag::LAM,
                Term::App(..) => tag::APP,
                Term::Sig(..) => tag::SIG,
                _ => tag::TUP,
            };
            out.push(t8);
            out.push(quan_byte(*q));
            put_dists(out, d);
        }
        Term::Prj(..) => {
            out.push(tag::PRJ);
            put_dists(out, d);
        }
        Term::Enu(ks) => {
            out.push(tag::ENU);
            put_u32(out, fit(ks.len(), "a label count")?);
            for k in ks.iter() {
                put_label(out, k)?;
            }
        }
        Term::Lab(k) => {
            out.push(tag::LAB);
            put_label(out, k)?;
        }
        Term::Mat(k, ..) => {
            out.push(tag::MAT);
            put_dists(out, d);
            put_label(out, k)?;
        }
        Term::Efq => out.push(tag::EFQ),
        Term::Eql(..) => {
            out.push(tag::EQL);
            put_dists(out, d);
        }
        Term::Rfl => out.push(tag::RFL),
        Term::Rwt(..) => {
            out.push(tag::RWT);
            put_dists(out, d);
        }
    }
    Ok(())
}

/// A component's group, built once its dependencies have keys.
struct Built {
    group: FormGroup,
    /// The place in `Reached::defs` of the definition at each position.
    members: Vec<usize>,
}

/// Writes the groups in the order of section 10, step 4.
struct Writer<'a> {
    book: &'a Book,
    reached: &'a Reached,
    comps: &'a [Vec<usize>],
    /// `comp_of[i]`: the component of `reached.defs[i]`.
    comp_of: Vec<usize>,
    /// `key_of[i]`: the key of `reached.defs[i]`, once its group is
    /// written.
    key_of: Vec<Option<Key>>,
}

impl<'a> Writer<'a> {
    fn new(book: &'a Book, reached: &'a Reached, comps: &'a [Vec<usize>]) -> Writer<'a> {
        let mut comp_of = vec![0usize; reached.defs.len()];
        for (c, comp) in comps.iter().enumerate() {
            for &v in comp {
                comp_of[v] = c;
            }
        }
        Writer { book, reached, comps, comp_of, key_of: vec![None; reached.defs.len()] }
    }

    /// Builds the group of every component, then writes the distinct groups
    /// in the order of section 10, step 4.
    fn run(mut self, first: usize) -> Result<Form, EncodeError> {
        // Tarjan's algorithm gives each component after every component that
        // it reaches, so in this order the keys that a component names are
        // known when it is built.
        let nc = self.comps.len();
        let mut hash_of: Vec<Key> = Vec::with_capacity(nc);
        let mut groups: BTreeMap<Key, FormGroup> = BTreeMap::new();
        for c in 0..nc {
            let b = self.build(c)?;
            for (p, &v) in b.members.iter().enumerate() {
                self.key_of[v] = Some(b.group.keys[p]);
            }
            hash_of.push(b.group.hash);
            // Groups with equal bytes are one group (section 10, step 4).
            groups.entry(b.group.hash).or_insert(b.group);
        }
        let order = group_order(&self.group_edges(&hash_of), groups.keys().copied());
        let groups: Vec<FormGroup> =
            order.iter().map(|h| groups.remove(h).expect("each group is written once")).collect();
        let entry_place = self.reached.dense[&first];
        let entry = self.key_of[entry_place].expect("every component is built");
        Ok(Form { groups, entry })
    }

    /// The edges between distinct groups: from each group hash to the
    /// hashes of the groups that it names. These are the groups of the keys
    /// of its tag 0x01 nodes.
    fn group_edges(&self, hash_of: &[Key]) -> BTreeMap<Key, BTreeSet<Key>> {
        let mut deps: BTreeMap<Key, BTreeSet<Key>> = BTreeMap::new();
        for (v, out) in self.reached.edges.iter().enumerate() {
            let a = hash_of[self.comp_of[v]];
            let entry = deps.entry(a).or_default();
            for &w in out {
                let b = hash_of[self.comp_of[w]];
                if a != b {
                    entry.insert(b);
                }
            }
        }
        deps
    }

    /// The group of component `c` (section 10, step 5).
    fn build(&self, c: usize) -> Result<Built, EncodeError> {
        // The members in book order: it orders members with equal placeholder encodings.
        let mut comp: Vec<usize> = self.comps[c].clone();
        comp.sort_by_key(|&v| self.reached.defs[v]);
        let slot_of: BTreeMap<usize, usize> = comp.iter().enumerate().map(|(s, &v)| (v, s)).collect();
        let resolve = |name: &str| -> Result<Target, EncodeError> {
            let d = index_of(self.book, name).ok_or_else(|| EncodeError::UnknownName(name.to_string()))?;
            let v = self.reached.dense[&d];
            match slot_of.get(&v) {
                Some(&s) => Ok(Target::Member(s)),
                None => Ok(Target::Key(self.key_of[v].expect("a named component is built first"))),
            }
        };
        // Each member with its positions as zeros.
        let mut codes: Vec<MemberCode> = Vec::with_capacity(comp.len());
        for (s, &v) in comp.iter().enumerate() {
            let d = &self.book.defs[self.reached.defs[v]];
            let mut code = MemberCode {
                flags: u8::from(d.o),
                bytes: Vec::new(),
                type_root: 0,
                body_root: 0,
                refs: Vec::new(),
                callees: BTreeSet::new(),
            };
            let type_root = write_term(&mut code, &d.ty, false, s, &resolve)?;
            let body_root = write_term(&mut code, &d.v, true, s, &resolve)?;
            code.type_root = type_root;
            code.body_root = body_root;
            codes.push(code);
        }
        let (order, how) = canonical_order(&codes);
        // The position of each slot, then the positions written in.
        let mut position = vec![0usize; codes.len()];
        for (i, &s) in order.iter().enumerate() {
            position[s] = i;
        }
        for code in codes.iter_mut() {
            for &(off, target) in &code.refs {
                let p = fit(position[target], "a member position")?;
                code.bytes[off..off + 4].copy_from_slice(&p.to_be_bytes());
            }
        }
        let k = codes.len();
        let mut bytes = vec![VERSION];
        put_u32(&mut bytes, fit(k, "a member count")?);
        let mut at = 5 + 9 * k;
        let mut header = Vec::with_capacity(9 * k);
        for &s in &order {
            let code = &codes[s];
            header.push(code.flags);
            put_u32(&mut header, fit(at + code.type_root, "the offset of a root")?);
            put_u32(&mut header, fit(at + code.body_root, "the offset of a root")?);
            at += code.bytes.len();
        }
        bytes.extend_from_slice(&header);
        for &s in &order {
            bytes.extend_from_slice(&codes[s].bytes);
        }
        let hash = group_hash(&bytes);
        let keys: Vec<Key> = (0..k).map(|p| member_key(&hash, p as u32)).collect();
        let members: Vec<usize> = order.iter().map(|&s| comp[s]).collect();
        let names: Vec<String> = members.iter().map(|&v| self.book.defs[self.reached.defs[v]].k.to_string()).collect();
        let opaque = codes.iter().any(|c| c.flags != 0);
        Ok(Built { group: FormGroup { bytes, hash, keys, names, order: how, opaque }, members })
    }
}

/// The order of section 10, step 4: Kahn's algorithm over the distinct
/// groups, with the group hashes they name as the edges, and the ready
/// group with the smallest hash next. `deps` holds every group of `all`.
fn group_order(deps: &BTreeMap<Key, BTreeSet<Key>>, all: impl Iterator<Item = Key>) -> Vec<Key> {
    let mut users: BTreeMap<Key, Vec<Key>> = BTreeMap::new();
    let mut left: BTreeMap<Key, usize> = BTreeMap::new();
    let mut ready: BTreeSet<Key> = BTreeSet::new();
    for h in all {
        let d = &deps[&h];
        for &b in d {
            users.entry(b).or_default().push(h);
        }
        left.insert(h, d.len());
        if d.is_empty() {
            ready.insert(h);
        }
    }
    let mut order = Vec::with_capacity(left.len());
    while let Some(h) = ready.pop_first() {
        order.push(h);
        for u in users.get(&h).map(Vec::as_slice).unwrap_or(&[]) {
            let n = left.get_mut(u).expect("a user is a group");
            *n -= 1;
            if *n == 0 {
                ready.insert(*u);
            }
        }
    }
    order
}

/// The order of section 8.3 (Kahn's algorithm, the ready member with the
/// smallest placeholder encoding next), as the slots at each position. A
/// tie or a cycle is reported; the order then continues with the first
/// slot (the definition that comes first in the book) among the members
/// with the smallest placeholder encoding.
fn canonical_order(codes: &[MemberCode]) -> (Vec<usize>, Order) {
    let k = codes.len();
    let marks: Vec<Vec<u8>> = codes.iter().map(MemberCode::placeholder).collect();
    let mut placed = vec![false; k];
    let mut order = Vec::with_capacity(k);
    let mut how = Order::Canonical;
    for _ in 0..k {
        let ready: Vec<usize> = (0..k).filter(|&s| !placed[s] && codes[s].callees.iter().all(|&c| placed[c])).collect();
        let pool: Vec<usize> = if ready.is_empty() {
            if how == Order::Canonical {
                how = Order::Cycle;
            }
            (0..k).filter(|&s| !placed[s]).collect()
        } else {
            ready
        };
        let best =
            pool.iter().copied().min_by(|&a, &b| marks[a].cmp(&marks[b]).then(a.cmp(&b))).expect("a member is left");
        if how == Order::Canonical && pool.iter().filter(|&&s| marks[s] == marks[best]).count() > 1 {
            how = Order::Tied;
        }
        placed[best] = true;
        order.push(best);
    }
    (order, how)
}
