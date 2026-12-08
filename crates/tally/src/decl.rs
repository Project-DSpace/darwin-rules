//! The declaration decoder (`FORMAT.md` section 16), the rule set, its code
//! and its address (`STEPS.md` sections 13.2 and 13.3).

use std::fmt;

use eval::{RunLabels, U256};
use form::group::quan_byte;
use form::{Group, Key, Kind, Refusal, keccak256};

use crate::Address;

/// The enum `Mode` of the factory.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Mode {
    /// No declaration: one entry for each part, in the order of the parts.
    Listed,
    /// `min(count, cap)` entries for each present class.
    Capped,
    /// `min(count, argument)` entries for each present class.
    CappedByArgument,
    /// `count` entries for each present class.
    Sorted,
    /// The argument and the counts as numbers in base 4.
    BinaryCounts,
}

impl Mode {
    /// The number of the mode: 0 to 4.
    pub fn number(self) -> u8 {
        match self {
            Mode::Listed => 0,
            Mode::Capped => 1,
            Mode::CappedByArgument => 2,
            Mode::Sorted => 3,
            Mode::BinaryCounts => 4,
        }
    }

    /// The mode of a number. `None` above 4.
    pub fn from_number(n: u8) -> Option<Mode> {
        match n {
            0 => Some(Mode::Listed),
            1 => Some(Mode::Capped),
            2 => Some(Mode::CappedByArgument),
            3 => Some(Mode::Sorted),
            4 => Some(Mode::BinaryCounts),
            _ => None,
        }
    }

    /// The name of the mode, as the enum names it.
    pub fn name(self) -> &'static str {
        match self {
            Mode::Listed => "Listed",
            Mode::Capped => "Capped",
            Mode::CappedByArgument => "CappedByArgument",
            Mode::Sorted => "Sorted",
            Mode::BinaryCounts => "BinaryCounts",
        }
    }
}

/// A declaration, as the decoder gives it (`FORMAT.md` section 16.2).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Declaration {
    /// The key of the declaration, as the caller gives it.
    pub key: Key,
    /// The key of the entry that the tally judge runs.
    pub entry_key: Key,
    /// The key of the entry of the binary-count mode; 0 in every other mode.
    pub counts_key: Key,
    /// The mode; never `Listed`.
    pub mode: Mode,
    /// The cap in the mode `Capped`; 0 in every other mode.
    pub cap: U256,
    pub keep_kind: bool,
    pub keep_qualifier: bool,
    /// The label hash of each element of the kind list, in list order.
    pub kind_labels: Vec<Key>,
    /// The same for the qualifier list.
    pub qualifier_labels: Vec<Key>,
    /// The same for the verdict list.
    pub verdict_labels: Vec<Key>,
    /// The five run labels.
    pub run_labels: RunLabels,
}

/// Why the decoder refuses bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DeclError {
    /// The bytes are not a group: the decoding of `FORMAT.md` section 6
    /// refuses them. A stored group always decodes, so the contracts never
    /// see this case.
    NotAGroup(Refusal),
    /// The decoder refuses the group with a code of `FORMAT.md` section
    /// 16.3: 1 members, 2 layout, 3 labels of the lists and the number, 4 a
    /// label two times, 5 counts and mode, 6 the lists of the binary counts.
    Refused(u8),
}

impl DeclError {
    /// The refusal code of `FORMAT.md` section 16.3; `None` for bytes that
    /// are not a group.
    pub fn code(&self) -> Option<u8> {
        match self {
            DeclError::NotAGroup(_) => None,
            DeclError::Refused(c) => Some(*c),
        }
    }
}

impl fmt::Display for DeclError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            DeclError::NotAGroup(r) => write!(f, "the bytes are not a group: {r}"),
            DeclError::Refused(c) => {
                let what = match *c {
                    1 => "members",
                    2 => "layout",
                    3 => "labels of the lists and the number",
                    4 => "a label two times",
                    5 => "counts and mode",
                    6 => "the lists of the binary counts",
                    _ => "unknown",
                };
                write!(f, "the decoder refuses the declaration with code {c} ({what})")
            }
        }
    }
}

impl std::error::Error for DeclError {}

/// A failure of check 2, the layout.
struct Layout;

type L<T> = Result<T, Layout>;

/// A list as check 2 reads it: the labels of its cells, the label of its
/// end, and the labels of its elements.
type ListRead<'g> = (Vec<&'g [u8]>, &'g [u8], Vec<&'g [u8]>);

/// A number as check 2 reads it: the labels of its successors, the label of
/// its zero, and its value.
type NumberRead<'g> = (Vec<&'g [u8]>, &'g [u8], u128);

/// The walk of the nodes of one decoded group.
struct Walk<'g> {
    g: &'g Group,
}

impl<'g> Walk<'g> {
    fn kind(&self, i: usize) -> &'g Kind {
        &self.g.node(i).kind
    }

    /// The children `a` and `b` of a `Tup` node of quantity `Q1`.
    fn tup(&self, i: usize) -> L<(usize, usize)> {
        let n = self.g.node(i);
        match &n.kind {
            Kind::Tup(q) if quan_byte(*q) == 0x01 => Ok((n.children()[0], n.children()[1])),
            _ => Err(Layout),
        }
    }

    /// The bytes of the label of a `Lab` node.
    fn lab(&self, i: usize) -> L<&'g [u8]> {
        match self.kind(i) {
            Kind::Lab(r) => Ok(self.g.label(r)),
            _ => Err(Layout),
        }
    }

    /// A constructor value `C(s; f1, ..., fn)`: its label and its fields.
    /// The chain of fields ends with `U`, the label `()`.
    fn ctor(&self, i: usize) -> L<(&'g [u8], Vec<usize>)> {
        let (a, mut b) = self.tup(i)?;
        let label = self.lab(a)?;
        let mut fields = Vec::new();
        loop {
            match self.kind(b) {
                Kind::Lab(_) => {
                    if self.lab(b)? != b"()" {
                        return Err(Layout);
                    }
                    return Ok((label, fields));
                }
                _ => {
                    let (f, rest) = self.tup(b)?;
                    fields.push(f);
                    b = rest;
                }
            }
        }
    }

    /// A constructor value with the label `s` and `n` fields.
    fn ctor_of(&self, i: usize, s: &[u8], n: usize) -> L<Vec<usize>> {
        let (label, fields) = self.ctor(i)?;
        if label != s || fields.len() != n {
            return Err(Layout);
        }
        Ok(fields)
    }

    /// An element `C(s;)`: its label, any label.
    fn element(&self, i: usize) -> L<&'g [u8]> {
        let (label, fields) = self.ctor(i)?;
        if !fields.is_empty() {
            return Err(Layout);
        }
        Ok(label)
    }

    /// A node of the kind `Lam`, `App` or `Var` that the entry form gives.
    fn lam(&self, i: usize) -> L<usize> {
        let n = self.g.node(i);
        match &n.kind {
            Kind::Lam(q) if quan_byte(*q) == 0x01 => Ok(n.children()[0]),
            _ => Err(Layout),
        }
    }

    fn app(&self, i: usize) -> L<(usize, usize)> {
        let n = self.g.node(i);
        match &n.kind {
            Kind::App(q) if quan_byte(*q) == 0x01 => Ok((n.children()[0], n.children()[1])),
            _ => Err(Layout),
        }
    }

    fn var(&self, i: usize, index: u32) -> L<()> {
        match self.kind(i) {
            Kind::Var(v) if *v == index => Ok(()),
            _ => Err(Layout),
        }
    }

    /// The entry form `F(k)`: `Lam Q1 (Lam Q1 (App Q1 (App Q1 R (Var 1))
    /// (Var 0)))`, with `R` a tag 0x01 node. Gives `k`.
    fn entry(&self, i: usize) -> L<Key> {
        let body = self.lam(self.lam(i)?)?;
        let (inner, x0) = self.app(body)?;
        self.var(x0, 0)?;
        let (r, x1) = self.app(inner)?;
        self.var(x1, 1)?;
        match self.kind(r) {
            Kind::Key(k) => Ok(*k),
            _ => Err(Layout),
        }
    }

    /// A list of elements: the labels of its cells, of its end, and of its
    /// elements.
    fn list(&self, mut i: usize) -> L<ListRead<'g>> {
        let mut cells = Vec::new();
        let mut elements = Vec::new();
        loop {
            let (label, fields) = self.ctor(i)?;
            match fields.as_slice() {
                [] => return Ok((cells, label, elements)),
                [x, rest] => {
                    cells.push(label);
                    elements.push(self.element(*x)?);
                    i = *rest;
                }
                _ => return Err(Layout),
            }
        }
    }

    /// A number: the labels of its successors, the label of its zero, and
    /// its value.
    fn number(&self, mut i: usize) -> L<NumberRead<'g>> {
        let mut succs = Vec::new();
        loop {
            let (label, fields) = self.ctor(i)?;
            match fields.as_slice() {
                [] => {
                    let n = succs.len() as u128;
                    return Ok((succs, label, n));
                }
                [n] => {
                    succs.push(label);
                    i = *n;
                }
                _ => return Err(Layout),
            }
        }
    }
}

/// What check 2 reads from the body, before checks 3 to 6.
struct Read<'g> {
    entry_key: Key,
    counts_key: Option<Key>,
    mode: Mode,
    number: Option<NumberRead<'g>>,
    lists: [ListRead<'g>; 3],
    keep_kind: bool,
    keep_qualifier: bool,
    cell: &'g [u8],
    end: &'g [u8],
    record: &'g [u8],
    zero: &'g [u8],
    succ: &'g [u8],
}

fn read_layout<'g>(w: &Walk<'g>, root: usize) -> L<Read<'g>> {
    let f = w.ctor_of(root, b"Tally.Decl", 6)?;
    let entry_key = w.entry(f[0])?;
    let counts_key = {
        let (label, fields) = w.ctor(f[1])?;
        match (label, fields.as_slice()) {
            (b"Tally.NoCounts", []) => None,
            (b"Tally.CountsRun", [e]) => Some(w.entry(*e)?),
            _ => return Err(Layout),
        }
    };
    let (mode, number) = {
        let (label, fields) = w.ctor(f[2])?;
        match (label, fields.as_slice()) {
            (b"Tally.Capped", [c]) => (Mode::Capped, Some(w.number(*c)?)),
            (b"Tally.CappedByArgument", []) => (Mode::CappedByArgument, None),
            (b"Tally.Sorted", []) => (Mode::Sorted, None),
            (b"Tally.BinaryCounts", []) => (Mode::BinaryCounts, None),
            _ => return Err(Layout),
        }
    };
    let c = w.ctor_of(f[3], b"Tally.Classes", 3)?;
    let lists = [w.list(c[0])?, w.list(c[1])?, w.list(c[2])?];
    let p = w.ctor_of(f[4], b"Tally.Projection", 2)?;
    let flag = |i: usize| -> L<bool> {
        match w.element(i)? {
            b"True" => Ok(true),
            b"False" => Ok(false),
            _ => Err(Layout),
        }
    };
    let keep_kind = flag(p[0])?;
    let keep_qualifier = flag(p[1])?;
    let r = w.ctor_of(f[5], b"Tally.RunLabels", 2)?;
    let (cell, cell_fields) = w.ctor(r[0])?;
    let [rec, tail] = cell_fields.as_slice() else { return Err(Layout) };
    let (record, units) = w.ctor(*rec)?;
    if units.len() != 3 {
        return Err(Layout);
    }
    for u in units {
        w.ctor_of(u, b"Unit", 0)?;
    }
    let end = w.element(*tail)?;
    let (succ, succ_fields) = w.ctor(r[1])?;
    let [z] = succ_fields.as_slice() else { return Err(Layout) };
    let zero = w.element(*z)?;
    Ok(Read { entry_key, counts_key, mode, number, lists, keep_kind, keep_qualifier, cell, end, record, zero, succ })
}

fn has_twice(labels: &[&[u8]]) -> bool {
    let mut seen = std::collections::BTreeSet::new();
    labels.iter().any(|l| !seen.insert(*l))
}

impl Declaration {
    /// Decodes the group of a declaration, with the checks of `FORMAT.md`
    /// section 16.3 in their order. `key` is the declaration's key; the
    /// decoder does not read it and puts it in the field `key`.
    pub fn decode(group: &[u8], key: Key) -> Result<Declaration, DeclError> {
        let g = form::decode(group).map_err(DeclError::NotAGroup)?;
        // Check 1.
        if g.len() != 1 {
            return Err(DeclError::Refused(1));
        }
        // Check 2.
        let w = Walk { g: &g };
        let r = read_layout(&w, g.members()[0].body_root).map_err(|_| DeclError::Refused(2))?;
        // Check 3.
        let lists_ok = r.lists.iter().all(|(cells, end, _)| cells.iter().all(|c| *c == r.cell) && *end == r.end);
        let number_ok = match &r.number {
            Some((succs, zero, _)) => succs.iter().all(|s| *s == r.succ) && *zero == r.zero,
            None => true,
        };
        if !lists_ok || !number_ok {
            return Err(DeclError::Refused(3));
        }
        // Check 4.
        if r.lists.iter().any(|(_, _, elements)| has_twice(elements)) {
            return Err(DeclError::Refused(4));
        }
        // Check 5.
        if r.counts_key.is_some() != (r.mode == Mode::BinaryCounts) {
            return Err(DeclError::Refused(5));
        }
        // Check 6.
        let [kinds, qualifiers, verdicts] = &r.lists;
        if r.mode == Mode::BinaryCounts && (kinds.2.len() < 2 || qualifiers.2.is_empty() || verdicts.2.len() < 4) {
            return Err(DeclError::Refused(6));
        }
        let hashes = |l: &[&[u8]]| l.iter().map(|x| keccak256(x)).collect::<Vec<_>>();
        Ok(Declaration {
            key,
            entry_key: r.entry_key,
            counts_key: r.counts_key.unwrap_or([0u8; 32]),
            mode: r.mode,
            cap: r.number.map_or(U256::ZERO, |(_, _, n)| U256::from_u128(n)),
            keep_kind: r.keep_kind,
            keep_qualifier: r.keep_qualifier,
            kind_labels: hashes(&kinds.2),
            qualifier_labels: hashes(&qualifiers.2),
            verdict_labels: hashes(&verdicts.2),
            run_labels: RunLabels {
                cell: keccak256(r.cell),
                end: keccak256(r.end),
                record: keccak256(r.record),
                zero: keccak256(r.zero),
                succ: keccak256(r.succ),
            },
        })
    }
}

/// The maps of a rule set (the struct `Maps` of the factory).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Maps {
    /// Word `j` is the word of the kind at place `j`.
    pub kind_words: Vec<Key>,
    /// Word `j` is the word of the qualifier at place `j`.
    pub qualifier_words: Vec<Key>,
    /// The label hash of verdict `j`.
    pub verdict_labels: Vec<Key>,
    /// The `Outcome` of verdict `j`: 0 `None`, 1 `Yes`, 2 `No`, 3 `Void`.
    pub outcome_of: Vec<u8>,
    /// The label that a part with the outcome `None` reads as.
    pub unruled_label: Key,
}

/// The three label lists of a rule set (the struct `LabelLists`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct LabelLists {
    pub kinds: Vec<Key>,
    pub qualifiers: Vec<Key>,
    pub verdicts: Vec<Key>,
}

/// A rule set: the fields of its code (`STEPS.md` section 13.3).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RuleSet {
    pub mode: Mode,
    pub keep_kind: bool,
    pub keep_qualifier: bool,
    /// For each `Outcome` (`None`, `Yes`, `No`, `Void`): the verdict place
    /// plus 1, or 0 for no reading.
    pub reading_of: [u32; 4],
    pub lists: LabelLists,
    pub maps: Maps,
    pub evaluator: Address,
    /// The evaluator's code hash when the rule set was made.
    pub evaluator_code_hash: Key,
    /// The key of the declaration; 0 for a listed rule set.
    pub declaration: Key,
    pub entry_key: Key,
    /// 0 except in the mode `BinaryCounts`.
    pub counts_key: Key,
    /// 0 except in the mode `Capped`.
    pub cap: U256,
    pub run_labels: RunLabels,
}

/// Why a rule set cannot be made or read.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RuleSetError {
    /// Check 5 of `makeRuleSet`: the first label of the maps' verdict
    /// labels, then of `unruledLabel`, that is not in the declaration's
    /// verdict list.
    LabelNotInDeclaration(Key),
    /// Check 6 of `makeRuleSet`: 1 when `kindWords` does not have one word
    /// for each kind, 2 when `qualifierWords` does not have one word for
    /// each qualifier.
    BadMaps(u8),
    /// A list is longer than a 4-byte length can give.
    TooLong,
    /// Entry `index` of `outcomeOf` is above 3, the largest `Outcome`.
    BadOutcome { index: usize },
    /// The bytes are not the code of a rule set: the reason.
    BadCode(&'static str),
}

impl fmt::Display for RuleSetError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            RuleSetError::LabelNotInDeclaration(l) => {
                write!(f, "the label 0x{} is not in the declaration's verdict list", form::hex(l))
            }
            RuleSetError::BadMaps(c) => write!(f, "the maps do not fit the declaration (BadMaps({c}))"),
            RuleSetError::TooLong => write!(f, "a list is longer than a 4-byte length can give"),
            RuleSetError::BadOutcome { index } => write!(f, "entry {index} of outcomeOf is above 3"),
            RuleSetError::BadCode(why) => write!(f, "the bytes are not the code of a rule set: {why}"),
        }
    }
}

impl std::error::Error for RuleSetError {}

/// The verdict place plus 1 of each `Outcome`, by the rule of `STEPS.md`
/// section 13.2: `None` reads as the first place of `unruled` in `verdicts`;
/// `Yes`, `No` or `Void` reads as the first place in `verdicts` of
/// `verdict_labels[j]` for the one `j < min(verdict_labels.len(),
/// outcome_of.len())` where `outcome_of[j]` is that outcome and
/// `verdict_labels[j]` is not `unruled`. 0 when there is no such `j`, more
/// than one, or the label is not in `verdicts`.
pub fn reading_of(verdicts: &[Key], verdict_labels: &[Key], outcome_of: &[u8], unruled: &Key) -> [u32; 4] {
    let place = |label: &Key| -> u32 { verdicts.iter().position(|v| v == label).map_or(0, |p| p as u32 + 1) };
    let mut out = [0u32; 4];
    out[0] = place(unruled);
    for (o, slot) in out.iter_mut().enumerate().skip(1) {
        let mut found = None;
        let mut many = false;
        // zip stops at min(verdict_labels.len(), outcome_of.len()).
        for (label, &of) in verdict_labels.iter().zip(outcome_of) {
            if usize::from(of) == o && label != unruled {
                if found.is_some() {
                    many = true;
                }
                found = Some(label);
            }
        }
        *slot = match (found, many) {
            (Some(label), false) => place(label),
            _ => 0,
        };
    }
    out
}

fn len_u32(n: usize) -> Result<u32, RuleSetError> {
    u32::try_from(n).map_err(|_| RuleSetError::TooLong)
}

impl RuleSet {
    /// The rule set that `makeRuleSet(declaration, maps, evaluator)` makes,
    /// with `code_hash` the evaluator's code hash. The checks are checks 5
    /// and 6 of `makeRuleSet`, in their order (`STEPS.md` section 13.2); the
    /// checks of the evaluator's code and of the stored keys read the chain
    /// and are not made here.
    pub fn from_declaration(
        d: &Declaration,
        maps: Maps,
        evaluator: Address,
        code_hash: Key,
    ) -> Result<RuleSet, RuleSetError> {
        for l in maps.verdict_labels.iter().chain(std::iter::once(&maps.unruled_label)) {
            if !d.verdict_labels.contains(l) {
                return Err(RuleSetError::LabelNotInDeclaration(*l));
            }
        }
        if maps.kind_words.len() != d.kind_labels.len() {
            return Err(RuleSetError::BadMaps(1));
        }
        if maps.qualifier_words.len() != d.qualifier_labels.len() {
            return Err(RuleSetError::BadMaps(2));
        }
        let reading = reading_of(&d.verdict_labels, &maps.verdict_labels, &maps.outcome_of, &maps.unruled_label);
        Ok(RuleSet {
            mode: d.mode,
            keep_kind: d.keep_kind,
            keep_qualifier: d.keep_qualifier,
            reading_of: reading,
            lists: LabelLists {
                kinds: d.kind_labels.clone(),
                qualifiers: d.qualifier_labels.clone(),
                verdicts: d.verdict_labels.clone(),
            },
            maps,
            evaluator,
            evaluator_code_hash: code_hash,
            declaration: d.key,
            entry_key: d.entry_key,
            counts_key: if d.mode == Mode::BinaryCounts { d.counts_key } else { [0u8; 32] },
            cap: if d.mode == Mode::Capped { d.cap } else { U256::ZERO },
            run_labels: d.run_labels,
        })
    }

    /// The rule set that `makeListedRuleSet(entryKey, runLabels, lists,
    /// maps, evaluator)` makes, with `code_hash` the evaluator's code hash:
    /// the mode `Listed`, both fields kept, no declaration, no counts key
    /// and no cap.
    pub fn listed(
        entry_key: Key,
        run_labels: RunLabels,
        lists: LabelLists,
        maps: Maps,
        evaluator: Address,
        code_hash: Key,
    ) -> RuleSet {
        let reading = reading_of(&lists.verdicts, &maps.verdict_labels, &maps.outcome_of, &maps.unruled_label);
        RuleSet {
            mode: Mode::Listed,
            keep_kind: true,
            keep_qualifier: true,
            reading_of: reading,
            lists,
            maps,
            evaluator,
            evaluator_code_hash: code_hash,
            declaration: [0u8; 32],
            entry_key,
            counts_key: [0u8; 32],
            cap: U256::ZERO,
            run_labels,
        }
    }

    /// The code of the rule set: the byte 0x00, then its fields, as
    /// `STEPS.md` section 13.3 gives them. It has `420 + 32 × (K + Q + V +
    /// KW + QW + MV) + NO` bytes.
    pub fn code(&self) -> Result<Vec<u8>, RuleSetError> {
        if let Some(index) = self.maps.outcome_of.iter().position(|&o| o > 3) {
            return Err(RuleSetError::BadOutcome { index });
        }
        let l = &self.lists;
        let m = &self.maps;
        let lens = [
            len_u32(l.kinds.len())?,
            len_u32(l.qualifiers.len())?,
            len_u32(l.verdicts.len())?,
            len_u32(m.kind_words.len())?,
            len_u32(m.qualifier_words.len())?,
            len_u32(m.verdict_labels.len())?,
            len_u32(m.outcome_of.len())?,
        ];
        let words = l.kinds.len()
            + l.qualifiers.len()
            + l.verdicts.len()
            + m.kind_words.len()
            + m.qualifier_words.len()
            + m.verdict_labels.len();
        let mut c = Vec::with_capacity(420 + 32 * words + m.outcome_of.len());
        c.push(0x00);
        c.push(self.mode.number());
        c.push(u8::from(self.keep_kind));
        c.push(u8::from(self.keep_qualifier));
        for r in self.reading_of {
            c.extend_from_slice(&r.to_be_bytes());
        }
        for n in lens {
            c.extend_from_slice(&n.to_be_bytes());
        }
        c.extend_from_slice(&self.evaluator);
        c.extend_from_slice(&self.evaluator_code_hash);
        c.extend_from_slice(&self.declaration);
        c.extend_from_slice(&self.entry_key);
        c.extend_from_slice(&self.counts_key);
        c.extend_from_slice(&self.cap.0);
        let rl = &self.run_labels;
        for k in [&rl.cell, &rl.end, &rl.record, &rl.zero, &rl.succ, &m.unruled_label] {
            c.extend_from_slice(k);
        }
        for list in [&l.kinds, &l.qualifiers, &l.verdicts, &m.kind_words, &m.qualifier_words, &m.verdict_labels] {
            for k in list {
                c.extend_from_slice(k);
            }
        }
        c.extend_from_slice(&m.outcome_of);
        Ok(c)
    }

    /// The rule set of the code of a rule set: the inverse of
    /// [`RuleSet::code`].
    pub fn from_code(c: &[u8]) -> Result<RuleSet, RuleSetError> {
        if c.len() < 420 {
            return Err(RuleSetError::BadCode("fewer than 420 bytes"));
        }
        if c[0] != 0x00 {
            return Err(RuleSetError::BadCode("byte 0 is not 0x00"));
        }
        let mode = Mode::from_number(c[1]).ok_or(RuleSetError::BadCode("the mode is above 4"))?;
        let flag = |b: u8| -> Result<bool, RuleSetError> {
            match b {
                0 => Ok(false),
                1 => Ok(true),
                _ => Err(RuleSetError::BadCode("a flag is not 0x00 or 0x01")),
            }
        };
        let u32_at = |at: usize| u32::from_be_bytes([c[at], c[at + 1], c[at + 2], c[at + 3]]);
        let word = |at: usize| -> Key {
            let mut w = [0u8; 32];
            w.copy_from_slice(&c[at..at + 32]);
            w
        };
        let mut reading = [0u32; 4];
        for (i, r) in reading.iter_mut().enumerate() {
            *r = u32_at(4 + 4 * i);
        }
        let lens: Vec<usize> = (0..7).map(|i| u32_at(20 + 4 * i) as usize).collect();
        let words: u128 = lens[..6].iter().map(|&n| n as u128).sum();
        if 420u128 + 32 * words + lens[6] as u128 != c.len() as u128 {
            return Err(RuleSetError::BadCode("the length does not equal the length that the list lengths give"));
        }
        let mut evaluator = [0u8; 20];
        evaluator.copy_from_slice(&c[48..68]);
        let mut at = 420;
        let mut list = |n: usize| -> Vec<Key> {
            let out = (0..n).map(|i| word(at + 32 * i)).collect();
            at += 32 * n;
            out
        };
        let kinds = list(lens[0]);
        let qualifiers = list(lens[1]);
        let verdicts = list(lens[2]);
        let kind_words = list(lens[3]);
        let qualifier_words = list(lens[4]);
        let verdict_labels = list(lens[5]);
        let outcome_of = c[at..].to_vec();
        if outcome_of.iter().any(|&o| o > 3) {
            return Err(RuleSetError::BadCode("an entry of outcomeOf is above 3"));
        }
        Ok(RuleSet {
            mode,
            keep_kind: flag(c[2])?,
            keep_qualifier: flag(c[3])?,
            reading_of: reading,
            lists: LabelLists { kinds, qualifiers, verdicts },
            maps: Maps { kind_words, qualifier_words, verdict_labels, outcome_of, unruled_label: word(388) },
            evaluator,
            evaluator_code_hash: word(68),
            declaration: word(100),
            entry_key: word(132),
            counts_key: word(164),
            cap: U256(word(196)),
            run_labels: RunLabels {
                cell: word(228),
                end: word(260),
                record: word(292),
                zero: word(324),
                succ: word(356),
            },
        })
    }

    /// The address of the rule set that the factory at `factory` makes.
    pub fn address(&self, factory: &Address) -> Result<Address, RuleSetError> {
        Ok(rule_set_address(factory, &self.code()?))
    }

    /// `K`, `Q` and `V`: the lengths of the kind, qualifier and verdict
    /// lists.
    pub fn lengths(&self) -> (usize, usize, usize) {
        (self.lists.kinds.len(), self.lists.qualifiers.len(), self.lists.verdicts.len())
    }
}

/// The number of bytes of the code of the rule set `rs`,
/// `420 + 32 × (K + Q + V + KW + QW + MV) + NO` (`STEPS.md` section 13.3),
/// without making the code. A tool states it against a cap on contract code
/// that its caller gives.
pub fn rule_set_code_len(rs: &RuleSet) -> u128 {
    let l = &rs.lists;
    let m = &rs.maps;
    let words = [
        l.kinds.len(),
        l.qualifiers.len(),
        l.verdicts.len(),
        m.kind_words.len(),
        m.qualifier_words.len(),
        m.verdict_labels.len(),
    ]
    .iter()
    .map(|&n| n as u128)
    .sum::<u128>();
    420 + 32 * words + m.outcome_of.len() as u128
}

/// The init code of a rule set: the loader of `FORMAT.md` section 12.4 for
/// the length `R` of the code, then the code. `None` when `R` is not in the
/// range of a `u32`.
pub fn rule_set_init_code(code: &[u8]) -> Option<Vec<u8>> {
    let mut init = Vec::with_capacity(14 + code.len());
    init.extend_from_slice(&crate::loader(code.len())?);
    init.extend_from_slice(code);
    Some(init)
}

/// The address of the rule set with the code `code` that the factory at
/// `factory` makes: CREATE2 with salt 0 over [`rule_set_init_code`]
/// (`STEPS.md` section 13.3).
pub fn rule_set_address(factory: &Address, code: &[u8]) -> Address {
    let init = rule_set_init_code(code).expect("a rule set's code is shorter than 2^32 bytes");
    crate::create2(factory, &[0u8; 32], &init)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn h(s: &str) -> Key {
        keccak256(s.as_bytes())
    }

    #[test]
    fn readings() {
        let v = [h("A"), h("B"), h("C"), h("D")];
        // None reads as the unruled label; Yes, No and Void by outcomeOf.
        let r = reading_of(&v, &[h("A"), h("B"), h("C")], &[1, 2, 3], &h("D"));
        assert_eq!(r, [4, 1, 2, 3]);
        // Two labels for Yes: no reading. A label equal to unruled is skipped.
        let r = reading_of(&v, &[h("A"), h("B"), h("D")], &[1, 1, 2], &h("D"));
        assert_eq!(r, [4, 0, 0, 0]);
        // A label not in the list, and an unruled label not in the list.
        let r = reading_of(&v, &[h("X")], &[1], &h("Y"));
        assert_eq!(r, [0, 0, 0, 0]);
        // Only j below min(MV, NO) is read.
        let r = reading_of(&v, &[h("A"), h("B")], &[1], &h("C"));
        assert_eq!(r, [3, 1, 0, 0]);
        // A label two times in a listed rule set: its first place.
        let r = reading_of(&[h("A"), h("B"), h("B")], &[h("B")], &[3], &h("A"));
        assert_eq!(r, [1, 0, 0, 2]);
        // The example of section 13.3: 300 labels, Yes at place 299.
        let many: Vec<Key> = (0..300).map(|i| h(&format!("L{i}"))).collect();
        let r = reading_of(&many, &[many[299]], &[1], &many[0]);
        assert_eq!(r[1], 300);
        let rs = RuleSet::listed(
            [1; 32],
            RunLabels { cell: [2; 32], end: [3; 32], record: [4; 32], zero: [5; 32], succ: [6; 32] },
            LabelLists { kinds: vec![], qualifiers: vec![], verdicts: many.clone() },
            Maps { verdict_labels: vec![many[299]], outcome_of: vec![1], unruled_label: many[0], ..Maps::default() },
            [7; 20],
            [8; 32],
        );
        let code = rs.code().unwrap();
        assert_eq!(code[8..12], [0x00, 0x00, 0x01, 0x2c]);
        assert_eq!(rule_set_code_len(&rs), code.len() as u128);
    }

    #[test]
    fn code_round_trip_and_layout() {
        let rs = RuleSet {
            mode: Mode::Capped,
            keep_kind: true,
            keep_qualifier: false,
            reading_of: [1, 2, 3, 0],
            lists: LabelLists {
                kinds: vec![h("K0"), h("K1")],
                qualifiers: vec![h("Q0")],
                verdicts: vec![h("V0"), h("V1"), h("V2")],
            },
            maps: Maps {
                kind_words: vec![h("k0"), h("k1")],
                qualifier_words: vec![h("q0")],
                verdict_labels: vec![h("V1"), h("V2")],
                outcome_of: vec![1, 2],
                unruled_label: h("V0"),
            },
            evaluator: [0xee; 20],
            evaluator_code_hash: [0xcc; 32],
            declaration: [0xdd; 32],
            entry_key: [0xe0; 32],
            counts_key: [0; 32],
            cap: U256::from_u128(1),
            run_labels: RunLabels { cell: h("Con"), end: h("Nil"), record: h("Rec"), zero: h("Zero"), succ: h("Succ") },
        };
        let c = rs.code().unwrap();
        assert_eq!(c.len(), 420 + 32 * (2 + 1 + 3 + 2 + 1 + 2) + 2);
        assert_eq!(rule_set_code_len(&rs), c.len() as u128);
        assert_eq!(c[..4], [0x00, 0x01, 0x01, 0x00]);
        assert_eq!(c[4..8], [0, 0, 0, 1]);
        assert_eq!(c[20..24], [0, 0, 0, 2]);
        assert_eq!(c[44..48], [0, 0, 0, 2]);
        assert_eq!(c[48..68], [0xee; 20]);
        assert_eq!(c[196..228], U256::from_u128(1).0);
        assert_eq!(c[228..260], h("Con"));
        assert_eq!(c[388..420], h("V0"));
        assert_eq!(c[420..452], h("K0"));
        assert_eq!(c[c.len() - 2..], [1, 2]);
        assert_eq!(RuleSet::from_code(&c).unwrap(), rs);
        assert!(RuleSet::from_code(&c[..c.len() - 1]).is_err());
        let mut bad = c.clone();
        bad[1] = 5;
        assert!(RuleSet::from_code(&bad).is_err());
        let mut bad = c.clone();
        bad[2] = 2;
        assert!(RuleSet::from_code(&bad).is_err());
        // The address: CREATE2 with salt 0 over the loader and the code.
        let f = [0x12u8; 20];
        let init = rule_set_init_code(&c).unwrap();
        assert_eq!(init[..5], [0x63, 0, 0, (c.len() >> 8) as u8, c.len() as u8]);
        assert_eq!(init[14..], c[..]);
        let mut pre = vec![0xffu8];
        pre.extend_from_slice(&f);
        pre.extend_from_slice(&[0u8; 32]);
        pre.extend_from_slice(&keccak256(&init));
        assert_eq!(rs.address(&f).unwrap()[..], keccak256(&pre)[12..]);
        let mut wrong = rs.clone();
        wrong.maps.outcome_of = vec![4];
        assert_eq!(wrong.code(), Err(RuleSetError::BadOutcome { index: 0 }));
    }
}
