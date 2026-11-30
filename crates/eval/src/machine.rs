//! The machine of `MACHINE.md`, sections 3 to 10.
//!
//! The state is the mode, the stack of frames and the step count (section
//! 5.1). Values, slots, environments and frames are those of sections 4
//! and 5. One call of [`Machine::step`] with `n = 1` does one row of the
//! tables of section 5.3, with the case of section 5.5 that the row uses,
//! and adds 1 to the step count (section 5.2).
//!
//! # Representation
//!
//! Values and environment cells are kept in two vectors and named by their
//! index. A value is never changed after it is made, and no step copies
//! one (section 4.1). An environment is a chain of cells with a skip
//! pointer in each cell (section 4.4). The spine of a walk is the top `j`
//! frames of the stack, and the mode `Walk` holds only `j` (section 5.1).
//! The vectors only grow: nothing is freed during a run. The
//! representation changes no step (section 10).
//!
//! A stored node is a group of the store and the index of the node in it.
//! The machine reads stored nodes through [`form::Group`] and never changes
//! them.

use std::fmt;

use bendtt_check::Quan;
use bendtt_check::quan::{quan_fld, quan_live};
use form::{Group, Key, Kind, Node, Stored, hex, keccak256};

use crate::input::{Inputs, Lazy, Part, RunLabels, Shape, U256, quantity_labels, unit_label};

/// The status of a run (`MACHINE.md`, section 8).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Status {
    /// The run is not finished.
    Running,
    /// The run finished with a final value `(.k, ())`; the result is the
    /// label hash of `k`.
    Value,
    /// The run finished with any other value, or a row said Stuck.
    Stuck,
}

impl Status {
    /// The code of the status: the number of the contract's `RunStatus`
    /// (Running 2, Value 3, Stuck 4). It is the only encoding of a status.
    pub fn code(self) -> u8 {
        match self {
            Status::Running => 2,
            Status::Value => 3,
            Status::Stuck => 4,
        }
    }

    /// The status of a code, or `None` for a code that is not 2, 3 or 4.
    pub fn from_code(code: u8) -> Option<Status> {
        match code {
            2 => Some(Status::Running),
            3 => Some(Status::Value),
            4 => Some(Status::Stuck),
            _ => None,
        }
    }

    /// The name of the status.
    pub fn name(self) -> &'static str {
        match self {
            Status::Running => "Running",
            Status::Value => "Value",
            Status::Stuck => "Stuck",
        }
    }
}

impl fmt::Display for Status {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

/// Why a run does not start (`MACHINE.md`, section 3).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BeginError {
    /// The store does not hold the entry key: the contract call `begin`
    /// reverts with `UnknownKey(entryKey)`.
    UnknownKey(Key),
}

impl fmt::Display for BeginError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            BeginError::UnknownKey(k) => write!(f, "the key 0x{} is not stored", hex(k)),
        }
    }
}

impl std::error::Error for BeginError {}

/// A stored node: a group and the index of the node in [`Group::nodes`].
#[derive(Clone, Copy)]
struct NodeRef<'s> {
    group: &'s Group,
    index: usize,
}

impl<'s> NodeRef<'s> {
    fn node(self) -> &'s Node {
        self.group.node(self.index)
    }

    /// The node at index `i` of the same group.
    fn at(self, i: usize) -> NodeRef<'s> {
        NodeRef { group: self.group, index: i }
    }

    /// Child `c` of the node, in the order of FORMAT.md section 4.1.
    fn child(self, c: usize) -> NodeRef<'s> {
        self.at(self.node().children()[c])
    }

    /// The label hash of a label of the group.
    fn label_hash(self, r: &std::ops::Range<usize>) -> Key {
        keccak256(self.group.label(r))
    }
}

impl fmt::Debug for NodeRef<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "node {} of group {}", self.index, &hex(&self.group.hash())[..8])
    }
}

/// The root of the body of member `position` of `group`.
fn body_root(group: &Group, position: u32) -> NodeRef<'_> {
    NodeRef { group, index: group.members()[position as usize].body_root }
}

/// Whether a node is a case tree node: `Term.takes` (bendtt.lean:282-287).
fn is_case_tree_node(kind: &Kind) -> bool {
    matches!(kind, Kind::Lam(_) | Kind::Prj | Kind::Mat(_) | Kind::Efq)
}

/// If `t` is a match node (`MACHINE.md`, section 1), its quantity, its
/// child `f` and the index of its variable `x`. The head of `f` is found by
/// following the `f` children of `App` nodes.
fn match_node(t: NodeRef<'_>) -> Option<(Quan, NodeRef<'_>, u32)> {
    let Kind::App(q) = &t.node().kind else { return None };
    let f = t.child(0);
    let Kind::Var(v) = &t.child(1).node().kind else { return None };
    let mut head = f;
    while let Kind::App(_) = &head.node().kind {
        head = head.child(0);
    }
    if is_case_tree_node(&head.node().kind) { Some((*q, f, *v)) } else { None }
}

/// An environment: `None` is the empty environment, `Some(c)` the
/// environment that starts at cell `c`.
type Env = Option<usize>;

/// A slot (`MACHINE.md`, section 4.4): a value, or a dead term.
#[derive(Clone, Copy, Debug)]
enum Slot<'s> {
    Value(usize),
    // Section 4.4 defines a dead term as a stored node and an environment.
    // No step reads them: evaluation must not run a dead term.
    #[allow(dead_code)]
    Dead(NodeRef<'s>, Env),
}

/// One cell of an environment (`MACHINE.md`, section 4.4).
#[derive(Clone, Copy, Debug)]
struct Cell<'s> {
    slot: Slot<'s>,
    len: u64,
    next: Env,
    jump: Env,
}

/// A value (`MACHINE.md`, section 4.1). Fields that are values are indexes
/// into the machine's values.
#[derive(Clone, Copy, Debug)]
enum Value<'s> {
    Label(Key),
    Proof,
    Pair { q: Quan, a: Slot<'s>, b: usize, data: bool },
    Closure(NodeRef<'s>, Env),
    Waiting(NodeRef<'s>, Env),
    Lazy(Lazy),
}

/// A frame (`MACHINE.md`, section 5.1).
#[derive(Clone, Copy, Debug)]
enum Frame<'s> {
    Arg(Quan, NodeRef<'s>, Env),
    Fun(Quan, usize),
    Give(Quan, Slot<'s>),
    TupA(Quan, NodeRef<'s>, Env),
    TupB(Quan, Slot<'s>),
    LetV(Quan, NodeRef<'s>, Env),
    RwtE(NodeRef<'s>, Env),
    MinA(NodeRef<'s>, Env),
    MinB(usize),
}

/// The mode (`MACHINE.md`, section 5.1). `Walk` holds the length `j` of
/// the spine, which is the top `j` frames of the stack.
#[derive(Clone, Copy, Debug)]
enum Mode<'s> {
    Eval(NodeRef<'s>, Env),
    Return(usize),
    Walk(NodeRef<'s>, Env, usize),
    Done(Status, Key),
}

/// The numbers of values and environment cells a machine has made, and the
/// number of frames on its stack. They measure the work of steps; they
/// change no step.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Made {
    pub values: usize,
    pub cells: usize,
    pub frames: usize,
}

/// One run of the machine.
pub struct Machine<'s> {
    store: &'s Stored,
    inputs: Inputs,
    unit: Key,
    quantities: [Key; 3],
    mode: Mode<'s>,
    stack: Vec<Frame<'s>>,
    values: Vec<Value<'s>>,
    cells: Vec<Cell<'s>>,
    steps: u64,
    active: u64,
}

impl<'s> Machine<'s> {
    /// Starts a run (`MACHINE.md`, sections 3 and 5.4): the entry key is
    /// looked up in the store, and the initial state is made, with the
    /// step count 0. The number of parts is `parts.len()`, fixed from the
    /// start as the contract fixes it at `seal`. No step is done.
    pub fn begin(
        forms: &'s Stored,
        entry_key: Key,
        argument: U256,
        labels: RunLabels,
        parts: Vec<Part>,
    ) -> Result<Machine<'s>, BeginError> {
        let (group, position) = forms.find(&entry_key).ok_or(BeginError::UnknownKey(entry_key))?;
        let mut m = Machine {
            store: forms,
            inputs: Inputs { argument, labels, parts },
            unit: unit_label(),
            quantities: quantity_labels(),
            mode: Mode::Walk(body_root(group, position), None, 0),
            stack: Vec::new(),
            values: Vec::new(),
            cells: Vec::new(),
            steps: 0,
            active: 0,
        };
        let list = m.make(Value::Lazy(Lazy::List(0)));
        let number = m.make(Value::Lazy(Lazy::Number(argument)));
        // The bottom frame first: the lazy number is at the top.
        m.stack.push(Frame::Give(Quan::Q1, Slot::Value(list)));
        m.stack.push(Frame::Give(Quan::Q1, Slot::Value(number)));
        Ok(m)
    }

    /// Does the next steps: exactly the smaller of `n` and the number of
    /// steps left before the run is finished (`MACHINE.md`, section 10).
    /// Returns the number of steps done.
    pub fn step(&mut self, n: u64) -> u64 {
        let mut done = 0;
        while done < n && !self.is_done() {
            self.one();
            done += 1;
        }
        done
    }

    /// Does every step left, with no limit, and returns the status, the
    /// result and the step count of the whole run.
    pub fn run_to_end(&mut self) -> (Status, Key, u64) {
        while !self.is_done() {
            self.one();
        }
        (self.status(), self.result(), self.steps)
    }

    /// Whether the run is finished.
    pub fn is_done(&self) -> bool {
        matches!(self.mode, Mode::Done(..))
    }

    /// The status: Running until the step that finishes the run.
    pub fn status(&self) -> Status {
        match self.mode {
            Mode::Done(s, _) => s,
            _ => Status::Running,
        }
    }

    /// The result: the label hash `h` when the status is Value, and 32
    /// zero bytes otherwise.
    pub fn result(&self) -> Key {
        match self.mode {
            Mode::Done(_, r) => r,
            _ => [0; 32],
        }
    }

    /// The step count.
    pub fn steps(&self) -> u64 {
        self.steps
    }

    /// The number of steps done so far that are one `Eval` step
    /// (`MACHINE.md`, section 12.2: the active steps). The other steps are
    /// quiet, or set the status Stuck. The naive evaluator ([`crate::naive`])
    /// counts `Eval` steps, so on the same run the two counts are equal.
    pub fn active_steps(&self) -> u64 {
        self.active
    }

    /// The inputs of the run.
    pub fn inputs(&self) -> &Inputs {
        &self.inputs
    }

    /// What the run has made so far, and the depth of its stack.
    pub fn made(&self) -> Made {
        Made { values: self.values.len(), cells: self.cells.len(), frames: self.stack.len() }
    }

    // ---- One step ----

    /// One step: one row of section 5.3, and 1 added to the step count.
    fn one(&mut self) {
        let mode = self.mode;
        match mode {
            Mode::Eval(t, e) => self.eval_row(t, e),
            Mode::Return(v) => self.return_row(v),
            Mode::Walk(t, e, j) => self.walk_row(t, e, j),
            Mode::Done(..) => return,
        }
        self.steps += 1;
    }

    fn stuck(&mut self) {
        self.mode = Mode::Done(Status::Stuck, [0; 32]);
    }

    /// The mode of an active row (`MACHINE.md`, section 12.2).
    fn active_to(&mut self, mode: Mode<'s>) {
        self.active += 1;
        self.mode = mode;
    }

    /// Mode `Eval(t, e)`: rows E1 to E11.
    fn eval_row(&mut self, t: NodeRef<'s>, e: Env) {
        match &t.node().kind {
            // E1
            Kind::Var(i) => match self.lookup(e, u64::from(*i)) {
                Some(Slot::Value(v)) => self.mode = Mode::Return(v),
                _ => self.stuck(),
            },
            // E2, tag 0x01: the store gives the group and the position.
            Kind::Key(k) => match self.store.find(k) {
                Some((g, p)) => self.mode = Mode::Walk(body_root(g, p), None, 0),
                None => self.stuck(),
            },
            // E2, tag 0x13: the position in the same group.
            Kind::Member(p) => self.mode = Mode::Walk(body_root(t.group, *p), None, 0),
            // E3
            Kind::Ann => self.active_to(Mode::Eval(t.child(0), e)),
            // E4
            Kind::Let(q) => {
                let (v, f) = (t.child(0), t.child(1));
                if quan_live(*q) {
                    self.stack.push(Frame::LetV(*q, f, e));
                    self.mode = Mode::Eval(v, e);
                } else {
                    let e2 = self.push_env(e, Slot::Dead(v, e));
                    self.active_to(Mode::Eval(f, e2));
                }
            }
            // E5
            Kind::Lam(_)
            | Kind::Prj
            | Kind::Mat(_)
            | Kind::Efq
            | Kind::Typ
            | Kind::All(_)
            | Kind::Sig(_)
            | Kind::Enu(_)
            | Kind::Eql => {
                let v = self.make(Value::Closure(t, e));
                self.mode = Mode::Return(v);
            }
            // E6
            Kind::Lab(r) => {
                let v = self.make(Value::Label(t.label_hash(r)));
                self.mode = Mode::Return(v);
            }
            // E7
            Kind::Rfl => {
                let v = self.make(Value::Proof);
                self.mode = Mode::Return(v);
            }
            // E8
            Kind::Min => {
                self.stack.push(Frame::MinA(t.child(1), e));
                self.mode = Mode::Eval(t.child(0), e);
            }
            // E9
            Kind::App(q) => {
                self.stack.push(Frame::Arg(*q, t.child(1), e));
                self.mode = Mode::Eval(t.child(0), e);
            }
            // E10
            Kind::Tup(q) => {
                if quan_live(*q) {
                    self.stack.push(Frame::TupA(*q, t.child(1), e));
                    self.mode = Mode::Eval(t.child(0), e);
                } else {
                    self.stack.push(Frame::TupB(*q, Slot::Dead(t.child(0), e)));
                    self.mode = Mode::Eval(t.child(1), e);
                }
            }
            // E11
            Kind::Rwt => {
                self.stack.push(Frame::RwtE(t.child(2), e));
                self.mode = Mode::Eval(t.child(0), e);
            }
        }
    }

    /// Mode `Return(v)`: rows R0 to R9.
    fn return_row(&mut self, v: usize) {
        // R0
        let Some(top) = self.stack.pop() else {
            self.finish(v);
            return;
        };
        match top {
            // R1
            Frame::Arg(q, x, e) => {
                if quan_live(q) {
                    self.stack.push(Frame::Fun(q, v));
                    self.mode = Mode::Eval(x, e);
                } else {
                    self.apply(v, q, Slot::Dead(x, e));
                }
            }
            // R2
            Frame::Fun(q, f) => self.apply(f, q, Slot::Value(v)),
            // R3
            Frame::Give(q, s) => self.apply(v, q, s),
            // R4
            Frame::TupA(q, b, e) => {
                self.stack.push(Frame::TupB(q, Slot::Value(v)));
                self.mode = Mode::Eval(b, e);
            }
            // R5
            Frame::TupB(q, s) => {
                let data = self.data(v) && (!quan_live(q) || self.slot_data(s));
                let p = self.make(Value::Pair { q, a: s, b: v, data });
                self.mode = Mode::Return(p);
            }
            // R6
            Frame::LetV(q, f, e) => {
                if q == Quan::Q2 && !self.data(v) {
                    self.stuck();
                } else {
                    let e2 = self.push_env(e, Slot::Value(v));
                    self.active_to(Mode::Eval(f, e2));
                }
            }
            // R7
            Frame::RwtE(f, e) => {
                if matches!(self.values[v], Value::Proof) {
                    self.active_to(Mode::Eval(f, e));
                } else {
                    self.stuck();
                }
            }
            // R8
            Frame::MinA(b, e) => {
                self.stack.push(Frame::MinB(v));
                self.mode = Mode::Eval(b, e);
            }
            // R9
            Frame::MinB(a) => self.meet(a, v),
        }
    }

    /// Row R9: the meet of two quantity labels, `Term.qmin`
    /// (bendtt.lean:193-197).
    fn meet(&mut self, a: usize, b: usize) {
        let (Value::Label(i), Value::Label(j)) = (self.values[a], self.values[b]) else {
            self.stuck();
            return;
        };
        let [h0, h1, h2] = self.quantities;
        if !self.quantities.contains(&i) || !self.quantities.contains(&j) {
            self.stuck();
            return;
        }
        let m = if i == h2 {
            j
        } else if j == h2 {
            i
        } else if i == h0 || j == h0 {
            h0
        } else {
            h1
        };
        let v = self.make(Value::Label(m));
        self.active_to(Mode::Return(v));
    }

    /// Section 5.5: apply the value `f` to the argument `(q, s)`, cases A1
    /// to A5.
    fn apply(&mut self, f: usize, q: Quan, s: Slot<'s>) {
        let fv = self.values[f];
        match fv {
            Value::Closure(t, e) => match &t.node().kind {
                // A1
                Kind::Lam(p) => {
                    if quan_live(*p) != quan_live(q) || (*p == Quan::Q2 && !self.slot_data(s)) {
                        self.stuck();
                        return;
                    }
                    let e2 = self.push_env(e, s);
                    self.active_to(Mode::Eval(t.child(0), e2));
                }
                // A2
                Kind::Prj => {
                    if !quan_live(q) {
                        self.stuck();
                        return;
                    }
                    let Some((r, a, b)) = self.open_pair(s) else {
                        self.stuck();
                        return;
                    };
                    self.stack.push(Frame::Give(q, Slot::Value(b)));
                    self.stack.push(Frame::Give(quan_fld(r, q), a));
                    self.active_to(Mode::Eval(t.child(0), e));
                }
                // A3
                Kind::Mat(k) => {
                    let Some(h) = self.slot_label(s).filter(|_| quan_live(q)) else {
                        self.stuck();
                        return;
                    };
                    if h == t.label_hash(k) {
                        self.active_to(Mode::Eval(t.child(0), e));
                    } else {
                        self.stack.push(Frame::Give(q, s));
                        self.active_to(Mode::Eval(t.child(1), e));
                    }
                }
                // A5
                _ => self.stuck(),
            },
            // A4
            Value::Waiting(t, e) => {
                self.stack.push(Frame::Give(q, s));
                self.mode = Mode::Walk(t, e, 1);
            }
            // A5
            _ => self.stuck(),
        }
    }

    /// The first pair of the spine: the top frame, which is a `Give` frame
    /// when the spine is not empty.
    fn spine_top(&self) -> Option<(Quan, Slot<'s>)> {
        match self.stack.last() {
            Some(Frame::Give(q, s)) => Some((*q, *s)),
            _ => None,
        }
    }

    /// Mode `Walk(t, e, S)`, where `S` is the top `j` frames: rows W1 to
    /// W7.
    fn walk_row(&mut self, t: NodeRef<'s>, e: Env, j: usize) {
        let kind = &t.node().kind;
        if j > 0 && is_case_tree_node(kind) {
            let Some((q, s)) = self.spine_top() else {
                // The top j frames are always Give frames.
                self.stuck();
                return;
            };
            match kind {
                Kind::Lam(p) => self.walk_lam(t, e, j, *p, q, s),
                Kind::Prj => self.walk_prj(t, e, j, q, s),
                Kind::Mat(k) => self.walk_mat(t, e, j, k, q, s),
                // W4: Efq with a spine that is not empty.
                _ => self.stuck(),
            }
            return;
        }
        // W5
        if is_case_tree_node(kind) {
            let v = self.make(Value::Waiting(t, e));
            self.mode = Mode::Return(v);
            return;
        }
        // W6
        if let Some((q, f, v)) = match_node(t) {
            match self.lookup(e, u64::from(v)) {
                Some(s) if !(quan_live(q) && matches!(s, Slot::Dead(..))) => {
                    self.stack.push(Frame::Give(q, s));
                    self.mode = Mode::Walk(f, e, j + 1);
                }
                _ => self.stuck(),
            }
            return;
        }
        // W7: the frames of the spine stay on the stack.
        self.active_to(Mode::Eval(t, e));
    }

    /// Row W1.
    fn walk_lam(&mut self, t: NodeRef<'s>, e: Env, j: usize, p: Quan, q: Quan, s: Slot<'s>) {
        if quan_live(p) != quan_live(q) || (p == Quan::Q2 && !self.slot_data(s)) {
            self.stuck();
            return;
        }
        self.stack.pop();
        let e2 = self.push_env(e, s);
        self.mode = Mode::Walk(t.child(0), e2, j - 1);
    }

    /// Row W2.
    fn walk_prj(&mut self, t: NodeRef<'s>, e: Env, j: usize, q: Quan, s: Slot<'s>) {
        if !quan_live(q) {
            self.stuck();
            return;
        }
        let Some((r, a, b)) = self.open_pair(s) else {
            self.stuck();
            return;
        };
        self.stack.pop();
        self.stack.push(Frame::Give(q, Slot::Value(b)));
        self.stack.push(Frame::Give(quan_fld(r, q), a));
        self.mode = Mode::Walk(t.child(0), e, j + 1);
    }

    /// Row W3.
    fn walk_mat(&mut self, t: NodeRef<'s>, e: Env, j: usize, k: &std::ops::Range<usize>, q: Quan, s: Slot<'s>) {
        let Some(h) = self.slot_label(s).filter(|_| quan_live(q)) else {
            self.stuck();
            return;
        };
        if h == t.label_hash(k) {
            self.stack.pop();
            self.mode = Mode::Walk(t.child(0), e, j - 1);
        } else {
            self.mode = Mode::Walk(t.child(1), e, j);
        }
    }

    /// Section 8: the end of a run with the value `v` and an empty stack.
    fn finish(&mut self, v: usize) {
        let v = self.expand(v);
        let value = self.values[v];
        if let Value::Pair { q: Quan::Q1, a: Slot::Value(a), b, .. } = value
            && let (Value::Label(h), Value::Label(u)) = (self.values[a], self.values[b])
            && u == self.unit
        {
            self.mode = Mode::Done(Status::Value, h);
            return;
        }
        self.stuck();
    }

    // ---- Values ----

    fn make(&mut self, v: Value<'s>) -> usize {
        self.values.push(v);
        self.values.len() - 1
    }

    /// The data flag of a value (section 4.3).
    fn data(&self, v: usize) -> bool {
        match self.values[v] {
            Value::Label(_) | Value::Proof | Value::Lazy(_) => true,
            Value::Pair { data, .. } => data,
            Value::Closure(..) | Value::Waiting(..) => false,
        }
    }

    /// The data flag of a slot: that of its value. A dead term is not a
    /// value, so it is not data.
    fn slot_data(&self, s: Slot<'s>) -> bool {
        match s {
            Slot::Value(v) => self.data(v),
            Slot::Dead(..) => false,
        }
    }

    /// The label hash of a slot that is a label value. A lazy value is not
    /// a label.
    fn slot_label(&self, s: Slot<'s>) -> Option<Key> {
        match s {
            Slot::Value(v) => match self.values[v] {
                Value::Label(h) => Some(h),
                _ => None,
            },
            Slot::Dead(..) => None,
        }
    }

    /// The parts of a slot that is a pair value, after the expansion of a
    /// lazy value (rows W2 and A2): its quantity, its first field and its
    /// second field.
    fn open_pair(&mut self, s: Slot<'s>) -> Option<(Quan, Slot<'s>, usize)> {
        let Slot::Value(v) = s else { return None };
        let v = self.expand(v);
        match self.values[v] {
            Value::Pair { q, a, b, .. } => Some((q, a, b)),
            _ => None,
        }
    }

    /// The expansion of `v` if it is a lazy value (section 7), as new
    /// values; any other value is given back as it is. The machine does not
    /// keep an expansion: each call makes it again.
    fn expand(&mut self, v: usize) -> usize {
        let value = self.values[v];
        match value {
            Value::Lazy(lazy) => {
                let shape = self.inputs.expand(lazy);
                self.build(&shape)
            }
            _ => v,
        }
    }

    /// The values of the shape of an expansion. Every pair is at `Q1` with
    /// the data flag true (section 7). A shape has at most six levels, so
    /// the recursion is short.
    fn build(&mut self, shape: &Shape) -> usize {
        match shape {
            Shape::Label(h) => self.make(Value::Label(*h)),
            Shape::Lazy(l) => self.make(Value::Lazy(*l)),
            Shape::Pair(a, b) => {
                let a = self.build(a);
                let b = self.build(b);
                self.make(Value::Pair { q: Quan::Q1, a: Slot::Value(a), b, data: true })
            }
        }
    }

    // ---- Environments (section 4.4) ----

    fn env_len(&self, e: Env) -> u64 {
        match e {
            Some(c) => self.cells[c].len,
            None => 0,
        }
    }

    /// The environment `e` with the slot `s` added at the front.
    fn push_env(&mut self, e: Env, s: Slot<'s>) -> Env {
        let len = self.env_len(e) + 1;
        let jump = match e {
            Some(c) => match self.cells[c].jump {
                Some(j) => {
                    let (lc, lj) = (self.cells[c].len, self.cells[j].len);
                    if lc - lj == lj - self.env_len(self.cells[j].jump) { self.cells[j].jump } else { e }
                }
                None => e,
            },
            None => e,
        };
        self.cells.push(Cell { slot: s, len, next: e, jump });
        Some(self.cells.len() - 1)
    }

    /// The slot at index `i` of `e`, or `None` when `e` has `i` or fewer
    /// slots.
    fn lookup(&self, e: Env, i: u64) -> Option<Slot<'s>> {
        self.lookup_counted(e, i).map(|(s, _)| s)
    }

    /// [`Machine::lookup`], with the number of cells it visits.
    fn lookup_counted(&self, e: Env, i: u64) -> Option<(Slot<'s>, u64)> {
        if i >= self.env_len(e) {
            return None;
        }
        let target = self.env_len(e) - i;
        let mut x = e?;
        let mut visited = 1;
        loop {
            let cell = self.cells[x];
            if cell.len == target {
                return Some((cell.slot, visited));
            }
            x = if self.env_len(cell.jump) >= target { cell.jump? } else { cell.next? };
            visited += 1;
        }
    }
}

/// Runs the machine in one call, with no step limit, as the contract call
/// `evaluate` does: the status, the result and the number of steps.
pub fn evaluate(
    forms: &Stored,
    entry_key: Key,
    argument: U256,
    labels: RunLabels,
    parts: Vec<Part>,
) -> Result<(Status, Key, u64), BeginError> {
    let mut m = Machine::begin(forms, entry_key, argument, labels, parts)?;
    Ok(m.run_to_end())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// An empty store and a machine on nothing, to test environments.
    fn bare(store: &Stored) -> Machine<'_> {
        Machine {
            store,
            inputs: Inputs {
                argument: U256::ZERO,
                labels: RunLabels::of_labels(b"Cons", b"Nil", b"Item", b"Zero", b"Succ"),
                parts: vec![],
            },
            unit: unit_label(),
            quantities: quantity_labels(),
            mode: Mode::Done(Status::Stuck, [0; 32]),
            stack: Vec::new(),
            values: Vec::new(),
            cells: Vec::new(),
            steps: 0,
            active: 0,
        }
    }

    #[test]
    fn status_codes_are_those_of_run_status() {
        assert_eq!(Status::Running.code(), 2);
        assert_eq!(Status::Value.code(), 3);
        assert_eq!(Status::Stuck.code(), 4);
        for s in [Status::Running, Status::Value, Status::Stuck] {
            assert_eq!(Status::from_code(s.code()), Some(s));
        }
        assert_eq!(Status::from_code(0), None);
        assert_eq!(Status::from_code(1), None);
        assert_eq!(Status::from_code(5), None);
    }

    /// Every lookup in environments of every length up to 2,000 finds the
    /// slot that was added at that index, and visits a number of cells that
    /// grows as the logarithm of the length.
    #[test]
    fn skip_pointer_lookups() {
        let store = Stored::new();
        let mut m = bare(&store);
        let mut e: Env = None;
        let mut envs: Vec<Env> = Vec::new();
        for n in 0..2000usize {
            let v = m.make(Value::Label([0; 32]));
            assert_eq!(v, n);
            e = m.push_env(e, Slot::Value(v));
            envs.push(e);
        }
        let mut worst = 0u64;
        for (k, e) in envs.iter().enumerate() {
            let len = k as u64 + 1;
            assert_eq!(m.env_len(*e), len);
            // log2(len) rounded up, plus one.
            let log = 64 - u64::from(len.leading_zeros()) + 1;
            for i in 0..len {
                let (s, visited) = m.lookup_counted(*e, i).expect("in range");
                // The slot at index i is the value made len - 1 - i.
                match s {
                    Slot::Value(v) => assert_eq!(v as u64, len - 1 - i),
                    Slot::Dead(..) => panic!("a dead term"),
                }
                assert!(visited <= 3 * log, "length {len}, index {i}: {visited} cells");
                worst = worst.max(visited);
            }
            assert!(m.lookup(*e, len).is_none());
        }
        assert!(m.lookup(None, 0).is_none());
        println!("the longest lookup in 2,000 slots visits {worst} cells");
    }
}
