//! Check 7 of FORMAT.md section 12.1, the kernel's live check, computed
//! with the work method of section 12.2. It gives the same answer as
//! `Term.tree ⟨book, p, [], [], []⟩ []` of `bendtt.lean` (lines 1419 to
//! 1442) on each member, with the index of a callee as check 7 gives it.
//!
//! The kernel's check of one body is a conjunction of two kinds of parts:
//!
//! - the use checks, `Quan.allows q (Term.uses f 0)`, at each `Lam` and each
//!   `Let` that `Term.live` and `Term.tree` read;
//! - the call checks, `Term.called`, at each `App` and `Ref` that
//!   `Term.live` reads with `top` true.
//!
//! A conjunction does not depend on the order of its parts, so this module
//! computes them in two walks. [`uses_allowed`] makes the use checks in one
//! walk with a counter for each binder ("The use counts" in section 12.2).
//! `Walk::calls_allowed` follows `Term.tree` and `Term.live` with their
//! guard and makes the call checks. To compare the arguments of a call that
//! names its own member, it keeps the result of `Pat.cmp` for each path and
//! argument for the time of one evaluation of `Term.called` ("The descent
//! of a call" in section 12.2).
//!
//! No function calls itself: each walk is a loop with stacks on the heap,
//! so a body of any depth is checked on any thread. The module requires a
//! group that passed checks 1 to 6.

use std::cmp::Ordering;
use std::collections::HashMap;
use std::ops::Range;

use bendtt_check::Quan;
use bendtt_check::quan::{quan_allows, quan_live};

use crate::group::{Group, Kind};

/// The first member, in position order, whose body fails the live check,
/// or `None` when every member passes.
pub fn first_not_live(g: &Group) -> Option<usize> {
    let mut w = Walk::new(g);
    for (p, m) in g.members().iter().enumerate() {
        let root = m.body_root;
        if !uses_allowed(g, root) {
            return Some(p);
        }
        w.self_ = p;
        if !w.calls_allowed(root) {
            return Some(p);
        }
    }
    None
}

/// Whether a child of a live node is live (FORMAT.md section 7.1), for
/// child `j` of a node of this kind.
pub(crate) fn child_live(kind: &Kind, j: usize) -> bool {
    match kind {
        Kind::Ann => j == 0,
        Kind::Let(q) => j == 1 || quan_live(*q),
        Kind::Lam(_) => true,
        Kind::App(q) => j == 0 || quan_live(*q),
        Kind::Tup(q) => j == 1 || quan_live(*q),
        Kind::Prj => true,
        Kind::Mat(_) => true,
        Kind::Rwt => j != 1,
        Kind::Min => true,
        // `Typ`, `All`, `Sig` and `Eql`: every child is dead. The other
        // kinds have no children.
        _ => false,
    }
}

/// The live children of node `i`, a node at a live position.
fn live_children(g: &Group, i: usize) -> impl Iterator<Item = usize> + '_ {
    let n = g.node(i);
    n.children().iter().enumerate().filter(move |(j, _)| child_live(&n.kind, *j)).map(|(_, &c)| c)
}

/// Child `j` of node `i`.
fn child(g: &Group, i: usize, j: usize) -> usize {
    g.node(i).children()[j]
}

// ---------------------------------------------------------------------------
// The use checks
// ---------------------------------------------------------------------------

/// An entry of the stack of the use walk.
enum UseStep {
    /// Read the node with this index.
    Visit(usize),
    /// Push a counter for a binder.
    Enter,
    /// Remove the top counter and check it against the quantity.
    Leave(Quan),
}

/// Whether each `Lam` and each `Let` at a live position of the term whose
/// root is node `root` passes `Quan.allows q (Term.uses f 0)`.
///
/// The walk reads the live positions of FORMAT.md section 7.1. It keeps one
/// counter for each `Lam` and `Let` on the path from the root, the nearest
/// on top. A `Var` with index `i` adds 1 to the counter `i` places below the
/// top. A counter stops at 2, because `Quan.allows` reads only whether the
/// count is 0, 1, or 2 or more.
pub fn uses_allowed(g: &Group, root: usize) -> bool {
    let mut walk = vec![UseStep::Visit(root)];
    let mut counts: Vec<u8> = Vec::new();
    while let Some(step) = walk.pop() {
        match step {
            UseStep::Enter => counts.push(0),
            UseStep::Leave(q) => {
                let c = counts.pop().expect("each Leave follows its Enter");
                if !quan_allows(q, u64::from(c)) {
                    return false;
                }
            }
            UseStep::Visit(i) => use_visit(g, i, &mut walk, &mut counts),
        }
    }
    true
}

/// One node of the use walk.
fn use_visit(g: &Group, i: usize, walk: &mut Vec<UseStep>, counts: &mut [u8]) {
    match g.node(i).kind {
        Kind::Var(v) => {
            // Check 4 has passed, so the counter exists.
            let v = v as usize;
            if v < counts.len() {
                let at = counts.len() - 1 - v;
                if counts[at] < 2 {
                    counts[at] += 1;
                }
            }
        }
        Kind::Lam(q) => under_binder(walk, q, child(g, i, 0)),
        Kind::Let(q) => {
            // v is live when q is not Q0, and it is not under the binder.
            if quan_live(q) {
                walk.push(UseStep::Visit(child(g, i, 0)));
            }
            under_binder(walk, q, child(g, i, 1));
        }
        _ => {
            for c in live_children(g, i) {
                walk.push(UseStep::Visit(c));
            }
        }
    }
}

/// Adds the entries that read `f` under a new counter, then check the
/// counter against `q`. The stack is read from the top, so the entries are
/// pushed in the reverse order.
fn under_binder(walk: &mut Vec<UseStep>, q: Quan, f: usize) {
    walk.push(UseStep::Leave(q));
    walk.push(UseStep::Visit(f));
    walk.push(UseStep::Enter);
}

// ---------------------------------------------------------------------------
// The call checks: `Term.tree` and `Term.live` (lines 1382 to 1442)
// ---------------------------------------------------------------------------

/// What a frame of the call walk computes.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    /// `Term.tree g ps t`.
    Tree,
    /// `Term.live g true t`.
    Live,
    /// `Term.live g false t`: the head of an `App`.
    Head,
}

/// A frame of the call walk: a node, its mode, its pending list, and the
/// sizes of the guard's lists when the frame was pushed.
struct Frame {
    node: usize,
    mode: Mode,
    ps: usize,
    tags: usize,
    cols: usize,
    hits: usize,
}

/// A node of the tree of paths. The root of a column is the path `[]`;
/// child 0 and child 1 of the node of path `π` are the paths `false :: π`
/// and `true :: π`. Two tags are equal exactly when they are the same node.
/// Node 0 is not a path: a tag 0 is the kernel's `none`.
struct PathNode {
    parent: usize,
    kids: Option<(usize, usize)>,
    /// The number of counted entries of the guard (tags and hits) at this
    /// node.
    here: usize,
    /// The number of children whose `here` or `below` is not 0.
    below: u8,
}

/// What a frame of the comparison (`Pat.cmp`) does now.
#[derive(Clone, Copy)]
enum Phase {
    /// `Pat.fields` at the path node `at` and the argument node `arg`, along
    /// the right spine of the argument, with the `Ordering` of the fields
    /// before them.
    Fields { at: usize, arg: usize, before: Ordering },
    /// `Pat.visit` at the path node `at`, along the right spine of the
    /// pattern, with the path node `bad` where `Pat.fields` failed.
    Visit { bad: usize, at: usize },
}

/// A frame of the comparison: one `Pat.cmp` call on the path node `n` and
/// the argument node `x`.
struct Call {
    n: usize,
    x: usize,
    phase: Phase,
}

/// The guard of `Term.tree` (lines 141 to 148) and the work of the walk.
///
/// The guard's lists are stacks. A frame records their sizes, and the walk
/// sets the sizes back when it takes the frame. A pending list `ps` is a
/// list of cells that are never changed, so a frame records only its first
/// cell.
///
/// The counts of the path nodes (`here` and `below`) hold the first
/// `counted` tags and the first `counted_hits` hits. A node is a pair of the
/// patterns of `Guard.pat` when one of its children has a counted entry at
/// it or below it. Between two evaluations of `Term.called`, `pop_frame`
/// takes out the entries that the guard loses, and `mark_patterns` adds the
/// new ones, so an evaluation does not read again the entries that were in
/// the guard at the one before.
///
/// `index` holds the number of hits for each pair of a path node and a
/// label. A hit adds 1 when it is added to the guard, and `pop_frame` takes
/// 1 away when the guard loses it. So `Guard.at` on a label reads one pair,
/// and not every hit of the guard.
struct Walk<'g> {
    g: &'g Group,
    self_: usize,
    work: Vec<Frame>,
    /// For each column: the node of its root, and whether it is live.
    cols: Vec<(usize, bool)>,
    /// One path node, or 0, for each binder; the nearest binder last.
    tags: Vec<usize>,
    /// The path node and the label of each hit.
    hits: Vec<(usize, Range<usize>)>,
    /// The number of hits for each pair of a path node and the bytes of a
    /// label. A pair whose number goes back to 0 is removed.
    index: HashMap<(usize, &'g [u8]), usize>,
    /// The cells of the pending lists: a tag and the next cell. Cell 0 is
    /// the empty list.
    cells: Vec<(usize, usize)>,
    paths: Vec<PathNode>,
    counted: usize,
    counted_hits: usize,
    /// The `App` nodes of the call being checked, from the outermost.
    apps: Vec<usize>,
    calls: Vec<Call>,
    /// `Pat.cmp` results of the current evaluation of `Term.called`, by path
    /// node and argument node.
    memo: HashMap<(usize, usize), Ordering>,
}

impl<'g> Walk<'g> {
    fn new(g: &'g Group) -> Walk<'g> {
        Walk {
            g,
            self_: 0,
            work: Vec::new(),
            cols: Vec::new(),
            tags: Vec::new(),
            hits: Vec::new(),
            index: HashMap::new(),
            cells: Vec::new(),
            paths: Vec::new(),
            counted: 0,
            counted_hits: 0,
            apps: Vec::new(),
            calls: Vec::new(),
            memo: HashMap::new(),
        }
    }

    /// Whether every `Term.called` that `Term.tree ⟨book, self, [], [], []⟩
    /// []` evaluates on the term whose root is node `root` gives true.
    fn calls_allowed(&mut self, root: usize) -> bool {
        self.reset();
        self.push_frame(root, Mode::Tree, 0);
        while let Some(f) = self.pop_frame() {
            let ok = match f.mode {
                Mode::Tree => self.tree(f.node, f.ps),
                Mode::Live => self.live(f.node, true),
                Mode::Head => self.live(f.node, false),
            };
            if !ok {
                return false;
            }
        }
        true
    }

    /// Empties the guard and the work stacks, and adds node 0 and cell 0.
    fn reset(&mut self) {
        self.work.clear();
        self.cols.clear();
        self.tags.clear();
        self.hits.clear();
        self.index.clear();
        self.cells.clear();
        self.paths.clear();
        self.apps.clear();
        self.calls.clear();
        self.memo.clear();
        self.counted = 0;
        self.counted_hits = 0;
        self.cells.push((0, 0));
        self.new_node(0);
    }

    /// Adds a frame for node `node`, with the sizes of the guard's lists as
    /// they are now.
    fn push_frame(&mut self, node: usize, mode: Mode, ps: usize) {
        let f = Frame { node, mode, ps, tags: self.tags.len(), cols: self.cols.len(), hits: self.hits.len() };
        self.work.push(f);
    }

    /// Takes the top frame and sets the guard's lists back to the sizes it
    /// recorded. The entries that the lists lose are taken out of the counts
    /// first.
    ///
    /// This is exact because each list only grows between the time a frame
    /// is pushed and the time it is taken: the frames above it belong to
    /// terms whose guards extend its guard. A `Mat` and a `Let` push the
    /// frame of `m` (or `v`) first, and the frame of `h` (or `f`), with one
    /// more hit (or tag), after it, so that frame is taken first.
    fn pop_frame(&mut self) -> Option<Frame> {
        let f = self.work.pop()?;
        while self.counted > f.tags {
            self.counted -= 1;
            let t = self.tags[self.counted];
            if t != 0 {
                uncount(&mut self.paths, t);
            }
        }
        while self.counted_hits > f.hits {
            self.counted_hits -= 1;
            uncount(&mut self.paths, self.hits[self.counted_hits].0);
        }
        let g = self.g;
        for (n, l) in &self.hits[f.hits..] {
            let key = (*n, g.label(l));
            let c = self.index.get_mut(&key).expect("a hit of the guard is in the index");
            *c -= 1;
            if *c == 0 {
                self.index.remove(&key);
            }
        }
        self.tags.truncate(f.tags);
        self.cols.truncate(f.cols);
        self.hits.truncate(f.hits);
        Some(f)
    }

    /// `Term.tree g ps t` for node `i` (lines 1419 to 1442). False when a
    /// call check fails here; otherwise pushes the frames of the subterms
    /// that the kernel reads next.
    fn tree(&mut self, i: usize, ps: usize) -> bool {
        let g = self.g;
        match g.node(i).kind {
            Kind::Lam(q) => {
                // The variable gets the next pending tag, or the root of a
                // new column of the `Lam`'s liveness.
                let (p, rest) = self.guard_next(ps, quan_live(q));
                self.tags.push(p);
                self.push_frame(child(g, i, 0), Mode::Tree, rest);
                true
            }
            Kind::Prj => {
                // The next piece splits into its two parts, pending next.
                let (p, rest) = self.guard_next(ps, true);
                let (a, b) = if p != 0 { self.split(p) } else { (0, 0) };
                let tail = self.cons(b, rest);
                let pending = self.cons(a, tail);
                self.push_frame(child(g, i, 0), Mode::Tree, pending);
                true
            }
            Kind::Mat(ref label) => {
                // `h` with the hit of the label, `m` with the piece pending
                // again. The frame of `m` first, without the new hit.
                let (p, rest) = self.guard_next(ps, true);
                let again = self.cons(p, rest);
                self.push_frame(child(g, i, 1), Mode::Tree, again);
                if p != 0 {
                    *self.index.entry((p, g.label(label))).or_insert(0) += 1;
                    self.hits.push((p, label.clone()));
                }
                self.push_frame(child(g, i, 0), Mode::Tree, rest);
                true
            }
            Kind::Efq => true,
            Kind::App(_) if self.tree_app(i, ps) => true,
            _ => self.live(i, true),
        }
    }

    /// The case `App q f (Var v)` of `Term.tree`, when the head of `f` takes
    /// an argument: `f` with the tag of `v` pending first. False, and
    /// nothing done, when the `App` at node `i` is not of this case.
    fn tree_app(&mut self, i: usize, ps: usize) -> bool {
        let g = self.g;
        let f = child(g, i, 0);
        let Kind::Var(v) = g.node(child(g, i, 1)).kind else {
            return false;
        };
        if !takes(&g.node(head(g, f)).kind) {
            return false;
        }
        // `(g.tags[v]?).join :: ps`.
        let t = self.tag_of(v as usize);
        let pending = self.cons(t, ps);
        self.push_frame(f, Mode::Tree, pending);
        true
    }

    /// `Term.live g top t` for node `i` (lines 1382 to 1416). False when a
    /// call check fails here; otherwise pushes the frames of the subterms
    /// that the kernel reads next.
    fn live(&mut self, i: usize, top: bool) -> bool {
        let g = self.g;
        match g.node(i).kind {
            Kind::App(q) => {
                if top && !self.called(i) {
                    return false;
                }
                self.push_frame(child(g, i, 0), Mode::Head, 0);
                if quan_live(q) {
                    self.push_frame(child(g, i, 1), Mode::Live, 0);
                }
                true
            }
            Kind::Key(_) | Kind::Member(_) => !top || self.called(i),
            Kind::Let(q) => {
                // The frame of v first, outside the binder.
                if quan_live(q) {
                    self.push_frame(child(g, i, 0), Mode::Live, 0);
                }
                self.tags.push(0);
                self.push_frame(child(g, i, 1), Mode::Live, 0);
                true
            }
            Kind::Lam(_) => {
                self.tags.push(0);
                self.push_frame(child(g, i, 0), Mode::Live, 0);
                true
            }
            _ => {
                // Ann, Tup, Prj, Mat, Rwt and Min: their live children, each
                // with top true. Every other kind gives true.
                for c in live_children(g, i) {
                    self.push_frame(c, Mode::Live, 0);
                }
                true
            }
        }
    }

    /// `Guard.next g ps l` (lines 501 to 506): the first pending tag and the
    /// rest of the list, or, when the list is empty, the root of a new
    /// column of liveness `l`.
    fn guard_next(&mut self, ps: usize, l: bool) -> (usize, usize) {
        if ps != 0 {
            return self.cells[ps];
        }
        let p = self.new_node(0);
        self.cols.push((p, l));
        (p, 0)
    }

    /// The tag of the variable with index `v`, or 0 when there is none
    /// (`g.tags[v]?` gives `none` for an index out of the list).
    fn tag_of(&self, v: usize) -> usize {
        let n = self.tags.len();
        if v < n { self.tags[n - 1 - v] } else { 0 }
    }

    /// A new cell of a pending list: `t :: next`.
    fn cons(&mut self, t: usize, next: usize) -> usize {
        self.cells.push((t, next));
        self.cells.len() - 1
    }

    /// A new node of the tree of paths, below `up` (0 for the root of a
    /// column).
    fn new_node(&mut self, up: usize) -> usize {
        self.paths.push(PathNode { parent: up, kids: None, here: 0, below: 0 });
        self.paths.len() - 1
    }

    /// The nodes of the paths `false :: π` and `true :: π`, for the node `n`
    /// of the path `π`. Both are made the first time.
    fn split(&mut self, n: usize) -> (usize, usize) {
        if let Some(k) = self.paths[n].kids {
            return k;
        }
        let a = self.new_node(n);
        let b = self.new_node(n);
        self.paths[n].kids = Some((a, b));
        (a, b)
    }

    /// The children of a node where the current pattern is a pair. Such a
    /// node is the parent of a tag or hit node, and nodes below a node are
    /// made only by `split`, so it has both.
    fn kids(&self, n: usize) -> (usize, usize) {
        self.paths[n].kids.expect("a pair node of a pattern has both children")
    }

    // -----------------------------------------------------------------------
    // `Term.called` (lines 1373 to 1379)
    // -----------------------------------------------------------------------

    /// `Term.called g t` for node `i`.
    fn called(&mut self, i: usize) -> bool {
        let g = self.g;
        self.apps.clear();
        let mut h = i;
        while let Kind::App(_) = g.node(h).kind {
            self.apps.push(h);
            h = child(g, h, 0);
        }
        // A head that is not a reference: true. A key: an earlier
        // definition, so true.
        let Kind::Member(q) = g.node(h).kind else {
            return true;
        };
        let q = q as usize;
        match q.cmp(&self.self_) {
            Ordering::Less => true,
            Ordering::Greater => false,
            Ordering::Equal => self.descend() == Ordering::Less,
        }
    }

    /// `Arg.descend g 0 xs` (lines 1365 to 1370) for the arguments of the
    /// spine in `apps`. The first argument is the x of the innermost `App`,
    /// the last entry of `apps`.
    fn descend(&mut self) -> Ordering {
        self.mark_patterns();
        self.memo.clear();
        let n = self.apps.len();
        for j in 0..n {
            let o = self.arg_cmp(j, self.apps[n - 1 - j]);
            if o != Ordering::Equal {
                return o;
            }
        }
        Ordering::Equal
    }

    /// `Arg.cmp g j (q, x)` (lines 1356 to 1363) for the argument of the
    /// `App` at node `app`.
    fn arg_cmp(&mut self, j: usize, app: usize) -> Ordering {
        let g = self.g;
        let live = match g.node(app).kind {
            Kind::App(q) => quan_live(q),
            _ => unreachable!("apps holds App nodes"),
        };
        // `g.cols[j]? != some (Quan.live q)`.
        let Some(&(root, l)) = self.cols.get(j) else {
            return Ordering::Greater;
        };
        if l != live {
            return Ordering::Greater;
        }
        if !live {
            return Ordering::Equal;
        }
        // `Pat.cmp g j (g.pat j) [] x`: the root of column j is the path [].
        self.cmp(root, child(g, app, 1))
    }

    /// `Guard.pat` (lines 1302 to 1305) for every column at once. `Pat.ins`
    /// makes a pair of each node of a path that is a proper start of the
    /// path of a tag in `g.tags` or of a hit in `g.hits`, and every other
    /// node of a pattern is a hole. Those are the nodes with a child that has
    /// a counted entry at it or below it, once every entry of the guard is
    /// counted. This adds the entries that the guard has gained since the
    /// last time.
    fn mark_patterns(&mut self) {
        for i in self.counted..self.tags.len() {
            let t = self.tags[i];
            if t != 0 {
                count(&mut self.paths, t);
            }
        }
        self.counted = self.tags.len();
        for i in self.counted_hits..self.hits.len() {
            count(&mut self.paths, self.hits[i].0);
        }
        self.counted_hits = self.hits.len();
    }

    /// Whether the pattern of the current evaluation of `Term.called` is a
    /// pair at node `n`.
    fn is_pair(&self, n: usize) -> bool {
        self.paths[n].below != 0
    }

    /// `Guard.at g j π x` (lines 1309 to 1312), for the node `n` of the path
    /// `π` of column `j` and the argument node `x`. Labels are compared by
    /// their bytes. For a label, it reads the number of hits of the pair of
    /// `n` and the label.
    fn at(&self, n: usize, x: usize) -> bool {
        let g = self.g;
        match &g.node(x).kind {
            Kind::Var(v) => self.tag_of(*v as usize) == n,
            Kind::Lab(r) => self.index.contains_key(&(n, g.label(r))),
            _ => false,
        }
    }

    // -----------------------------------------------------------------------
    // `Pat.cmp`, `Pat.fields` and `Pat.visit` (lines 1314 to 1354)
    // -----------------------------------------------------------------------

    /// `Pat.cmp g j p π x`, for the node `n` of the path `π` and the
    /// argument node `x`. The pattern `p` is the pattern of the current
    /// evaluation at `n` (`is_pair`).
    ///
    /// Each `Pat.cmp` call is a frame on `calls`. A frame that needs the
    /// result of a `Pat.cmp` call on a deeper path pushes a frame for it and
    /// waits. When a frame ends, its result is kept in the memo table and
    /// given to the frame below it. The kernel's calls go to deeper paths
    /// only (its measure is the size of the pattern), so the loop ends.
    fn cmp(&mut self, n: usize, x: usize) -> Ordering {
        if let Some(&r) = self.memo.get(&(n, x)) {
            return r;
        }
        self.calls.clear();
        self.push_call(n, x);
        let mut got: Option<Ordering> = None;
        while let Some(top) = self.calls.len().checked_sub(1) {
            got = match self.calls[top].phase {
                Phase::Fields { .. } => self.step_fields(top, got),
                Phase::Visit { .. } => self.step_visit(top, got),
            };
        }
        self.memo[&(n, x)]
    }

    /// Adds the frame of a new `Pat.cmp` call. It starts with `Pat.fields`
    /// on the same node and argument, with no fields before them (`eq`).
    fn push_call(&mut self, n: usize, x: usize) {
        self.calls.push(Call { n, x, phase: Phase::Fields { at: n, arg: x, before: Ordering::Equal } });
    }

    /// Ends the frame `top` with the result `o`: keeps it in the memo table,
    /// removes the frame, and gives `o` to the frame below.
    fn finish(&mut self, top: usize, o: Ordering) -> Option<Ordering> {
        let c = &self.calls[top];
        self.memo.insert((c.n, c.x), o);
        self.calls.truncate(top);
        Some(o)
    }

    /// One step of `Pat.fields` (lines 1331 to 1341) in the frame `top`.
    /// `got` is the result of the `Pat.cmp` call that the frame waits for:
    /// the first field of the `Tup` it reads, against the path `false :: π`.
    ///
    /// `Pat.fields` goes down the right spine of the argument. The
    /// `Ordering` of a `Tup` is that of its first field, then (with
    /// `Ordering.then`) that of the rest, so the frame keeps the `Ordering`
    /// of the fields before as it goes.
    fn step_fields(&mut self, top: usize, got: Option<Ordering>) -> Option<Ordering> {
        if let Some(r) = got {
            return self.field_got(top, r);
        }
        let Phase::Fields { at: n, arg: x, before } = self.calls[top].phase else { unreachable!("a Fields frame") };
        // `g.at j π x`: eq, so the fields give the `Ordering` before them.
        if self.at(n, x) {
            return self.finish(top, before);
        }
        let is_tup = matches!(self.g.node(x).kind, Kind::Tup(_));
        if !self.is_pair(n) || !is_tup {
            return self.fields_failed(top, n);
        }
        self.field_tup(top, n, x)
    }

    /// `Pat.fields` of a pair pattern at node `n` and the `Tup` at node `x`:
    /// the first field against the path `false :: π`.
    fn field_tup(&mut self, top: usize, n: usize, x: usize) -> Option<Ordering> {
        let g = self.g;
        let (a, _) = self.kids(n);
        let first = child(g, x, 0);
        let Kind::Tup(q) = g.node(x).kind else { unreachable!("a Tup node") };
        if !quan_live(q) {
            // A dead first field: eq when it is the variable or the label of
            // the path, else gt.
            let o = if self.at(a, first) { Ordering::Equal } else { Ordering::Greater };
            return self.field_got(top, o);
        }
        if let Some(&known) = self.memo.get(&(a, first)) {
            return self.field_got(top, known);
        }
        self.push_call(a, first);
        None
    }

    /// The first field of the `Tup` that the frame `top` reads compares as
    /// `o`. On `gt`, `Pat.fields` fails with the path `false :: π`.
    /// Otherwise the frame goes on with the second field and the path
    /// `true :: π`.
    fn field_got(&mut self, top: usize, o: Ordering) -> Option<Ordering> {
        let Phase::Fields { at: n, arg: x, before } = self.calls[top].phase else { unreachable!("a Fields frame") };
        let (a, b) = self.kids(n);
        if o == Ordering::Greater {
            return self.fields_failed(top, a);
        }
        let second = child(self.g, x, 1);
        self.calls[top].phase = Phase::Fields { at: b, arg: second, before: before.then(o) };
        None
    }

    /// `Pat.fields` of the frame `top` failed with the path node `bad`. Then
    /// `Pat.cmp` gives `gt` when its pattern is a hole, and otherwise `lt`
    /// when `Pat.visit g j bad b (true :: π) x` is true and `gt` when it is
    /// false.
    fn fields_failed(&mut self, top: usize, bad: usize) -> Option<Ordering> {
        let n = self.calls[top].n;
        if !self.is_pair(n) {
            return self.finish(top, Ordering::Greater);
        }
        let (_, b) = self.kids(n);
        self.calls[top].phase = Phase::Visit { bad, at: b };
        None
    }

    /// One step of `Pat.visit` (lines 1347 to 1353) in the frame `top`.
    /// `got` is the result of the `Pat.cmp` call that the frame waits for:
    /// the whole argument against the path `false :: ρ`.
    ///
    /// `Pat.visit` goes down the right spine of the pattern. It is true at
    /// the first node `ρ` whose path `false :: ρ` is not `bad` and against
    /// which the whole argument is not `gt`; it is false at a hole.
    fn step_visit(&mut self, top: usize, got: Option<Ordering>) -> Option<Ordering> {
        let Some(r) = got else {
            return self.visit_node(top);
        };
        if r != Ordering::Greater {
            return self.finish(top, Ordering::Less);
        }
        let Phase::Visit { bad, at: m } = self.calls[top].phase else { unreachable!("a Visit frame") };
        let (_, b) = self.kids(m);
        self.calls[top].phase = Phase::Visit { bad, at: b };
        None
    }

    /// `Pat.visit` of the frame `top` at its current node `ρ`: false at a
    /// hole; the next node when `false :: ρ` is `bad`; otherwise the
    /// comparison of the whole argument against `false :: ρ`.
    fn visit_node(&mut self, top: usize) -> Option<Ordering> {
        let Phase::Visit { bad, at: m } = self.calls[top].phase else { unreachable!("a Visit frame") };
        if !self.is_pair(m) {
            return self.finish(top, Ordering::Greater);
        }
        let (a, b) = self.kids(m);
        if a == bad {
            self.calls[top].phase = Phase::Visit { bad, at: b };
            return None;
        }
        let x = self.calls[top].x;
        // A known result is given at the next step, as if a frame had given
        // it.
        if let Some(&known) = self.memo.get(&(a, x)) {
            return Some(known);
        }
        self.push_call(a, x);
        None
    }
}

/// Whether a counted entry is at the path node `p` or below it.
fn active(p: &PathNode) -> bool {
    p.here != 0 || p.below != 0
}

/// Counts an entry at path node `n`. When `n` had no counted entry at it or
/// below it, its parent gains a child with one, and so on up the column; the
/// walk stops at the first node that already had one.
fn count(paths: &mut [PathNode], n: usize) {
    let mut was = active(&paths[n]);
    paths[n].here += 1;
    let mut m = paths[n].parent;
    while !was && m != 0 {
        was = active(&paths[m]);
        paths[m].below += 1;
        m = paths[m].parent;
    }
}

/// Takes an entry at path node `n` out of the counts: the inverse of
/// `count`.
fn uncount(paths: &mut [PathNode], n: usize) {
    paths[n].here -= 1;
    let mut gone = !active(&paths[n]);
    let mut m = paths[n].parent;
    while gone && m != 0 {
        paths[m].below -= 1;
        gone = !active(&paths[m]);
        m = paths[m].parent;
    }
}

/// The head of the spine of node `i`: the first node that is not an `App`,
/// following f (`Term.unspine`, lines 277 to 279).
fn head(g: &Group, i: usize) -> usize {
    let mut i = i;
    while let Kind::App(_) = g.node(i).kind {
        i = child(g, i, 0);
    }
    i
}

/// `Term.takes` (lines 282 to 287).
fn takes(kind: &Kind) -> bool {
    matches!(kind, Kind::Lam(_) | Kind::Prj | Kind::Mat(_) | Kind::Efq)
}
