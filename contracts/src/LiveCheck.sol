// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.38;

import {FormCodec} from "./FormCodec.sol";

/// @title Check 7 of `FORMAT.md` section 12.1: the kernel's live check
/// @notice `firstNotLive` gives the first member, in position order, whose
/// body fails `Term.tree ⟨book, p, [], [], []⟩ []` of `bendtt.lean` (lines
/// 1419 to 1442, called at lines 1453 to 1454), with the index of a callee
/// as check 7 gives it: a tag 0x01 reference is before every member, and a
/// tag 0x13 reference has the index of its position.
///
/// The kernel's check of one body is a conjunction of two kinds of parts:
///
/// - the use checks, `Quan.allows q (Term.uses f 0)`, at each `Lam` and each
///   `Let` that `Term.live` and `Term.tree` read;
/// - the call checks, `Term.called`, at each `App` and `Ref` that
///   `Term.live` reads with `top` true.
///
/// A conjunction does not depend on the order of its parts, so this library
/// computes them in two walks. `usesAllowed` makes the use checks in one walk
/// with a counter for each binder, as `FORMAT.md` section 12.2 gives it.
/// `callsAllowed` follows `Term.tree` and `Term.live` with their guard, and
/// makes the call checks. To compare the arguments of a call that names its
/// own member, it keeps the result of `Pat.cmp` for each column, path and
/// argument for the time of one evaluation of `Term.called`, as section 12.2
/// gives it.
///
/// The library requires a group that passed checks 1 to 6. No function calls
/// itself: each walk is a loop, with stacks in memory (`FormCodec.Stack`).
library LiveCheck {
    // ---------------------------------------------------------------------
    // Values of `Ordering` (Lean's `lt`, `eq` and `gt`)
    // ---------------------------------------------------------------------

    uint256 internal constant LT = 1;
    uint256 internal constant EQ = 2;
    uint256 internal constant GT = 3;

    // ---------------------------------------------------------------------
    // Entries of the stack of the use walk
    // ---------------------------------------------------------------------

    /// Read the node at offset `e >> 2`.
    uint256 private constant USE_VISIT = 0;
    /// Push a counter for a binder.
    uint256 private constant USE_ENTER = 1;
    /// Remove the top counter and check it against the quantity `e >> 2`.
    uint256 private constant USE_LEAVE = 2;

    // ---------------------------------------------------------------------
    // Modes of a frame of the call walk
    // ---------------------------------------------------------------------

    /// `Term.tree g ps t`.
    uint256 private constant TREE = 0;
    /// `Term.live g true t`.
    uint256 private constant LIVE = 1;
    /// `Term.live g false t`: the head of an `App`.
    uint256 private constant HEAD = 2;

    /// A frame of the call walk is two words. Word 0 holds the offset of the
    /// node, the head hint (see `_treeApp`) and the mode; word 1 holds the
    /// pending list and the sizes of the tags, the columns and the hits.
    /// Each field has 64 bits. Every value is an offset in the group or an
    /// index or size of an array in memory, and Solidity reverts when memory
    /// would go past 2^64 bytes, so each value is less than 2^64.
    uint256 private constant MASK64 = 0xffffffffffffffff;

    // ---------------------------------------------------------------------
    // Words of each entry of the strided stacks of the call walk
    // ---------------------------------------------------------------------

    /// A hit is two words: its node and its label hash.
    uint256 private constant HIT = 2;
    /// A cell of a pending list is two words: its tag and the next cell.
    uint256 private constant CELL = 2;
    /// A node of the tree of paths is four words: its parent, child 0,
    /// child 1 and its count (see `State`).
    uint256 private constant NODE = 4;

    // ---------------------------------------------------------------------
    // Phases of a frame of the comparison (`Pat.cmp`)
    // ---------------------------------------------------------------------

    /// `Pat.fields`, along the right spine of the argument.
    uint256 private constant FIELDS = 0;
    /// `Pat.visit`, along the right spine of the pattern.
    uint256 private constant VISIT = 1;

    /// The number of words of a frame of the comparison: the path node and
    /// the argument of the `Pat.cmp` call, the phase, and three words of
    /// state for the phase.
    uint256 private constant CALL = 6;

    /// The number of slots of a new memo table, and of a new table of hits.
    /// A power of 2.
    uint256 private constant MEMO_SLOTS = 16;

    // ---------------------------------------------------------------------
    // The state of the call walk
    // ---------------------------------------------------------------------

    /// A table from keys (never 0) to values (never 0), with open
    /// addressing. `keys.length` is a power of 2, and at most half of the
    /// slots are in use. `used` lists the slots in use, so that `clear`
    /// reads only those.
    struct Memo {
        uint256[] keys;
        uint256[] vals;
        uint256[] used;
        uint256 count;
    }

    /// The number of hits of the guard for each pair of a node of the tree
    /// of paths and a label hash, with open addressing. `nodes.length` is a
    /// power of 2, and at most half of the slots are in use. A slot is in
    /// use when its node is not 0 (a hit is never at node 0). A pair keeps
    /// its slot when its number goes back to 0. `used` lists the slots in
    /// use, so that `_clearHits` reads only those.
    struct Hits {
        uint256[] nodes;
        uint256[] labels;
        uint256[] counts;
        uint256[] used;
        uint256 count;
    }

    /// The guard of `Term.tree` (lines 141 to 148) and the work of the walk.
    ///
    /// A path of a column (a `Tag` of the kernel without its `Option`) is a
    /// node of a tree of paths: the root of a column is the path `[]`, and
    /// child 0 and child 1 of the node of path `π` are the paths `false :: π`
    /// and `true :: π`. Two tags are equal exactly when they are the same
    /// node. Node 0 is not a path: a tag 0 is the kernel's `none`.
    ///
    /// The guard's lists are stacks. A frame of the walk records their sizes,
    /// and the walk sets the sizes back when it takes the frame. The pending
    /// lists `ps` are lists of cells that are never changed, so a frame
    /// records only the first cell.
    ///
    /// The values that are added together (the two words of a hit, of a
    /// cell, the four words of a node) are kept in one stack, so that one
    /// stack grows at a time and can grow where it is (`FormCodec.push`).
    ///
    /// The count of a node of the tree of paths tells which nodes are pairs
    /// of the patterns of `Guard.pat` (see `_markPatterns`). It is 4 times
    /// the number of counted entries of the guard (tags and hits) at that
    /// node, plus the number of its children whose count is not 0. So a
    /// count is not 0 when a counted entry is at the node or below it, and a
    /// node is a pair when one of its children has such an entry. The
    /// counted entries are the first `counted` tags and the first
    /// `countedHits` words of the hits. Between two evaluations of
    /// `Term.called`, `_popFrame` takes out the entries that the guard
    /// loses, and `_markPatterns` adds the new ones. So the work of the
    /// counts is at most two updates for each entry that the walk adds to
    /// the guard, and an evaluation of `Term.called` does not read again the
    /// entries that were in the guard at the one before.
    ///
    /// `index` holds the number of entries of `hits` for each pair of a node
    /// and a label hash. A hit adds 1 when it is added to the guard, and
    /// `_popFrame` takes 1 away when the guard loses it. So `Guard.at` on a
    /// label reads one pair, and not every hit of the guard.
    struct State {
        bytes g;
        uint256 self;
        // The frames of the walk, two words each.
        FormCodec.Stack work;
        // `cols`: for each column, its root node shifted left by 1, plus 1
        // when the column is live.
        FormCodec.Stack cols;
        // `tags`: one node, or 0, for each binder; the nearest binder on top.
        FormCodec.Stack tags;
        // `hits`: the node and the label hash of each hit, `HIT` words each.
        FormCodec.Stack hits;
        // The cells of the pending lists, `CELL` words each. Cell 0 is the
        // empty list.
        FormCodec.Stack cells;
        // The tree of paths, `NODE` words for each node. Node 0 is not a
        // path.
        FormCodec.Stack paths;
        // The number of tags, and of words of the hits, that the counts of
        // the nodes hold.
        uint256 counted;
        uint256 countedHits;
        // The `App` nodes of the call being checked, from the outermost.
        FormCodec.Stack apps;
        // The frames of the comparison, `CALL` words each.
        FormCodec.Stack calls;
        // `Pat.cmp` results of the current evaluation of `Term.called`.
        Memo memo;
        // The number of hits for each pair of a node and a label hash.
        Hits index;
    }

    // ---------------------------------------------------------------------
    // Check 7
    // ---------------------------------------------------------------------

    /// The first member, in position order, whose body fails the live check.
    /// Returns `found` false when every member passes.
    function firstNotLive(bytes memory g, FormCodec.Layout memory lay) internal pure returns (bool found, uint256 p) {
        State memory st;
        st.g = g;
        st.memo = _newMemo(MEMO_SLOTS);
        st.index = _newHits(MEMO_SLOTS);
        FormCodec.Stack memory walk = FormCodec.newStack();
        FormCodec.Stack memory counts = FormCodec.newStack();
        for (p = 0; p < lay.k; ++p) {
            uint256 root = lay.bodyRoot[p];
            if (!usesAllowed(g, root, walk, counts)) return (true, p);
            st.self = p;
            if (!callsAllowed(st, root)) return (true, p);
        }
        return (false, 0);
    }

    // ---------------------------------------------------------------------
    // The use checks (`FORMAT.md` section 12.2, "The use counts")
    // ---------------------------------------------------------------------

    /// Whether each `Lam` and each `Let` at a live position of the term whose
    /// root is at `root` passes `Quan.allows q (Term.uses f 0)`. `walk` and
    /// `counts` are work stacks; their contents are discarded.
    ///
    /// The walk reads the live positions of `FORMAT.md` section 7.1. It keeps
    /// one counter for each `Lam` and `Let` on the path from the root, the
    /// nearest on top. A `Var` with index `i` adds 1 to the counter `i`
    /// places below the top. A counter stops at 2.
    function usesAllowed(bytes memory g, uint256 root, FormCodec.Stack memory walk, FormCodec.Stack memory counts)
        internal
        pure
        returns (bool)
    {
        walk.size = 0;
        counts.size = 0;
        FormCodec.push(walk, (root << 2) | USE_VISIT);
        while (walk.size > 0) {
            uint256 e = FormCodec.pop(walk);
            uint256 kind = e & 3;
            if (kind == USE_ENTER) {
                FormCodec.push(counts, 0);
            } else if (kind == USE_LEAVE) {
                if (!allows(e >> 2, FormCodec.pop(counts))) return false;
            } else {
                _useVisit(g, e >> 2, walk, counts);
            }
        }
        return true;
    }

    /// `Quan.allows` (lines 200 to 203) for a quantity byte `q` and a count
    /// `n`: `Q0` allows 0 uses, `Q1` at most 1, `Q2` any number.
    function allows(uint256 q, uint256 n) internal pure returns (bool) {
        if (q == 0) return n == 0;
        if (q == 1) return n <= 1;
        return true;
    }

    /// One node of the use walk.
    function _useVisit(bytes memory g, uint256 o, FormCodec.Stack memory walk, FormCodec.Stack memory counts)
        private
        pure
    {
        uint8 tag = FormCodec.tagAt(g, o);
        if (tag == FormCodec.TAG_VAR) {
            uint256 i = FormCodec.u32At(g, o + 1);
            // Check 4 has passed, so the counter exists; a variable bound
            // outside the live path is not counted.
            if (i < counts.size) {
                uint256 at = counts.size - 1 - i;
                if (counts.items[at] < 2) counts.items[at] += 1;
            }
            return;
        }
        if (tag == FormCodec.TAG_LAM) {
            _underBinder(walk, uint8(g[o + 1]), FormCodec.child(g, o, 0));
            return;
        }
        if (tag == FormCodec.TAG_LET) {
            uint8 q = uint8(g[o + 1]);
            // v is live when q is not Q0, and it is not under the binder.
            if (q != 0) FormCodec.push(walk, (FormCodec.child(g, o, 0) << 2) | USE_VISIT);
            _underBinder(walk, q, FormCodec.child(g, o, 1));
            return;
        }
        (uint256 n, uint256 a, uint256 b) = FormCodec.liveChildren(g, o);
        if (n > 0) FormCodec.push(walk, (a << 2) | USE_VISIT);
        if (n > 1) FormCodec.push(walk, (b << 2) | USE_VISIT);
    }

    /// Adds the entries that read `f` under a new counter, and then check
    /// the counter against the quantity `q`. The stack is read from the top,
    /// so the entries are pushed in the reverse order.
    function _underBinder(FormCodec.Stack memory walk, uint256 q, uint256 f) private pure {
        FormCodec.push(walk, (q << 2) | USE_LEAVE);
        FormCodec.push(walk, (f << 2) | USE_VISIT);
        FormCodec.push(walk, USE_ENTER);
    }

    // ---------------------------------------------------------------------
    // The call checks: `Term.tree` and `Term.live` (lines 1382 to 1442)
    // ---------------------------------------------------------------------

    /// Whether every `Term.called` that `Term.tree ⟨book, st.self, [], [], []⟩ []`
    /// evaluates on the term whose root is at `root` gives true.
    function callsAllowed(State memory st, uint256 root) internal pure returns (bool) {
        _reset(st);
        _pushFrame(st, root, TREE, 0, 0);
        while (st.work.size > 0) {
            (uint256 o, uint256 mode, uint256 ps, uint256 head) = _popFrame(st);
            bool ok = mode == TREE ? _tree(st, o, ps, head) : _live(st, o, mode == LIVE);
            if (!ok) return false;
        }
        return true;
    }

    /// Empties the guard and the work stacks, and adds node 0 and cell 0.
    function _reset(State memory st) private pure {
        st.work.size = 0;
        st.cols.size = 0;
        st.tags.size = 0;
        st.hits.size = 0;
        st.cells.size = 0;
        st.paths.size = 0;
        st.apps.size = 0;
        st.calls.size = 0;
        st.counted = 0;
        st.countedHits = 0;
        _clearMemo(st.memo);
        _clearHits(st.index);
        // Cell 0: the empty list.
        _cons(st, 0, 0);
        // Node 0: not a path.
        _newNode(st, 0);
    }

    /// Adds a frame for the node at offset `o`, with the sizes of the guard's
    /// lists as they are now. `head` is the head hint of a `TREE` frame
    /// (see `_treeApp`), or 0 for none.
    function _pushFrame(State memory st, uint256 o, uint256 mode, uint256 ps, uint256 head) private pure {
        FormCodec.push(st.work, o | (head << 64) | (mode << 128));
        FormCodec.push(st.work, ps | (st.tags.size << 64) | (st.cols.size << 128) | (st.hits.size << 192));
    }

    /// Takes the top frame and sets the guard's lists back to the sizes it
    /// recorded. The entries that the lists lose are taken out of the counts
    /// of the tree of paths first, while they are still in the lists.
    ///
    /// This is exact because each list only grows between the time a frame
    /// is pushed and the time it is taken: the frames above it belong to
    /// terms whose guards extend its guard. The one place where a frame is
    /// pushed with smaller sizes than the frame above it is a `Mat` or a
    /// `Let`: there the frame of `m` (or `v`) is pushed first, and the frame
    /// of `h` (or `f`), with one more hit (or tag), is pushed after it and so
    /// is taken first.
    function _popFrame(State memory st) private pure returns (uint256 o, uint256 mode, uint256 ps, uint256 head) {
        uint256 sizes = FormCodec.pop(st.work);
        uint256 w = FormCodec.pop(st.work);
        ps = sizes & MASK64;
        uint256 t = (sizes >> 64) & MASK64;
        uint256 h = sizes >> 192;
        if (t < st.counted) _uncountTags(st, t);
        if (h < st.countedHits) _uncountHits(st, h);
        for (uint256 i = st.hits.size; i > h;) {
            i -= HIT;
            _addHit(st.index, st.hits.items[i], st.hits.items[i + 1], false);
        }
        st.tags.size = t;
        st.cols.size = (sizes >> 128) & MASK64;
        st.hits.size = h;
        o = w & MASK64;
        head = (w >> 64) & MASK64;
        mode = w >> 128;
    }

    /// `Term.tree g ps t` for the term at offset `o` (lines 1419 to 1442).
    /// Returns false when a call check fails here; pushes the frames of the
    /// subterms that the kernel reads next. `head` is the head hint of the
    /// frame, or 0.
    function _tree(State memory st, uint256 o, uint256 ps, uint256 head) private pure returns (bool) {
        uint8 tag = FormCodec.tagAt(st.g, o);
        if (tag == FormCodec.TAG_LAM) {
            _treeLam(st, o, ps);
            return true;
        }
        if (tag == FormCodec.TAG_PRJ) {
            _treePrj(st, o, ps);
            return true;
        }
        if (tag == FormCodec.TAG_MAT) {
            _treeMat(st, o, ps);
            return true;
        }
        if (tag == FormCodec.TAG_EFQ) return true;
        if (tag == FormCodec.TAG_APP && _treeApp(st, o, ps, head)) return true;
        return _live(st, o, true);
    }

    /// The `Lam` case of `Term.tree`: the variable gets the next pending
    /// tag, or the root of a new column of the `Lam`'s liveness.
    function _treeLam(State memory st, uint256 o, uint256 ps) private pure {
        bytes memory g = st.g;
        (uint256 p, uint256 rest) = _next(st, ps, uint8(g[o + 1]) != 0);
        FormCodec.push(st.tags, p);
        _pushFrame(st, FormCodec.child(g, o, 0), TREE, rest, 0);
    }

    /// The `Prj` case of `Term.tree`: the next piece splits into its two
    /// parts, which are pending next.
    function _treePrj(State memory st, uint256 o, uint256 ps) private pure {
        (uint256 p, uint256 rest) = _next(st, ps, true);
        uint256 a = 0;
        uint256 b = 0;
        if (p != 0) (a, b) = _split(st, p);
        uint256 pending = _cons(st, a, _cons(st, b, rest));
        _pushFrame(st, FormCodec.child(st.g, o, 0), TREE, pending, 0);
    }

    /// The case `App q f (Var v)` of `Term.tree`, when the head of f takes an
    /// argument: f with the tag of v pending first. Returns false, and does
    /// nothing, when the `App` at `o` is not of this case.
    ///
    /// `head` is the head of the spine of the `App` at `o` when an earlier
    /// step found it, or 0 (no node is at offset 0). The head of an `App` is
    /// the head of its f. So when f is an `App` again, its frame gets the
    /// same head, and a chain of these cases finds the head once, not once
    /// for each `App` of the chain.
    function _treeApp(State memory st, uint256 o, uint256 ps, uint256 head) private pure returns (bool) {
        bytes memory g = st.g;
        uint256 x = FormCodec.child(g, o, 1);
        uint256 f = FormCodec.child(g, o, 0);
        if (FormCodec.tagAt(g, x) != FormCodec.TAG_VAR) return false;
        uint256 h = head != 0 ? head : _head(g, f);
        if (!_takes(FormCodec.tagAt(g, h))) return false;
        // `(g.tags[v]?).join :: ps`.
        uint256 t = _tagOf(st, FormCodec.u32At(g, x + 1));
        _pushFrame(st, f, TREE, _cons(st, t, ps), h);
        return true;
    }

    /// The `Mat` case of `Term.tree`: `h` with the hit of the label, and `m`
    /// with the piece pending again.
    function _treeMat(State memory st, uint256 o, uint256 ps) private pure {
        bytes memory g = st.g;
        (uint256 p, uint256 rest) = _next(st, ps, true);
        // The frame of m first, without the new hit (see `_popFrame`).
        _pushFrame(st, FormCodec.child(g, o, 1), TREE, _cons(st, p, rest), 0);
        if (p != 0) {
            uint256 label = uint256(FormCodec.labelHashAt(g, o));
            FormCodec.push(st.hits, p);
            FormCodec.push(st.hits, label);
            _addHit(st.index, p, label, true);
        }
        _pushFrame(st, FormCodec.child(g, o, 0), TREE, rest, 0);
    }

    /// `Term.live g top t` for the term at offset `o` (lines 1382 to 1416).
    /// Returns false when a call check fails here; pushes the frames of the
    /// subterms that the kernel reads next.
    function _live(State memory st, uint256 o, bool top) private pure returns (bool) {
        bytes memory g = st.g;
        uint8 tag = FormCodec.tagAt(g, o);
        if (tag == FormCodec.TAG_APP) {
            if (top && !_called(st, o)) return false;
            _pushFrame(st, FormCodec.child(g, o, 0), HEAD, 0, 0);
            if (uint8(g[o + 1]) != 0) _pushFrame(st, FormCodec.child(g, o, 1), LIVE, 0, 0);
            return true;
        }
        if (tag == FormCodec.TAG_REF_KEY || tag == FormCodec.TAG_REF_MEMBER) {
            return !top || _called(st, o);
        }
        if (tag == FormCodec.TAG_LET) {
            // The frame of v first, outside the binder (see `_popFrame`).
            if (uint8(g[o + 1]) != 0) _pushFrame(st, FormCodec.child(g, o, 0), LIVE, 0, 0);
            FormCodec.push(st.tags, 0);
            _pushFrame(st, FormCodec.child(g, o, 1), LIVE, 0, 0);
            return true;
        }
        if (tag == FormCodec.TAG_LAM) {
            FormCodec.push(st.tags, 0);
            _pushFrame(st, FormCodec.child(g, o, 0), LIVE, 0, 0);
            return true;
        }
        // Ann, Tup, Prj, Mat, Rwt and Min: their live children, each with
        // top true. Every other kind gives true.
        (uint256 n, uint256 a, uint256 b) = FormCodec.liveChildren(g, o);
        if (n > 0) _pushFrame(st, a, LIVE, 0, 0);
        if (n > 1) _pushFrame(st, b, LIVE, 0, 0);
        return true;
    }

    /// `Guard.next g ps l` (lines 501 to 506): the first pending tag and the
    /// rest of the list, or, when the list is empty, the root of a new column
    /// of liveness `l`.
    function _next(State memory st, uint256 ps, bool l) private pure returns (uint256 p, uint256 rest) {
        if (ps != 0) return (st.cells.items[CELL * ps], st.cells.items[CELL * ps + 1]);
        p = _newNode(st, 0);
        FormCodec.push(st.cols, (p << 1) | (l ? 1 : 0));
        return (p, 0);
    }

    /// The tag of the variable with index `v`, or 0 when there is none
    /// (`g.tags[v]?` with `none` for an index out of the list).
    function _tagOf(State memory st, uint256 v) private pure returns (uint256) {
        uint256 n = st.tags.size;
        return v < n ? st.tags.items[n - 1 - v] : 0;
    }

    /// The head of the spine of the term at offset `o`: the first node that is
    /// not an `App`, following f (`Term.unspine`, lines 277 to 279).
    function _head(bytes memory g, uint256 o) private pure returns (uint256) {
        while (FormCodec.tagAt(g, o) == FormCodec.TAG_APP) {
            o = FormCodec.child(g, o, 0);
        }
        return o;
    }

    /// `Term.takes` (lines 282 to 287).
    function _takes(uint8 tag) private pure returns (bool) {
        return
            tag == FormCodec.TAG_LAM || tag == FormCodec.TAG_PRJ || tag == FormCodec.TAG_MAT || tag == FormCodec.TAG_EFQ;
    }

    /// A new cell of a pending list: `t :: next`.
    function _cons(State memory st, uint256 t, uint256 next) private pure returns (uint256 cell) {
        cell = st.cells.size / CELL;
        FormCodec.push(st.cells, t);
        FormCodec.push(st.cells, next);
    }

    /// A new node of the tree of paths, below `up` (0 for the root of a
    /// column), with no children and count 0.
    function _newNode(State memory st, uint256 up) private pure returns (uint256 n) {
        n = st.paths.size / NODE;
        FormCodec.push(st.paths, up);
        FormCodec.push(st.paths, 0);
        FormCodec.push(st.paths, 0);
        FormCodec.push(st.paths, 0);
    }

    /// Child `j` (0 or 1) of node `n` of the tree of paths: the node of the
    /// path `false :: π` or `true :: π`, or 0 when it is not made yet.
    function _childNode(State memory st, uint256 n, uint256 j) private pure returns (uint256) {
        return st.paths.items[NODE * n + 1 + j];
    }

    /// The nodes of the paths `false :: π` and `true :: π`, for the node `n`
    /// of the path `π`. Both are made the first time.
    function _split(State memory st, uint256 n) private pure returns (uint256 a, uint256 b) {
        a = _childNode(st, n, 0);
        if (a != 0) return (a, _childNode(st, n, 1));
        a = _newNode(st, n);
        b = _newNode(st, n);
        // Read `st.paths.items` after the two pushes, which can move it.
        st.paths.items[NODE * n + 1] = a;
        st.paths.items[NODE * n + 2] = b;
    }

    // ---------------------------------------------------------------------
    // `Term.called` (lines 1373 to 1379)
    // ---------------------------------------------------------------------

    /// `Term.called g t` for the term at offset `o`.
    function _called(State memory st, uint256 o) private pure returns (bool) {
        bytes memory g = st.g;
        st.apps.size = 0;
        uint256 h = o;
        while (FormCodec.tagAt(g, h) == FormCodec.TAG_APP) {
            FormCodec.push(st.apps, h);
            h = FormCodec.child(g, h, 0);
        }
        uint8 tag = FormCodec.tagAt(g, h);
        // A head that is not a reference: true. A key: an earlier
        // definition, so true.
        if (tag != FormCodec.TAG_REF_MEMBER) return true;
        uint256 q = FormCodec.u32At(g, h + 1);
        if (q < st.self) return true;
        if (q > st.self) return false;
        return _descend(st) == LT;
    }

    /// `Arg.descend g 0 xs` (lines 1365 to 1370) for the arguments of the
    /// spine in `st.apps`. The first argument is the x of the innermost
    /// `App`, the last entry of `st.apps`.
    function _descend(State memory st) private pure returns (uint256) {
        _markPatterns(st);
        _clearMemo(st.memo);
        uint256 n = st.apps.size;
        for (uint256 j = 0; j < n; ++j) {
            uint256 o = _argCmp(st, j, st.apps.items[n - 1 - j]);
            if (o != EQ) return o;
        }
        return EQ;
    }

    /// `Arg.cmp g j (q, x)` (lines 1356 to 1363), for the argument of the
    /// `App` at offset `app`.
    function _argCmp(State memory st, uint256 j, uint256 app) private pure returns (uint256) {
        bytes memory g = st.g;
        bool live = uint8(g[app + 1]) != 0;
        // `g.cols[j]? != some (Quan.live q)`.
        if (j >= st.cols.size) return GT;
        uint256 col = st.cols.items[j];
        if (((col & 1) == 1) != live) return GT;
        if (!live) return EQ;
        // `Pat.cmp g j (g.pat j) [] x`: the root of column j is the path [].
        return _cmp(st, col >> 1, FormCodec.child(g, app, 1));
    }

    /// `Guard.pat` (lines 1302 to 1305) for every column at once. `Pat.ins`
    /// makes a pair of each node of a path that is a proper start of the
    /// path of a tag in `g.tags` or of a hit in `g.hits`, and every other
    /// node of a pattern is a hole. Those nodes are the nodes that have a
    /// child whose count is not 0 (see `State`), once the counts hold every
    /// entry of the guard. This function adds to the counts the entries that
    /// the guard has gained since the last time. A pair has both children,
    /// since paths below a node are made by `_split`.
    function _markPatterns(State memory st) private pure {
        uint256 n = st.tags.size;
        for (uint256 i = st.counted; i < n; ++i) {
            uint256 t = st.tags.items[i];
            if (t != 0) _count(st, t);
        }
        st.counted = n;
        n = st.hits.size;
        for (uint256 i = st.countedHits; i < n; i += HIT) {
            _count(st, st.hits.items[i]);
        }
        st.countedHits = n;
    }

    /// Takes the tags from index `to` on out of the counts.
    function _uncountTags(State memory st, uint256 to) private pure {
        for (uint256 i = st.counted; i > to;) {
            i -= 1;
            uint256 t = st.tags.items[i];
            if (t != 0) _uncount(st, t);
        }
        st.counted = to;
    }

    /// Takes the hits from word `to` on out of the counts.
    function _uncountHits(State memory st, uint256 to) private pure {
        for (uint256 i = st.countedHits; i > to;) {
            i -= HIT;
            _uncount(st, st.hits.items[i]);
        }
        st.countedHits = to;
    }

    /// Adds an entry at node `n` to the counts: 4 at `n`, and 1 at the
    /// parent of each node whose count was 0. Stops at the first node whose
    /// count was not 0, since the nodes above it already count it.
    function _count(State memory st, uint256 n) private pure {
        uint256[] memory items = st.paths.items;
        uint256 c = items[NODE * n + 3];
        items[NODE * n + 3] = c + 4;
        uint256 m = items[NODE * n];
        while (c == 0 && m != 0) {
            c = items[NODE * m + 3];
            items[NODE * m + 3] = c + 1;
            m = items[NODE * m];
        }
    }

    /// Takes an entry at node `n` out of the counts: the inverse of
    /// `_count`.
    function _uncount(State memory st, uint256 n) private pure {
        uint256[] memory items = st.paths.items;
        uint256 c = items[NODE * n + 3] - 4;
        items[NODE * n + 3] = c;
        uint256 m = items[NODE * n];
        while (c == 0 && m != 0) {
            c = items[NODE * m + 3] - 1;
            items[NODE * m + 3] = c;
            m = items[NODE * m];
        }
    }

    /// Whether the pattern at node `n` is a pair, in the current evaluation
    /// of `Term.called`.
    function _isPair(State memory st, uint256 n) private pure returns (bool) {
        return (st.paths.items[NODE * n + 3] & 3) != 0;
    }

    /// `Guard.at g j π x` (lines 1309 to 1312), for the node `n` of the
    /// path `π` of column `j` and the term at offset `x`. For a label, it
    /// reads the number of hits of the pair of `n` and the label hash.
    function _at(State memory st, uint256 n, uint256 x) private pure returns (bool) {
        bytes memory g = st.g;
        uint8 tag = FormCodec.tagAt(g, x);
        if (tag == FormCodec.TAG_VAR) return _tagOf(st, FormCodec.u32At(g, x + 1)) == n;
        if (tag != FormCodec.TAG_LAB) return false;
        return _hitCount(st.index, n, uint256(FormCodec.labelHashAt(g, x))) != 0;
    }

    /// `Ordering.then`: `eq.then o` is `o`; `lt.then o` and `gt.then o` are
    /// `lt` and `gt`.
    function _then(uint256 a, uint256 b) private pure returns (uint256) {
        return a == EQ ? b : a;
    }

    // ---------------------------------------------------------------------
    // `Pat.cmp`, `Pat.fields` and `Pat.visit` (lines 1314 to 1354)
    // ---------------------------------------------------------------------

    /// `Pat.cmp g j p π x`, for the node `n` of the path `π` and the term at
    /// offset `x`. The pattern `p` is the pattern of the current evaluation
    /// at `n` (`_isPair`).
    ///
    /// Each `Pat.cmp` call is a frame of `CALL` words on `st.calls`:
    ///
    /// - word 0 and word 1: `n` and `x` of the call;
    /// - word 2: the phase, `FIELDS` or `VISIT`;
    /// - in `FIELDS`, words 3 to 5: the node and the argument that
    ///   `Pat.fields` reads now, and the `Ordering` of the fields before
    ///   them;
    /// - in `VISIT`, words 3 and 4: the path `bad` and the node that
    ///   `Pat.visit` reads now.
    ///
    /// A frame that needs the result of a `Pat.cmp` call on a deeper path
    /// pushes a frame for it and waits. When a frame ends, its result is
    /// kept in the memo table and given to the frame below it. The kernel's
    /// calls go to deeper paths only (its termination measure is the size
    /// of the pattern), so the loop ends.
    function _cmp(State memory st, uint256 n, uint256 x) private pure returns (uint256 r) {
        r = _memoGet(st.memo, _memoKey(n, x));
        if (r != 0) return r;
        st.calls.size = 0;
        _pushCall(st, n, x);
        bool has = false;
        while (st.calls.size > 0) {
            uint256 base = st.calls.size - CALL;
            if (st.calls.items[base + 2] == FIELDS) (has, r) = _stepFields(st, base, has, r);
            else (has, r) = _stepVisit(st, base, has, r);
        }
    }

    /// Adds the frame of a new `Pat.cmp` call. It starts with `Pat.fields` on
    /// the same node and argument, with no fields before them (`eq`).
    function _pushCall(State memory st, uint256 n, uint256 x) private pure {
        FormCodec.push(st.calls, n);
        FormCodec.push(st.calls, x);
        FormCodec.push(st.calls, FIELDS);
        FormCodec.push(st.calls, n);
        FormCodec.push(st.calls, x);
        FormCodec.push(st.calls, EQ);
    }

    /// Ends the frame at `base` with the result `o`: keeps it in the memo
    /// table, removes the frame, and gives `o` to the frame below.
    function _finish(State memory st, uint256 base, uint256 o) private pure returns (bool, uint256) {
        uint256[] memory f = st.calls.items;
        _memoPut(st.memo, _memoKey(f[base], f[base + 1]), o);
        st.calls.size = base;
        return (true, o);
    }

    /// One step of `Pat.fields` (lines 1331 to 1341) in the frame at `base`.
    /// When `has` is true, `r` is the result of the `Pat.cmp` call that the
    /// frame waits for: the first field of the `Tup` it reads, against the
    /// path `false :: π`.
    ///
    /// `Pat.fields` goes down the right spine of the argument. The
    /// `Ordering` of a `Tup` is that of its first field, then (with
    /// `Ordering.then`) that of the rest, so the frame keeps the `Ordering`
    /// of the fields before as it goes.
    function _stepFields(State memory st, uint256 base, bool has, uint256 r) private pure returns (bool, uint256) {
        if (has) return _fieldGot(st, base, r);
        uint256[] memory f = st.calls.items;
        uint256 n = f[base + 3];
        uint256 x = f[base + 4];
        // `g.at j π x`: eq, so the fields give the `Ordering` before them.
        if (_at(st, n, x)) return _finish(st, base, f[base + 5]);
        if (!_isPair(st, n) || FormCodec.tagAt(st.g, x) != FormCodec.TAG_TUP) return _fieldsFailed(st, base, n);
        return _fieldTup(st, base, n, x);
    }

    /// `Pat.fields` of a pair pattern at node `n` and the `Tup` at offset
    /// `x`: the first field against the path `false :: π`.
    function _fieldTup(State memory st, uint256 base, uint256 n, uint256 x) private pure returns (bool, uint256) {
        bytes memory g = st.g;
        uint256 a = _childNode(st, n, 0);
        uint256 first = FormCodec.child(g, x, 0);
        if (uint8(g[x + 1]) == 0) {
            // A dead first field: eq when it is the variable or the label of
            // the path, else gt.
            return _fieldGot(st, base, _at(st, a, first) ? EQ : GT);
        }
        uint256 known = _memoGet(st.memo, _memoKey(a, first));
        if (known != 0) return _fieldGot(st, base, known);
        _pushCall(st, a, first);
        return (false, 0);
    }

    /// The first field of the `Tup` that the frame at `base` reads compares
    /// as `o`. On `gt`, `Pat.fields` fails with the path `false :: π`.
    /// Otherwise the frame goes on with the second field and the path
    /// `true :: π`.
    function _fieldGot(State memory st, uint256 base, uint256 o) private pure returns (bool, uint256) {
        uint256[] memory f = st.calls.items;
        uint256 n = f[base + 3];
        if (o == GT) return _fieldsFailed(st, base, _childNode(st, n, 0));
        f[base + 5] = _then(f[base + 5], o);
        f[base + 3] = _childNode(st, n, 1);
        f[base + 4] = FormCodec.child(st.g, f[base + 4], 1);
        return (false, 0);
    }

    /// `Pat.fields` of the frame at `base` failed with the path `bad`. Then
    /// `Pat.cmp` gives `gt` when its pattern is a hole, and otherwise `lt`
    /// when `Pat.visit g j bad b (true :: π) x` is true and `gt` when it is
    /// false.
    function _fieldsFailed(State memory st, uint256 base, uint256 bad) private pure returns (bool, uint256) {
        uint256[] memory f = st.calls.items;
        uint256 n = f[base];
        if (!_isPair(st, n)) return _finish(st, base, GT);
        f[base + 2] = VISIT;
        f[base + 3] = bad;
        f[base + 4] = _childNode(st, n, 1);
        return (false, 0);
    }

    /// One step of `Pat.visit` (lines 1347 to 1353) in the frame at `base`.
    /// When `has` is true, `r` is the result of the `Pat.cmp` call that the
    /// frame waits for: the whole argument against the path `false :: ρ`.
    ///
    /// `Pat.visit` goes down the right spine of the pattern. It is true at
    /// the first node `ρ` whose path `false :: ρ` is not `bad` and against
    /// which the whole argument is not `gt`; it is false at a hole.
    function _stepVisit(State memory st, uint256 base, bool has, uint256 r) private pure returns (bool, uint256) {
        if (!has) return _visitNode(st, base);
        if (r != GT) return _finish(st, base, LT);
        uint256[] memory f = st.calls.items;
        f[base + 4] = _childNode(st, f[base + 4], 1);
        return (false, 0);
    }

    /// `Pat.visit` of the frame at `base` at its current node `ρ`: false at a
    /// hole; the next node when `false :: ρ` is `bad`; otherwise the
    /// comparison of the whole argument against `false :: ρ`.
    function _visitNode(State memory st, uint256 base) private pure returns (bool, uint256) {
        uint256[] memory f = st.calls.items;
        uint256 m = f[base + 4];
        if (!_isPair(st, m)) return _finish(st, base, GT);
        uint256 a = _childNode(st, m, 0);
        if (a == f[base + 3]) {
            f[base + 4] = _childNode(st, m, 1);
            return (false, 0);
        }
        uint256 x = f[base + 1];
        uint256 known = _memoGet(st.memo, _memoKey(a, x));
        // A known result is handled at the next step, as if a frame had
        // given it.
        if (known != 0) return (true, known);
        _pushCall(st, a, x);
        return (false, 0);
    }

    // ---------------------------------------------------------------------
    // The memo table
    // ---------------------------------------------------------------------

    /// The key of the `Pat.cmp` result for the node `n` and the term at
    /// offset `x`. Node numbers and offsets are indexes of arrays in memory,
    /// far below 2^128, and `n` is never 0, so the key is never 0.
    function _memoKey(uint256 n, uint256 x) private pure returns (uint256) {
        return (n << 128) | x;
    }

    function _newMemo(uint256 slots) private pure returns (Memo memory m) {
        m.keys = new uint256[](slots);
        m.vals = new uint256[](slots);
        m.used = new uint256[](slots);
    }

    /// The first slot for `key`.
    function _slot(uint256 key, uint256 mask) private pure returns (uint256 i) {
        assembly ("memory-safe") {
            mstore(0x00, key)
            i := and(keccak256(0x00, 0x20), mask)
        }
    }

    /// The value of `key`, or 0 when the table has none.
    function _memoGet(Memo memory m, uint256 key) private pure returns (uint256) {
        uint256 mask = m.keys.length - 1;
        uint256 i = _slot(key, mask);
        // At most half of the slots are in use, so the loop reaches an empty
        // slot.
        for (;;) {
            uint256 k = m.keys[i];
            if (k == key) return m.vals[i];
            if (k == 0) return 0;
            i = (i + 1) & mask;
        }
    }

    /// Sets the value of `key`, which the table does not have.
    function _memoPut(Memo memory m, uint256 key, uint256 val) private pure {
        if ((m.count + 1) * 2 > m.keys.length) _memoGrow(m);
        _insert(m, key, val);
    }

    function _insert(Memo memory m, uint256 key, uint256 val) private pure {
        uint256 mask = m.keys.length - 1;
        uint256 i = _slot(key, mask);
        while (m.keys[i] != 0) {
            if (m.keys[i] == key) {
                m.vals[i] = val;
                return;
            }
            i = (i + 1) & mask;
        }
        m.keys[i] = key;
        m.vals[i] = val;
        m.used[m.count] = i;
        m.count += 1;
    }

    /// Moves the entries to a table with twice as many slots.
    function _memoGrow(Memo memory m) private pure {
        Memo memory old = Memo(m.keys, m.vals, m.used, m.count);
        uint256 slots = m.keys.length * 2;
        m.keys = new uint256[](slots);
        m.vals = new uint256[](slots);
        m.used = new uint256[](slots);
        m.count = 0;
        for (uint256 e = 0; e < old.count; ++e) {
            uint256 i = old.used[e];
            _insert(m, old.keys[i], old.vals[i]);
        }
    }

    /// Removes every entry. Reads only the slots in use.
    function _clearMemo(Memo memory m) private pure {
        for (uint256 e = 0; e < m.count; ++e) {
            m.keys[m.used[e]] = 0;
        }
        m.count = 0;
    }

    // ---------------------------------------------------------------------
    // The table of hits
    // ---------------------------------------------------------------------

    function _newHits(uint256 slots) private pure returns (Hits memory t) {
        t.nodes = new uint256[](slots);
        t.labels = new uint256[](slots);
        t.counts = new uint256[](slots);
        t.used = new uint256[](slots);
    }

    /// The first slot for the pair of node `n` and label hash `label`.
    function _hitSlot(uint256 n, uint256 label, uint256 mask) private pure returns (uint256 i) {
        assembly ("memory-safe") {
            mstore(0x00, n)
            mstore(0x20, label)
            i := and(keccak256(0x00, 0x40), mask)
        }
    }

    /// The slot of the pair of node `n` and label hash `label`, or the empty
    /// slot where it goes when the table does not have it.
    function _hitFind(Hits memory t, uint256 n, uint256 label) private pure returns (uint256 i) {
        uint256 mask = t.nodes.length - 1;
        i = _hitSlot(n, label, mask);
        // At most half of the slots are in use, so the loop reaches an empty
        // slot.
        for (;;) {
            uint256 m = t.nodes[i];
            if (m == 0 || (m == n && t.labels[i] == label)) return i;
            i = (i + 1) & mask;
        }
    }

    /// The number of hits of the pair of node `n` and label hash `label`.
    function _hitCount(Hits memory t, uint256 n, uint256 label) private pure returns (uint256) {
        return t.counts[_hitFind(t, n, label)];
    }

    /// Adds 1 to the number of hits of the pair when `add` is true, and
    /// takes 1 away when it is false. A hit is taken away only after it was
    /// added, so the table has the pair then.
    function _addHit(Hits memory t, uint256 n, uint256 label, bool add) private pure {
        uint256 i = _hitFind(t, n, label);
        if (!add) {
            t.counts[i] -= 1;
            return;
        }
        if (t.nodes[i] == 0) {
            if ((t.count + 1) * 2 > t.nodes.length) {
                _growHits(t);
                i = _hitFind(t, n, label);
            }
            t.nodes[i] = n;
            t.labels[i] = label;
            t.used[t.count] = i;
            t.count += 1;
        }
        t.counts[i] += 1;
    }

    /// Moves the pairs to a table with twice as many slots.
    function _growHits(Hits memory t) private pure {
        Hits memory old = Hits(t.nodes, t.labels, t.counts, t.used, t.count);
        uint256 slots = old.nodes.length * 2;
        t.nodes = new uint256[](slots);
        t.labels = new uint256[](slots);
        t.counts = new uint256[](slots);
        t.used = new uint256[](slots);
        t.count = 0;
        for (uint256 e = 0; e < old.count; ++e) {
            uint256 j = old.used[e];
            uint256 i = _hitFind(t, old.nodes[j], old.labels[j]);
            t.nodes[i] = old.nodes[j];
            t.labels[i] = old.labels[j];
            t.counts[i] = old.counts[j];
            t.used[t.count] = i;
            t.count += 1;
        }
    }

    /// Removes every pair. Reads only the slots in use.
    function _clearHits(Hits memory t) private pure {
        for (uint256 e = 0; e < t.count; ++e) {
            uint256 i = t.used[e];
            t.nodes[i] = 0;
            t.counts[i] = 0;
        }
        t.count = 0;
    }
}
