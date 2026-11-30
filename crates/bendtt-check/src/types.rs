//! Types (bendtt.lean:67-150).

use alloc::collections::BTreeMap;
use alloc::rc::Rc;
use alloc::string::String;
use alloc::vec::Vec;
use core::convert::Infallible;
use core::fmt;
use core::mem;

use crate::list::List;
use crate::meter::{Lim, Meter};

/// A name: a definition's name, a label, a bound name in the parser.
/// Lean's `String`, shared.
pub type Name = Rc<str>;

/// `Quan` (bendtt.lean:70-72).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Quan {
    Q0,
    Q1,
    Q2,
}

/// A shared term: a child of a [`Term`].
pub type Tm = Rc<Term>;

/// `Term` (bendtt.lean:74-94): the 19 constructors in the Lean order.
///
/// The Lean `deriving DecidableEq` is [`term_eq`], which counts depth.
/// There is no Rust `PartialEq` on `Term`, so that no comparison can
/// recurse without the count.
#[derive(Clone)]
pub enum Term {
    /// `Var (i : Nat)`
    Var(u64),
    /// `Ref (k : String)`
    Ref(Name),
    /// `Ann (x T : Term)`
    Ann(Tm, Tm),
    /// `Let (q : Quan) (v f : Term)`
    Let(Quan, Tm, Tm),
    /// `Typ (q : Term)`
    Typ(Tm),
    /// `Min (a b : Term)`
    Min(Tm, Tm),
    /// `All (q : Quan) (A B : Term)`
    All(Quan, Tm, Tm),
    /// `Lam (q : Quan) (f : Term)`
    Lam(Quan, Tm),
    /// `App (q : Quan) (f x : Term)`
    App(Quan, Tm, Tm),
    /// `Sig (q : Quan) (A B : Term)`
    Sig(Quan, Tm, Tm),
    /// `Tup (q : Quan) (a b : Term)`
    Tup(Quan, Tm, Tm),
    /// `Prj (h : Term)`
    Prj(Tm),
    /// `Enu (ks : List String)`, in list order
    Enu(Rc<[Name]>),
    /// `Lab (k : String)`
    Lab(Name),
    /// `Mat (k : String) (h m : Term)`
    Mat(Name, Tm, Tm),
    /// `Efq`
    Efq,
    /// `Eql (a b T : Term)`
    Eql(Tm, Tm, Tm),
    /// `Rfl`
    Rfl,
    /// `Rwt (e P f : Term)`
    Rwt(Tm, Tm, Tm),
}

impl fmt::Debug for Term {
    /// Only the constructor: a term may be too deep to print by recursion.
    /// Use `show::term_show` to print one.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let k = match self {
            Term::Var(i) => return write!(f, "Var({i})"),
            Term::Ref(k) => return write!(f, "Ref({k})"),
            Term::Ann(..) => "Ann",
            Term::Let(..) => "Let",
            Term::Typ(..) => "Typ",
            Term::Min(..) => "Min",
            Term::All(..) => "All",
            Term::Lam(..) => "Lam",
            Term::App(..) => "App",
            Term::Sig(..) => "Sig",
            Term::Tup(..) => "Tup",
            Term::Prj(..) => "Prj",
            Term::Enu(..) => "Enu",
            Term::Lab(k) => return write!(f, "Lab({k})"),
            Term::Mat(..) => "Mat",
            Term::Efq => "Efq",
            Term::Eql(..) => "Eql",
            Term::Rfl => "Rfl",
            Term::Rwt(..) => "Rwt",
        };
        write!(f, "{k}(..)")
    }
}

/// Lean's derived `DecidableEq` on `Term` (bendtt.lean:94): the same
/// constructor and equal fields, compared left to right. It counts depth.
pub fn term_eq(m: &mut Meter, a: &Term, b: &Term) -> Lim<bool> {
    use Term::*;
    m.enter()?;
    let out = match (a, b) {
        (Var(i), Var(j)) => i == j,
        (Ref(k), Ref(l)) => k == l,
        (Ann(x, t), Ann(y, u)) => term_eq(m, x, y)? && term_eq(m, t, u)?,
        (Let(q, v, f), Let(r, w, g)) => q == r && term_eq(m, v, w)? && term_eq(m, f, g)?,
        (Typ(q), Typ(r)) => term_eq(m, q, r)?,
        (Min(a1, b1), Min(a2, b2)) => term_eq(m, a1, a2)? && term_eq(m, b1, b2)?,
        (All(q, a1, b1), All(r, a2, b2)) => q == r && term_eq(m, a1, a2)? && term_eq(m, b1, b2)?,
        (Lam(q, f), Lam(r, g)) => q == r && term_eq(m, f, g)?,
        (App(q, f, x), App(r, g, y)) => q == r && term_eq(m, f, g)? && term_eq(m, x, y)?,
        (Sig(q, a1, b1), Sig(r, a2, b2)) => q == r && term_eq(m, a1, a2)? && term_eq(m, b1, b2)?,
        (Tup(q, a1, b1), Tup(r, a2, b2)) => q == r && term_eq(m, a1, a2)? && term_eq(m, b1, b2)?,
        (Prj(h), Prj(g)) => term_eq(m, h, g)?,
        (Enu(ks), Enu(ls)) => ks[..] == ls[..],
        (Lab(k), Lab(l)) => k == l,
        (Mat(k, h1, m1), Mat(l, h2, m2)) => k == l && term_eq(m, h1, h2)? && term_eq(m, m1, m2)?,
        (Efq, Efq) => true,
        (Eql(a1, b1, t1), Eql(a2, b2, t2)) => term_eq(m, a1, a2)? && term_eq(m, b1, b2)? && term_eq(m, t1, t2)?,
        (Rfl, Rfl) => true,
        (Rwt(e1, p1, f1), Rwt(e2, p2, f2)) => term_eq(m, e1, e2)? && term_eq(m, p1, p2)? && term_eq(m, f1, f2)?,
        _ => false,
    };
    m.leave();
    Ok(out)
}

// Dropping a term is iterative, so a deep term cannot exhaust the stack
// when it is freed: Rust's own drop would recurse once per level, with no
// depth count. A child that only this term holds is moved to a work list
// and a shared leaf is left in its place. Freeing changes no answer.

fn is_leaf(t: &Term) -> bool {
    matches!(t, Term::Var(_) | Term::Ref(_) | Term::Enu(_) | Term::Lab(_) | Term::Efq | Term::Rfl)
}

fn each_child(t: &mut Term, f: &mut dyn FnMut(&mut Tm)) {
    use Term::*;
    match t {
        Ann(a, b)
        | Min(a, b)
        | Let(_, a, b)
        | All(_, a, b)
        | App(_, a, b)
        | Sig(_, a, b)
        | Tup(_, a, b)
        | Mat(_, a, b) => {
            f(a);
            f(b);
        }
        Typ(a) | Lam(_, a) | Prj(a) => f(a),
        Eql(a, b, c) | Rwt(a, b, c) => {
            f(a);
            f(b);
            f(c);
        }
        Var(_) | Ref(_) | Enu(_) | Lab(_) | Efq | Rfl => {}
    }
}

fn detach(t: &mut Term, work: &mut Vec<Term>, hole: &mut Option<Tm>) {
    each_child(t, &mut |c: &mut Tm| {
        if !is_leaf(c) && Rc::strong_count(c) == 1 && Rc::weak_count(c) == 0 {
            let h = hole.get_or_insert_with(|| Rc::new(Term::Efq)).clone();
            let old = mem::replace(c, h);
            if let Ok(inner) = Rc::try_unwrap(old) {
                work.push(inner);
            }
        }
    });
}

impl Drop for Term {
    fn drop(&mut self) {
        let mut work: Vec<Term> = Vec::new();
        let mut hole: Option<Tm> = None;
        detach(self, &mut work, &mut hole);
        while let Some(mut t) = work.pop() {
            detach(&mut t, &mut work, &mut hole);
            // `t` is freed here; its children are shared leaves by now, so
            // its own drop does not recurse.
        }
    }
}

/// `Def` (bendtt.lean:100-105): name `k`, type `T` (here `ty`), body `v`,
/// opaque flag `o`.
#[derive(Clone, Debug)]
pub struct Def {
    pub k: Name,
    pub ty: Tm,
    pub v: Tm,
    pub o: bool,
}

/// `Book` (bendtt.lean:114-117): the definitions in file order, and `lib`,
/// their table from name to (index, definition), in which a name's first
/// copy wins. Lean's `ok : lib = Book.table 0 defs` is a proof, not data:
/// the only way to make a `Book` is `env::book_of`, which keeps it true.
#[derive(Clone, Debug)]
pub struct Book {
    pub defs: Vec<Def>,
    pub lib: BTreeMap<Name, (u64, Def)>,
}

/// `Ctx` (bendtt.lean:120): innermost first, each variable's type and let
/// value.
pub type Ctx = List<(Tm, Option<Tm>)>;

/// `Env` (bendtt.lean:123): innermost first, the values a case tree's λs
/// bound.
pub type Env = List<Tm>;

/// `Arg` (bendtt.lean:126): one spine argument and its quantity.
pub type Arg = (Quan, Tm);

/// `Step` (bendtt.lean:129): a term, its environment and spine.
pub type Step = (Tm, Env, List<Arg>);

/// `Ren := Nat → Nat` (bendtt.lean:131). Lean passes functions; the port
/// names the four renamings the kernel builds, and `ren::ren_apply` applies
/// one. `Nat.succ` (`Succ`), `(· + d)` (`Add`), `Ren.pick v` (`Pick`) and
/// `Ren.up r` (`Up`).
#[derive(Clone, Copy, Debug)]
pub enum Ren<'a> {
    Succ,
    Add(u64),
    Pick(u64),
    Up(&'a Ren<'a>),
}

/// `Subst := Nat → Term` (bendtt.lean:133). The kernel builds four
/// substitutions: `Subst.one v`, `Subst.tup q`, `Env.sub e` and `Ctx.sub c`
/// (`Subst.up` is used only by `Term.sub`, which the compiled kernel does
/// not run; `Subst.lift` is applied inside `Term.subk`).
/// `subst::subst_apply` applies one.
#[derive(Clone)]
pub enum Subst {
    One(Tm),
    Tup(Quan),
    Env(Env),
    Ctx(Ctx),
}

/// How a run of the checker fails: a kernel message (Lean's
/// `Except String`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Fail {
    Msg(String),
}

/// A [`Lim`] never fails, so its error converts to no [`Fail`]. This lets
/// `?` pass a `Lim` on inside a function that returns a [`Res`].
impl From<Infallible> for Fail {
    fn from(never: Infallible) -> Fail {
        match never {}
    }
}

/// `Res := Except String` (bendtt.lean:135).
pub type Res<T> = Result<T, Fail>;

/// `Tag := Option (Nat × List Bool)` (bendtt.lean:139).
pub type Tag = Option<(u64, List<bool>)>;

/// `Guard` (bendtt.lean:143-148). `self` is a Rust keyword, so the def's
/// own index is `self_`. `cols` is only appended to, indexed and measured,
/// so it is a shared vector; `tags` and `hits` are lists.
#[derive(Clone)]
pub struct Guard<'a> {
    pub book: &'a Book,
    pub self_: u64,
    pub cols: Rc<Vec<bool>>,
    pub tags: List<Tag>,
    pub hits: List<((u64, List<bool>), Name)>,
}

/// `Parse := ReaderT ByteArray (StateT Nat (Except String))`
/// (bendtt.lean:150): the bytes, the position, and the meter. The parser's
/// functions take it as `&mut Parse` and fail with [`Fail`].
pub struct Parse<'a, 'm> {
    pub b: &'a [u8],
    pub i: usize,
    pub m: &'m mut Meter,
}
