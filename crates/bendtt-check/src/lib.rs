//! A plain Rust port of the BendTT kernel checker of Bend 2.0.39.
//!
//! The source is `bend2/bendtt.lean` at Bend commit
//! `a3efe8a3801f423827424227172eed9802c5e6cb` (tag `v2.0.39`), SHA-256
//! `d7268ff461de974bd4cd875d9766c71c62ee6b2e6411b9bab84839870db68a80`
//! with LF line endings. Only lines 67 to 1483 run (the file's first
//! section, THEORY); the port follows them.
//!
//! # How the port follows the Lean text
//!
//! - One Rust function for each Lean definition, named in snake case
//!   (`Term.subk` is [`subst::term_subk`]), with the Lean arguments in the
//!   Lean order and the match arms in the Lean order (Lean matching is
//!   first-match). Line numbers of `bendtt.lean` are given at each one.
//! - Every function that can recurse or allocate takes a [`meter::Meter`]
//!   as its first argument, and returns a `Result`. The meter counts the
//!   depth of recursion and the allocations of a run, as measurements. It
//!   sets no limit: the checker refuses a book only where the Lean kernel
//!   does, and Bend's own step budget, `FUEL`, is the one bound
//!   ([`fuel::FUEL`]).
//! - A Lean function that only walks a list (its recursion depth is the
//!   length of a list, not the nesting of a term) is written as a loop.
//!   The loop does the same steps in the same order, so it gives the same
//!   answer and the same error at the same point; it only keeps a long list
//!   (many definitions, many arguments, a long comment) from using stack.
//!   Each such function says so where it is defined.
//! - A call a function makes to itself in tail position is the next round
//!   of a loop, not a nested call, because the Lean binary compiles it to
//!   a jump (`FACTS.md`, fact 6). That covers `Term.wnf`, `Term.run`,
//!   `Term.qge` and `Term.fits`; a chain of such steps can be FUEL long.
//!   It also covers `Term.check`, `Term.uses`, `Term.live`, `Term.tree`
//!   and `Pat.visit` (fact 7), where the port also skips the right side of
//!   a `&&` or `||` whenever the binary does.
//! - `Term.sub` is not ported: the compiled kernel runs `Term.subk s 0`
//!   in its place, by the `@[csimp]` theorem `sub_subz` (bendtt.lean:441).
//!   [`subst::term_sub`] is therefore `term_subk(s, 0, t)`.
//! - Natural numbers are `u64`, the same in the 32-bit and 64-bit builds.
//!   The name table is a `BTreeMap`. Term children are reference counted.
//! - No speed changes: no sharing, caching or shortcuts that the Lean text
//!   does not have.
//!
//! The recursive functions use the native stack, as the Lean binary does.
//! The `bendtt-rs` binary runs the checker on a thread with the Lean
//! binary's own stack size ([`fuel::NATIVE_STACK_BYTES`]); a program that
//! calls the library on very deep terms gives it a thread with a stack of
//! that size too.
//!
//! The parser's byte rules come from Lean 4.34.0 as recorded, with their
//! sources, in `FACTS.md` beside this crate.

#![cfg_attr(not(feature = "std"), no_std)]
#![allow(clippy::module_inception)]

extern crate alloc;

pub mod env;
pub mod equal;
pub mod eval;
pub mod fuel;
pub mod list;
pub mod live;
pub mod meter;
pub mod parse;
pub mod quan;
pub mod ren;
pub mod run;
pub mod show;
pub mod subst;
pub mod types;
pub mod typing;
pub mod validate;

pub use meter::{Lim, Meter, lim};
pub use run::{ParseError, check_book, parse_book, run_main};
pub use types::{Book, Def, Fail, Quan, Res, Term, Tm};
