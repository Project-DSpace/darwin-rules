//! The kernel's lazy evaluator on a run, to compare with the machine.
//!
//! `Term.wnf` (bendtt.lean:857-959) is the evaluator of Bend's type check.
//! It is lazy, it makes no data check, and it stops after Bend's step
//! budget `FUEL` (bendtt.lean:157). The machine follows `Eval`, not
//! `Term.wnf` (`MACHINE.md`, section 12.5), so the two agree on forms that
//! pass Bend's type check, and can differ on other forms: the machine can
//! evaluate an argument that `Term.wnf` never uses, and only the machine
//! makes the data check.
//!
//! [`wnf_answer`] reduces the term where a run starts to its weak head
//! normal form; when that is a pair `Tup Q1 a b`, it reduces `a` and `b`
//! too, each with a fresh `FUEL`, as Bend's `Ctx.wnf` starts each reduction
//! with a fresh `FUEL`. A reduction that uses all of its `FUEL` gives
//! [`WnfAnswer::OutOfFuel`]: such a case is not compared, and
//! [`WnfTally`] counts it apart.

use std::fmt;

use bendtt_check::eval::term_wnf;
use bendtt_check::fuel::FUEL;
use bendtt_check::list::List;
use bendtt_check::meter::{Meter, lim};
use bendtt_check::types::{Book, Quan, Term, Tm};
use form::{Key, keccak256};

use crate::machine::Status;
use crate::naive::label_bytes;

/// What the kernel's evaluator gives on a run.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WnfAnswer {
    /// The term reduces to `Tup Q1 (Lab k) (Lab "()")`; the label hash of
    /// `k`.
    Value(Key),
    /// The term reduces to anything else.
    Other,
    /// A reduction used all of its `FUEL`.
    OutOfFuel,
}

/// `Term.wnf` with a fresh `FUEL` on a closed term. `None` when it uses all
/// of its fuel.
fn wnf(book: &Book, t: &Tm) -> Option<Tm> {
    let (w, left) = lim(term_wnf(&mut Meter::new(), book, true, FUEL, t, &List::nil()));
    if left > 0 { Some(w) } else { None }
}

/// The kernel's answer on the closed term `t`, for example the term where a
/// run starts ([`crate::naive::initial_term`]) in the book of the store
/// ([`crate::naive::book`]).
pub fn wnf_answer(book: &Book, t: &Tm) -> WnfAnswer {
    let Some(w) = wnf(book, t) else { return WnfAnswer::OutOfFuel };
    let Term::Tup(Quan::Q1, a, b) = &*w else { return WnfAnswer::Other };
    let Some(wa) = wnf(book, a) else { return WnfAnswer::OutOfFuel };
    let Term::Lab(k) = &*wa else { return WnfAnswer::Other };
    let Some(wb) = wnf(book, b) else { return WnfAnswer::OutOfFuel };
    match &*wb {
        Term::Lab(u) if &**u == "()" => WnfAnswer::Value(keccak256(&label_bytes(k))),
        _ => WnfAnswer::Other,
    }
}

/// Whether the machine's status and result agree with the kernel's answer:
/// Value with the same label hash, or Stuck against any other weak head.
/// `None` when the kernel ran out of fuel, so the case is not compared.
pub fn agrees(status: Status, result: Key, answer: WnfAnswer) -> Option<bool> {
    match answer {
        WnfAnswer::Value(h) => Some(status == Status::Value && result == h),
        WnfAnswer::Other => Some(status == Status::Stuck),
        WnfAnswer::OutOfFuel => None,
    }
}

/// The counts of a comparison of the machine with the kernel's evaluator
/// over many cases.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct WnfTally {
    /// The cases compared.
    pub compared: u64,
    /// The compared cases where the two do not agree.
    pub disagreements: u64,
    /// The cases not compared, because a reduction used all of its `FUEL`.
    pub not_compared: u64,
}

impl WnfTally {
    /// Counts one case and returns [`agrees`] for it.
    pub fn add(&mut self, status: Status, result: Key, answer: WnfAnswer) -> Option<bool> {
        let a = agrees(status, result, answer);
        match a {
            Some(same) => {
                self.compared += 1;
                if !same {
                    self.disagreements += 1;
                }
            }
            None => self.not_compared += 1,
        }
        a
    }
}

impl fmt::Display for WnfTally {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "WNF {} disagreements of {} compared cases; {} cases not compared (stopped at FUEL)",
            self.disagreements, self.compared, self.not_compared
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_tally_counts_each_kind() {
        let h = keccak256(b"A");
        let mut t = WnfTally::default();
        assert_eq!(t.add(Status::Value, h, WnfAnswer::Value(h)), Some(true));
        assert_eq!(t.add(Status::Stuck, [0; 32], WnfAnswer::Other), Some(true));
        assert_eq!(t.add(Status::Stuck, [0; 32], WnfAnswer::Value(h)), Some(false));
        assert_eq!(t.add(Status::Value, keccak256(b"B"), WnfAnswer::Value(h)), Some(false));
        assert_eq!(t.add(Status::Value, h, WnfAnswer::Other), Some(false));
        assert_eq!(t.add(Status::Stuck, [0; 32], WnfAnswer::OutOfFuel), None);
        assert_eq!(t, WnfTally { compared: 5, disagreements: 3, not_compared: 1 });
        assert_eq!(t.to_string(), "WNF 3 disagreements of 5 compared cases; 1 cases not compared (stopped at FUEL)");
    }
}
