//! The meter: two counts of one run of the checker, depth and allocation.
//!
//! The counts are measurements only. The checker has no depth limit and no
//! allocation limit: the meter never stops a run and never refuses a book.
//! A run uses as much stack and memory as the input requires, as the Lean
//! kernel does (it runs on a 4 GB stack, bendtt.lean:155-156).
//!
//! Every function of the port that can recurse or allocate takes the meter
//! as its first argument and returns a [`Lim`]. The error type of [`Lim`]
//! has no value, so a `Lim` is always `Ok`. The type stays so that each
//! function keeps the shape of its Lean definition, and so that a run can
//! report how deep it went and how much it made.
//!
//! # What the counts measure
//!
//! - Depth: every recursive function of the port calls [`Meter::enter`] on
//!   entry and [`Meter::leave`] before it returns a value. The count is the
//!   number of such calls in progress. No error is ever caught and resumed
//!   in the kernel (every `Except` failure goes to `main`), so a call that
//!   fails does not need to leave.
//! - Allocation: a count of units, never decreased. One unit is one node
//!   (a term node, a list cell, a map entry), or eight bytes of a string or
//!   array. The units are the same on every target.

use alloc::rc::Rc;
use core::convert::Infallible;

use crate::types::{Term, Tm};

/// The result of a function that the meter could stop. The meter never
/// stops one, so the error type has no value.
pub type Lim<T> = Result<T, Infallible>;

/// The value of a [`Lim`], which is always `Ok`.
#[inline]
pub fn lim<T>(r: Lim<T>) -> T {
    match r {
        Ok(v) => v,
        Err(never) => match never {},
    }
}

/// The units for an object of `bytes` bytes of payload: one for the object,
/// and one for each eight bytes, rounded up.
#[inline]
pub fn units_for_bytes(bytes: usize) -> u64 {
    1 + (bytes as u64).div_ceil(8)
}

/// The depth and allocation counts of one run of the checker.
#[derive(Debug, Default)]
pub struct Meter {
    depth: u64,
    peak: u64,
    alloc: u64,
}

impl Meter {
    /// A meter with every count at zero.
    pub fn new() -> Meter {
        Meter { depth: 0, peak: 0, alloc: 0 }
    }

    /// Enters one recursive call.
    #[inline]
    pub fn enter(&mut self) -> Lim<()> {
        self.depth += 1;
        if self.depth > self.peak {
            self.peak = self.depth;
        }
        Ok(())
    }

    /// Leaves one recursive call, on its way to returning a value.
    #[inline]
    pub fn leave(&mut self) {
        self.depth -= 1;
    }

    /// Counts `units` allocation units, before the allocation is made.
    #[inline]
    pub fn alloc(&mut self, units: u64) -> Lim<()> {
        self.alloc = self.alloc.saturating_add(units);
        Ok(())
    }

    /// Makes a term node, counting one unit.
    #[inline]
    pub fn mk(&mut self, t: Term) -> Lim<Tm> {
        self.alloc(1)?;
        Ok(Rc::new(t))
    }

    /// Recursive calls in progress now.
    pub fn depth(&self) -> u64 {
        self.depth
    }

    /// The most recursive calls that were in progress at once.
    pub fn peak_depth(&self) -> u64 {
        self.peak
    }

    /// Allocation units counted so far.
    pub fn allocated(&self) -> u64 {
        self.alloc
    }
}
