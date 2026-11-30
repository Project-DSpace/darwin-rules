//! The reference evaluator of `MACHINE.md`: the environment machine that
//! runs a stored definition on an input, one step at a time.
//!
//! - [`machine::Machine`]: the machine of `MACHINE.md`, sections 4 to 10.
//!   Its steps are the steps of the document, so for the same run it gives
//!   the same status, result and step count as any other program that
//!   follows the document, for example the evaluator contract.
//! - [`input`]: the inputs of a run (section 2), the 256-bit argument, and
//!   the two lazy values with their expansions (sections 4.2 and 7).
//! - [`naive`]: a direct reading of the relation `Eval` of `bendtt.lean`
//!   (lines 1677 to 1702) on kernel terms. It is slow and is used in tests,
//!   as a second opinion on the machine.
//! - [`compare`]: the kernel's lazy evaluator `Term.wnf` on the same run,
//!   with Bend's step budget `FUEL`, to compare with the machine.
//!
//! The machine sets no limit on the number of steps, on the size of the
//! argument or on the number of parts. It keeps its values, environment
//! cells and frames in vectors and walks with loops, never with recursion,
//! so a long run or a deep value does not use the native stack.

pub mod compare;
pub mod input;
pub mod machine;
pub mod naive;

pub use input::{Inputs, Lazy, Part, RunLabels, Shape, U256};
pub use machine::{BeginError, Machine, Status, evaluate};
