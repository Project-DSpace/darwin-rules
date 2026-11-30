//! Constants (bendtt.lean:152-157).

/// `FUEL` (bendtt.lean:157): the step budget of each wnf, conv and check.
/// "a native build at -O3 runs it within a 4 GB stack
/// (LEAN_STACK_SIZE_KB=4194304)" (bendtt.lean:155-156).
pub const FUEL: u64 = 400_000_000;

/// The Lean binary's stack, `LEAN_STACK_SIZE_KB=4194304` (bendtt.lean:156),
/// in bytes: the native runner gives the checker's thread this stack.
/// 64-bit targets only, since the value does not fit a 32-bit `usize`.
#[cfg(target_pointer_width = "64")]
pub const NATIVE_STACK_BYTES: usize = 4_194_304 * 1024;
