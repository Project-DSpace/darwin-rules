//! The step sender: the library behind the binary `rules`.
//!
//! - [`abi`]: the ABI fragments of `STEPS.md`.
//! - [`config`]: the configuration `ConfigV3`, its encoding, its file and
//!   the address of its instance.
//! - [`parts`]: the parts list, its hash chain and the parts file.
//! - [`labels`]: the label maps and the short-name rule.
//! - [`forms`]: forms from files and from a form store.
//! - [`chain`]: one JSON-RPC node.
//! - [`instance`]: an instance's state, the reference run and the next
//!   step that is due.
//! - [`pools`]: parent pools and their forward windows.
//! - [`tally`]: a copy of the tally judge (`STEPS.md` section 13): how
//!   the sender finds and checks it, its parts, its presented list, the
//!   route of its run, the size of its read calls, the parents of its
//!   settling call and its payments.
//! - [`tx`]: simulate, then send.
//! - [`key`]: the key file.
//!
//! No function sends a transaction unless its caller asks for it, and the
//! node's URL is always given by the caller.

pub mod abi;
pub mod chain;
pub mod config;
pub mod forms;
pub mod instance;
pub mod key;
pub mod labels;
#[cfg(test)]
pub(crate) mod mock;
pub mod parts;
pub mod pools;
pub mod tally;
pub mod tx;

/// The count `n` and its noun, for a line that a command prints: `one` when
/// `n` is 1, and `many` for any other count.
pub fn counted(n: impl std::fmt::Display, one: &str, many: &str) -> String {
    let n = n.to_string();
    let noun = if n == "1" { one } else { many };
    format!("{n} {noun}")
}

/// The same after "the" or "the last", where a count of 1 is not printed:
/// `one` alone when `n` is 1 ("the last step"), and the count and `many` for
/// any other count ("the last 2 steps").
pub fn counted_after_the(n: impl std::fmt::Display, one: &str, many: &str) -> String {
    let n = n.to_string();
    if n == "1" { one.to_string() } else { format!("{n} {many}") }
}

/// Runs `work` on a thread with the stack that Bend gives its kernel, on
/// 64-bit targets: the type check calls the kernel's functions, which
/// recurse as deep as the terms are. The store's checks need no large
/// stack; running them here changes nothing.
#[cfg(target_pointer_width = "64")]
pub fn with_kernel_stack<T: Send + 'static>(work: impl FnOnce() -> T + Send + 'static) -> anyhow::Result<T> {
    std::thread::Builder::new()
        .stack_size(bendtt_check::fuel::NATIVE_STACK_BYTES)
        .spawn(work)
        .map_err(|e| anyhow::anyhow!("starting the kernel's thread: {e}"))?
        .join()
        .map_err(|_| anyhow::anyhow!("the kernel's thread stopped with a panic"))
}

/// On other targets, runs `work` on the current thread.
#[cfg(not(target_pointer_width = "64"))]
pub fn with_kernel_stack<T: Send + 'static>(work: impl FnOnce() -> T + Send + 'static) -> anyhow::Result<T> {
    Ok(work())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_count_of_1_has_the_singular_noun() {
        let parts = |n: u64| counted(n, "part", "parts");
        assert_eq!([parts(0), parts(1), parts(2), parts(11)], ["0 parts", "1 part", "2 parts", "11 parts"]);
        assert_eq!(counted(alloy::primitives::U256::from(1u8), "entry", "entries"), "1 entry");
        let last = |n: u64| format!("the last {}", counted_after_the(n, "step", "steps"));
        assert_eq!(
            [last(0), last(1), last(2), last(11)],
            ["the last 0 steps", "the last step", "the last 2 steps", "the last 11 steps"]
        );
    }
}
