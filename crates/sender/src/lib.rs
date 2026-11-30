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
pub mod tx;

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
