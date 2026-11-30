//! `bendtt-rs <file.bendtt>`: the same command line as the Bend 2.0.39
//! kernel binary (`main`, bendtt.lean:1469-1482), on the Rust port.
//!
//! The standard output and exit code are those of [`run_main`] on the
//! file's bytes. On a 64-bit target the checker runs on a thread with the
//! Lean binary's own stack, 4 GiB (`LEAN_STACK_SIZE_KB=4194304`,
//! bendtt.lean:155-156), so a comparison with the Lean binary compares the
//! checking itself, and not the size of two stacks.
//!
//! Standard error is not part of that comparison. When the file cannot be
//! read, or is not valid UTF-8, this binary writes a line like the Lean
//! runtime's uncaught exception there (FACTS.md, facts 4 and 5), with
//! nothing on standard output and exit code 1.

use std::ffi::OsString;
use std::io::{ErrorKind, Write};
use std::process::exit;
use std::thread;

#[cfg(target_pointer_width = "64")]
use bendtt_check::fuel::NATIVE_STACK_BYTES;
use bendtt_check::parse::string_from_utf8;
use bendtt_check::run::USAGE;
use bendtt_check::run_main;

/// Starts the checker on its own thread, with the Lean binary's stack on a
/// 64-bit target and the platform's default stack on others.
fn spawn_checker(bytes: Vec<u8>) -> std::io::Result<thread::JoinHandle<(Vec<u8>, i32)>> {
    let b = thread::Builder::new().name(String::from("bendtt-check"));
    #[cfg(target_pointer_width = "64")]
    let b = b.stack_size(NATIVE_STACK_BYTES);
    b.spawn(move || run_main(&bytes))
}

fn main() {
    let args: Vec<OsString> = std::env::args_os().skip(1).collect();
    // `| _ => IO.println "usage: bendtt <file.bendtt>"; pure 2`
    if args.len() != 1 {
        println!("{USAGE}");
        exit(2);
    }
    let path = std::path::PathBuf::from(&args[0]);
    // `let s ← IO.FS.readFile path`
    let bytes = match std::fs::read(&path) {
        Ok(b) => b,
        Err(e) => {
            if e.kind() == ErrorKind::NotFound {
                eprintln!("uncaught exception: no such file or directory (error code: 2)\n  file: {}", path.display());
            } else {
                eprintln!("uncaught exception: {e}\n  file: {}", path.display());
            }
            exit(1);
        }
    };
    if string_from_utf8(&bytes).is_none() {
        eprintln!("uncaught exception: Tried to read file '{}' containing non UTF-8 data.", path.display());
        exit(1);
    }
    let (out, code) = match spawn_checker(bytes) {
        Ok(h) => match h.join() {
            Ok(r) => r,
            Err(_) => {
                eprintln!("bendtt-rs: the checker's thread stopped without an answer");
                exit(101);
            }
        },
        Err(e) => {
            eprintln!("bendtt-rs: cannot start the checker's thread: {e}");
            exit(101);
        }
    };
    let mut so = std::io::stdout().lock();
    if so.write_all(&out).and_then(|_| so.flush()).is_err() {
        exit(1);
    }
    exit(code);
}
