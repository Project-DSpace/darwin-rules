//! Main (bendtt.lean:1466-1482), and the crate's entry points.
//!
//! ```text
//! def main (args : List String) : IO UInt32 := do
//!   match args with
//!   | [path] =>
//!     let s ← IO.FS.readFile path
//!     match Book.parse s >>= Book.check with
//!     | .ok _ =>
//!       IO.println "ALL PROOFS CHECK"
//!       pure 0
//!     | .error e =>
//!       IO.println ("SOME PROOFS FAIL\n" ++ e)
//!       pure 1
//!   | _ =>
//!     IO.println "usage: bendtt <file.bendtt>"
//!     pure 2
//! ```
//!
//! [`run_main`] is `main` from the file's bytes on: reading the file is the
//! caller's (the `bendtt-rs` binary's). `IO.FS.readFile` refuses bytes that
//! are not valid UTF-8 with an uncaught exception: nothing on standard
//! output and exit code 1 (FACTS.md, fact 4); `run_main` gives the same.

use alloc::string::String;
use alloc::vec::Vec;

use crate::meter::Meter;
use crate::parse::{book_parse, string_from_utf8};
use crate::types::{Book, Fail, Res};
use crate::validate::book_check;

/// The line `main` prints when the book checks.
pub const ALL_PROOFS_CHECK: &str = "ALL PROOFS CHECK";
/// The first line `main` prints when it does not.
pub const SOME_PROOFS_FAIL: &str = "SOME PROOFS FAIL";
/// The usage line, printed with exit code 2 when the arguments are not one
/// path.
pub const USAGE: &str = "usage: bendtt <file.bendtt>";

/// Why [`parse_book`] gives no book.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ParseError {
    /// The bytes are not valid UTF-8: `IO.FS.readFile` refuses them before
    /// the parser runs.
    NotUtf8,
    /// The parser's message, as Lean prints it after `SOME PROOFS FAIL`.
    Msg(String),
}

/// `Book.parse` on the file's bytes, with the check of `IO.FS.readFile`
/// first, counting on the given meter.
pub fn parse_book_with(m: &mut Meter, input: &[u8]) -> Result<Book, ParseError> {
    if string_from_utf8(input).is_none() {
        return Err(ParseError::NotUtf8);
    }
    book_parse(m, input).map_err(|f| match f {
        Fail::Msg(e) => ParseError::Msg(e),
    })
}

/// `Book.parse` on the file's bytes, with a fresh meter.
pub fn parse_book(input: &[u8]) -> Result<Book, ParseError> {
    parse_book_with(&mut Meter::new(), input)
}

/// `Book.check`, counting on the given meter.
pub fn check_book_with(m: &mut Meter, book: &Book) -> Res<()> {
    book_check(m, book)
}

/// `Book.check` with a fresh meter, returning the Lean error text.
pub fn check_book(book: &Book) -> Result<(), String> {
    match check_book_with(&mut Meter::new(), book) {
        Ok(()) => Ok(()),
        Err(Fail::Msg(e)) => Err(e),
    }
}

/// The standard output and exit code of `main` on a file's bytes, counting
/// on the given meter: the parse and the check share one meter, because the
/// parsed book stays in memory while it is checked.
pub fn run_main_with(m: &mut Meter, input: &[u8]) -> (Vec<u8>, i32) {
    let r: Result<(), ParseError> = match parse_book_with(m, input) {
        Ok(bk) => match book_check(m, &bk) {
            Ok(()) => Ok(()),
            Err(Fail::Msg(e)) => Err(ParseError::Msg(e)),
        },
        Err(e) => Err(e),
    };
    let mut out: Vec<u8> = Vec::new();
    let code = match r {
        // `| .ok _ => IO.println "ALL PROOFS CHECK"; pure 0`
        Ok(()) => {
            out.extend_from_slice(ALL_PROOFS_CHECK.as_bytes());
            out.push(b'\n');
            0
        }
        // `| .error e => IO.println ("SOME PROOFS FAIL\n" ++ e); pure 1`
        Err(ParseError::Msg(e)) => {
            out.extend_from_slice(SOME_PROOFS_FAIL.as_bytes());
            out.push(b'\n');
            out.extend_from_slice(e.as_bytes());
            out.push(b'\n');
            1
        }
        // `IO.FS.readFile` throws: an uncaught exception, nothing on
        // standard output, exit code 1 (FACTS.md, fact 4).
        Err(ParseError::NotUtf8) => 1,
    };
    (out, code)
}

/// The exact standard output and exit code of the Lean kernel's `main` on
/// a file with these bytes (bendtt.lean:1469-1482). One fresh meter for the
/// run.
pub fn run_main(input: &[u8]) -> (Vec<u8>, i32) {
    run_main_with(&mut Meter::new(), input)
}
