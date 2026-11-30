//! The fixtures against the kernel: the machine against the kernel's lazy
//! evaluator `Term.wnf`, and the type check of the books.

mod common;

use bendtt_check::{check_book, parse_book};
use common::{Kernel, fixtures};
use eval::compare::{WnfTally, wnf_answer};
use eval::naive;
use form::{Group, TypeFail, decode, encode_text, typecheck_form};

/// The machine and `Term.wnf` agree on each case marked `same`, differ on
/// each case marked `differ`, and `Term.wnf` stops at `FUEL` on each case
/// marked `fuel`: the forms that loop under `Term.wnf` and end Stuck on the
/// machine. A case stopped at `FUEL` is not compared, and the count says
/// so. The two cases marked `fuel` each run `Term.wnf` for its whole
/// budget, so this test is slow.
#[test]
fn the_machine_and_term_wnf() {
    let fx = fixtures();
    let bk = naive::book(&fx.store);
    let mut tally = WnfTally::default();
    for c in &fx.cases {
        let Some(argument) = c.small_argument() else { continue };
        let t = naive::initial_term(&fx.key(&c.entry), argument, &fx.labels, &c.parts);
        let answer = wnf_answer(&bk, &t);
        let (status, result, _) = fx.machine(c).run_to_end();
        let got = tally.add(status, result, answer);
        let want = match c.kernel {
            Kernel::Same => Some(true),
            Kernel::Differ => Some(false),
            Kernel::Fuel => None,
            Kernel::Skip => unreachable!("a skipped case has no small argument"),
        };
        assert_eq!(got, want, "{}: Term.wnf gives {:?}, the machine {}", c.name, answer, status);
        if c.kernel == Kernel::Fuel {
            assert_eq!(status, eval::Status::Stuck, "{}", c.name);
        }
    }
    println!("{tally}");
}

fn groups_of(text: &str, entry: &str) -> (Vec<Group>, form::Key) {
    let form = encode_text(text.as_bytes(), entry).unwrap_or_else(|e| panic!("{entry}: {e}"));
    let groups = form.groups.iter().map(|g| decode(&g.bytes).expect("an encoded group decodes")).collect();
    (groups, form.entry)
}

/// The books of `lib.bendtt` and `typed.bendtt` pass Bend's check, and so
/// does the stored form of each entry. Each entry of `untyped/` fails
/// Bend's check, and the type check of its stored form fails at the
/// entry's own group.
#[test]
fn the_type_check_of_the_fixtures() {
    let typed = format!("{}\n{}", common::LIB, common::TYPED);
    let book = parse_book(typed.as_bytes()).expect("the typed books parse");
    assert_eq!(check_book(&book), Ok(()));
    for entry in common::TYPED_ENTRIES {
        let (groups, _) = groups_of(&typed, entry);
        assert_eq!(typecheck_form(&groups), Ok(()), "{entry}");
    }
    for (entry, text) in common::UNTYPED {
        let full = format!("{}\n{}", common::LIB, text);
        let book = parse_book(full.as_bytes()).expect("the book parses");
        assert!(check_book(&book).is_err(), "{entry} passes Bend's check");
        let (groups, key) = groups_of(&full, entry);
        match typecheck_form(&groups) {
            Err((i, TypeFail::Kernel { .. })) => {
                assert!(groups[i].keys().contains(&key), "{entry}: the check fails at a group that is not the entry's");
            }
            other => panic!("{entry}: {other:?}"),
        }
    }
}
