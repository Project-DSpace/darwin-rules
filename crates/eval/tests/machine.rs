//! The machine on the cases of `fixtures/eval/cases.txt`: status, result
//! and step count; a run in many calls; the start of a run.

mod common;

use common::fixtures;
use eval::{BeginError, Machine, Status, U256, evaluate};
use form::{Stored, hex};

/// Each case gives the status, the result and the step count that
/// `cases.txt` gives, which were found by hand from MACHINE.md.
#[test]
fn every_case_gives_its_status_result_and_steps() {
    let fx = fixtures();
    let mut wrong: Vec<String> = Vec::new();
    for c in &fx.cases {
        let (status, result, steps) = fx.machine(c).run_to_end();
        println!("{} {} {} steps", c.name, status, steps);
        let ok = status == c.status && result == c.result && c.steps.is_none_or(|s| s == steps);
        if !ok {
            wrong.push(format!(
                "{}: {} 0x{} in {} steps; expected {} 0x{} in {:?} steps",
                c.name,
                status,
                hex(&result),
                steps,
                c.status,
                hex(&c.result),
                c.steps
            ));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// A run in calls of 1, 2, 3, 7 or 1,000 steps does the same steps as a
/// run in one call (MACHINE.md, section 10): each call does exactly the
/// smaller of its limit and the steps left, a finished run does no step,
/// and `evaluate` gives the same answer.
#[test]
fn a_run_in_many_calls_does_the_same_steps() {
    let fx = fixtures();
    for c in &fx.cases {
        let (status, result, steps) = fx.machine(c).run_to_end();
        for chunk in [1u64, 2, 3, 7, 1000] {
            let mut m = fx.machine(c);
            assert_eq!(m.step(0), 0);
            assert_eq!(m.steps(), 0);
            let mut total: u64 = 0;
            loop {
                assert_eq!(m.status(), Status::Running, "{}", c.name);
                assert_eq!(m.result(), [0; 32], "{}", c.name);
                let done = m.step(chunk);
                total += done;
                assert_eq!(m.steps(), total, "{}", c.name);
                if m.is_done() {
                    assert!((1..=chunk).contains(&done), "{}", c.name);
                    break;
                }
                assert_eq!(done, chunk, "{}: a call that does not finish the run does all its steps", c.name);
            }
            assert_eq!(m.step(chunk), 0, "{}: a finished run does no step", c.name);
            assert_eq!((m.status(), m.result(), m.steps()), (status, result, steps), "{}", c.name);
        }
        let one_call = evaluate(&fx.store, fx.key(&c.entry), c.argument, fx.labels.hashes(), c.part_hashes());
        assert_eq!(one_call, Ok((status, result, steps)), "{}", c.name);
    }
}

/// A key that the store does not hold starts no run (MACHINE.md,
/// section 3).
#[test]
fn an_unknown_entry_key_starts_no_run() {
    let fx = fixtures();
    let key = [0x11u8; 32];
    let r = Machine::begin(&fx.store, key, U256::ZERO, fx.labels.hashes(), vec![]);
    assert_eq!(r.err(), Some(BeginError::UnknownKey(key)));
    let empty = Stored::new();
    let r = evaluate(&empty, fx.key("Const"), U256::ZERO, fx.labels.hashes(), vec![]);
    assert_eq!(r, Err(BeginError::UnknownKey(fx.key("Const"))));
}

/// The codes of the statuses are those of the contract's `RunStatus`.
#[test]
fn status_codes() {
    let fx = fixtures();
    for c in &fx.cases {
        let mut m = fx.machine(c);
        assert_eq!(m.status().code(), 2);
        let (status, _, _) = m.run_to_end();
        assert_eq!(status.code(), if c.status == Status::Value { 3 } else { 4 });
    }
}

/// The worked examples of MACHINE.md, section 11, step by step: the run
/// is Running with a zero result until its last step.
#[test]
fn the_worked_examples() {
    let fx = fixtures();
    let labels = fx.labels.hashes();
    // Example 11.1: 13 steps for every argument and every list of parts.
    for (argument, parts) in [(U256::ZERO, 0usize), (U256::MAX, 0), (U256::from_u128(3), 5)] {
        let part = eval::input::part_of_labels(b"Red", b"Green", b"Blue");
        let mut m = Machine::begin(&fx.store, fx.key("Const"), argument, labels, vec![part; parts]).unwrap();
        assert_eq!(m.step(12), 12);
        assert_eq!(m.status(), Status::Running);
        assert_eq!(m.step(5), 1);
        assert_eq!(m.status(), Status::Value);
        assert_eq!(m.result(), form::keccak256(b"True"));
        assert_eq!(m.steps(), 13);
    }
    // Example 11.2, with no parts: 15 steps.
    let r = evaluate(&fx.store, fx.key("Empty"), U256::from_u128(4), labels, vec![]).unwrap();
    assert_eq!(r, (Status::Value, form::keccak256(b"True"), 15));
    // Example 11.3: 9 steps; Value zero for 0, Stuck for 1 or more.
    let r = evaluate(&fx.store, fx.key("Arg"), U256::ZERO, labels, vec![]).unwrap();
    assert_eq!(r, (Status::Value, form::keccak256(b"Zero"), 9));
    let r = evaluate(&fx.store, fx.key("Arg"), U256::from_u128(1), labels, vec![]).unwrap();
    assert_eq!(r, (Status::Stuck, [0; 32], 9));
}

/// The run labels decide the expansions: with other labels for zero and
/// successor, a run that returns the argument gives the other label.
#[test]
fn the_run_labels_are_inputs() {
    let fx = fixtures();
    let mut labels = fx.labels.hashes();
    labels.zero = form::keccak256(b"Nat.Zero");
    let r = evaluate(&fx.store, fx.key("Arg"), U256::ZERO, labels, vec![]).unwrap();
    assert_eq!(r, (Status::Value, form::keccak256(b"Nat.Zero"), 9));
    // IsZero matches the label Zero, which is no longer the zero of the run.
    let r = evaluate(&fx.store, fx.key("IsZero"), U256::ZERO, labels, vec![]).unwrap();
    assert_eq!(r.0, Status::Stuck);
}
