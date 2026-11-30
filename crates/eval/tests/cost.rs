//! What a step costs does not depend on the input (MACHINE.md, sections 7
//! and 9): the step count of a run whose argument goes through binders of
//! quantity 2 does not depend on the argument, and the work of the largest
//! step does not depend on the argument or on the number of parts.

mod common;

use common::{Fixtures, fixtures};
use eval::input::part_of_labels;
use eval::{Machine, Part, Status, U256, evaluate};
use form::keccak256;

/// `Keep` passes its argument through three binders of quantity 2. Each
/// data check reads one flag, so the run takes 22 steps for 0, for every
/// power of two up to 2^255, and for 2^256 − 1.
#[test]
fn a_large_argument_at_quantity_2_costs_what_a_small_one_does() {
    let fx = fixtures();
    let key = fx.key("Keep");
    let mut arguments: Vec<U256> = (0..256u32).map(|k| U256::pow2(k).expect("k below 256")).collect();
    arguments.push(U256::ZERO);
    arguments.push(U256::MAX);
    for a in arguments {
        let r = evaluate(&fx.store, key, a, fx.labels.hashes(), vec![]).expect("Keep is stored");
        assert_eq!(r, (Status::Value, keccak256(b"True"), 22), "argument {a}");
    }
}

/// The largest numbers of values and of environment cells that one step of
/// a run makes, and the run's step count. Also checks that no step pushes
/// more than two frames (MACHINE.md, section 9).
fn largest_step(fx: &Fixtures, entry: &str, argument: U256, parts: Vec<Part>) -> (usize, usize, u64) {
    let mut m = Machine::begin(&fx.store, fx.key(entry), argument, fx.labels.hashes(), parts).expect("stored");
    let (mut values, mut cells) = (0usize, 0usize);
    let mut before = m.made();
    while m.step(1) == 1 {
        let now = m.made();
        values = values.max(now.values - before.values);
        cells = cells.max(now.cells - before.cells);
        assert!(now.frames <= before.frames + 2, "{entry}: a step pushes at most two frames");
        before = now;
    }
    (values, cells, m.steps())
}

#[test]
fn the_largest_step_does_not_depend_on_the_input() {
    let fx = fixtures();
    let part = part_of_labels(b"Red", b"Green", b"Blue");

    // Head opens the first cell of the list. Its run and its largest step
    // are the same for 1 part and for 10,000 parts.
    let small = largest_step(&fx, "Head", U256::ZERO, vec![part]);
    let large = largest_step(&fx, "Head", U256::MAX, vec![part; 10_000]);
    assert_eq!(small, large);
    // The expansion of a lazy list cell makes the most: 10 pairs, one lazy
    // list and the 10 labels in them (MACHINE.md, section 9).
    assert_eq!(small.0, 21);
    assert!(small.1 <= 1, "a step adds at most one environment cell");

    // IsZero opens the number one level.
    let one = largest_step(&fx, "IsZero", U256::from_u128(1), vec![]);
    let top = largest_step(&fx, "IsZero", U256::MAX, vec![]);
    assert_eq!(one, top);

    // Parity walks the whole list: its step count grows with the number of
    // parts, and its largest step does not.
    let p6 = largest_step(&fx, "Parity", U256::ZERO, vec![part; 6]);
    let p500 = largest_step(&fx, "Parity", U256::ZERO, vec![part; 500]);
    assert_eq!((p6.0, p6.1), (p500.0, p500.1));
    assert!(p500.2 > p6.2);
    println!("Parity: {} steps for 6 parts, {} steps for 500 parts", p6.2, p500.2);
}
