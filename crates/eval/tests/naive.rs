//! The machine against the naive reading of `Eval`, on every case whose
//! input terms are small enough to make.
//!
//! Each step of the machine is quiet or one `Eval` step (MACHINE.md,
//! section 12.2), so on the same run the machine's active steps are the
//! naive evaluator's `Eval` steps, and the two give the same status and
//! result.

mod common;

use common::fixtures;
use eval::naive;
use form::hex;

#[test]
fn the_machine_and_the_naive_evaluator_agree() {
    let fx = fixtures();
    let bk = naive::book(&fx.store);
    let mut compared = 0u64;
    let mut wrong: Vec<String> = Vec::new();
    for c in &fx.cases {
        let Some(argument) = c.small_argument() else { continue };
        let key = fx.key(&c.entry);
        let t = naive::initial_term(&key, argument, &fx.labels, &c.parts);
        let (last, eval_steps) = naive::eval(&bk, &t);
        let (status, result) = naive::answer(&last);
        let mut m = fx.machine(c);
        let (ms, mr, steps) = m.run_to_end();
        assert!(m.active_steps() <= steps);
        if (ms, mr) != (status, result) || m.active_steps() != eval_steps {
            wrong.push(format!(
                "{}: machine {} 0x{} with {} active steps; naive {} 0x{} in {} Eval steps",
                c.name,
                ms,
                hex(&mr),
                m.active_steps(),
                status,
                hex(&result),
                eval_steps
            ));
        }
        compared += 1;
    }
    println!("NAIVE {} disagreements of {} cases", wrong.len(), compared);
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// `naive::run` gives the same answer as the steps above, on one case.
#[test]
fn naive_run_in_one_call() {
    let fx = fixtures();
    let c = fx.cases.iter().find(|c| c.name == "parity-3").expect("the case parity-3");
    let r = naive::run(&fx.store, &fx.key(&c.entry), 0, &fx.labels, &c.parts);
    let mut m = fx.machine(c);
    let (status, result, _) = m.run_to_end();
    assert_eq!((r.status, r.result, r.steps), (status, result, m.active_steps()));
}
