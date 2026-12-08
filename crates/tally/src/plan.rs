//! The call plan of a copy: how many read calls, their size, and the
//! two thresholds of the gas table that the call plan gives (`STEPS.md` section
//! 13.10, "The thresholds that a tool sets", and section 13.12, "The size of
//! a read call").
//!
//! The call plan reads six figures of the gas table: `readPart`,
//! `classWordTouched`, `classWordFirst`, `readCall`, `step` and `stepCall`,
//! and the sizes of the largest calls that fitted at a measurement, when the
//! caller has them ([`MeasuredCalls`]). It gives the thresholds
//! `readCallMinParts` and `stepCallMinSteps` that a tool writes into the gas
//! table of the copy that it makes. It refuses no figure and no gas limit.
//!
//! It also gives the size of the first step call (section 13.11): `w_max`,
//! a word count that the answer table cannot pass ([`answer_words_max`]),
//! and `F_1`, the gas for which the step fund pays a first step call
//! ([`first_step_gas`]).

use eval::U256;

use crate::args::GasTable;
use crate::decl::{Mode, RuleSet};
use crate::present::{digits, limbs_u256};

/// The call plan of a copy.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FeePlan {
    /// `c_r`: the number of read calls. 1 for an empty list: the one read
    /// call with the tail 0 that freezes the tally. `n` when `L` is 0 and
    /// `n` is 1 or more: each read call reads one part.
    pub read_calls: u64,
    /// The parts of the largest read call: `ceil(n / c_r)`. The read calls
    /// have near-equal sizes: the first `n mod c_r` calls read `ceil(n /
    /// c_r)` parts, and the others `floor(n / c_r)` ([`FeePlan::chunks`]).
    pub parts_per_call: u64,
    /// `floor(n / c_r)`: the threshold `readCallMinParts`.
    pub read_call_min_parts: u64,
    /// `L_s` of [`steps_max`]: the most steps that one step call holds.
    /// `2^64 − 1` when it has no bound.
    pub steps_per_call_max: u64,
    /// `floor(L_s / 2)`: the threshold `stepCallMinSteps`. When it is 0, the
    /// total that the step fund pays grows with the number of step calls,
    /// and a tool that sets it states that.
    pub step_call_min_steps: u64,
}

/// The sizes of the largest calls that fitted under the gas limit of a
/// transaction, from the figures measured on the rule set of a copy. Each
/// is `None` when the measured figures that the caller has do not give it,
/// or when the caller has no measured figures.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct MeasuredCalls {
    /// The number of parts of the largest read call that fitted under the
    /// gas limit of a transaction at the measurement (`STEPS.md` section
    /// 13.12, "The size of a read call").
    pub read_parts: Option<u64>,
    /// The number of steps of the largest step call that fitted at every
    /// measured place of a run of the rule set (`STEPS.md` section 13.10,
    /// "The thresholds that a tool sets").
    pub steps: Option<u64>,
}

/// The number of storage words of counters of a rule set:
/// `ceil(K × Q × V / 4)`, four 64-bit counters to a word (`STEPS.md` section
/// 13.10).
pub fn class_words(kinds: u32, qualifiers: u32, verdicts: u32) -> u128 {
    (u128::from(kinds) * u128::from(qualifiers) * u128::from(verdicts)).div_ceil(4)
}

/// `readCall + class_words × (classWordTouched + classWordFirst)`, the
/// fixed gas of a read call that changes each of its class words from 0,
/// when it is at most `gas_limit`; `None` when it is more (`STEPS.md`
/// section 13.10, "The thresholds that a tool sets", and section 13.12).
fn read_fixed_gas(class_words: u64, gas: &GasTable, gas_limit: u64) -> Option<u128> {
    let per_word = u128::from(gas.class_word_touched) + u128::from(gas.class_word_first);
    u128::from(class_words)
        .checked_mul(per_word)
        .and_then(|w| w.checked_add(u128::from(gas.read_call)))
        .filter(|&fixed| fixed <= u128::from(gas_limit))
}

/// Whether `readCall + class_words × (classWordTouched + classWordFirst)` is
/// more than `gas_limit` (`STEPS.md` section 13.12: the step sender then
/// writes a line to standard error and starts the search from `n`).
pub fn read_fixed_above_limit(class_words: u64, gas: &GasTable, gas_limit: u64) -> bool {
    read_fixed_gas(class_words, gas, gas_limit).is_none()
}

/// `L` of `STEPS.md` sections 13.10 and 13.12: the most parts that one read
/// call holds under `gas_limit` when it changes each of the rule set's class
/// words from 0.
///
/// - 0 when `readCall + class_words × (classWordTouched + classWordFirst)`
///   is more than `gas_limit`, whatever `readPart` is.
/// - Else `floor((gas_limit − readCall − class_words × (classWordTouched +
///   classWordFirst)) / readPart)`, or no bound (`2^64 − 1`) when `readPart`
///   is 0; with `measured_parts` (the parts of the largest read call that
///   fitted at the measurement), the smaller of that value and
///   `measured_parts`.
pub fn read_parts_max(class_words: u64, gas: &GasTable, gas_limit: u64, measured_parts: Option<u64>) -> u64 {
    let Some(fixed) = read_fixed_gas(class_words, gas, gas_limit) else { return 0 };
    let l = if gas.read_part == 0 {
        u64::MAX
    } else {
        // The room is at most gas_limit, so the quotient fits in a u64.
        ((u128::from(gas_limit) - fixed) / u128::from(gas.read_part)) as u64
    };
    measured_parts.map_or(l, |m| l.min(m))
}

/// `L_s` of `STEPS.md` section 13.10 ("The thresholds that a tool sets"):
/// the size of a step call in steps.
///
/// - 0 when `stepCall` is more than `gas_limit`.
/// - Else `floor((gas_limit − stepCall) / step)`, or no bound when `step` is
///   0.
/// - With `measured_steps` (the steps of the largest step call that fitted
///   at every measured place of a run), the smaller of that number and the
///   value above.
/// - With no bound and no measured number, `2^64 − 1`.
pub fn steps_max(gas: &GasTable, gas_limit: u64, measured_steps: Option<u64>) -> u64 {
    let l_s = match gas_limit.checked_sub(gas.step_call) {
        None => 0,
        Some(_) if gas.step == 0 => u64::MAX,
        Some(room) => room / gas.step,
    };
    measured_steps.map_or(l_s, |m| l_s.min(m))
}

impl FeePlan {
    /// The call plan of a copy of `n` parts whose rule set has `class_words`
    /// storage words of counters, for the gas table `gas`, the gas limit of
    /// one transaction `gas_limit` and the sizes of the measured calls
    /// `measured` (`STEPS.md` section 13.10, "The thresholds that a tool
    /// sets"):
    ///
    /// - `L` of [`read_parts_max`]; `c_r` read calls of near-equal sizes:
    ///   1 when `n` is 0; else `ceil(n / L)`, which is 1 when `L` has no
    ///   bound, and `n` when `L` is 0; `readCallMinParts = floor(n / c_r)`.
    /// - `L_s` of [`steps_max`]; `stepCallMinSteps = floor(L_s / 2)`.
    ///
    /// It refuses no value: the words give a value for each figure and each
    /// gas limit.
    pub fn new(n: u64, class_words: u64, gas: &GasTable, gas_limit: u64, measured: &MeasuredCalls) -> FeePlan {
        let l = read_parts_max(class_words, gas, gas_limit, measured.read_parts);
        let l_s = steps_max(gas, gas_limit, measured.steps);
        let read_calls = if n == 0 {
            1
        } else if l == 0 {
            n
        } else {
            n.div_ceil(l)
        };
        FeePlan {
            read_calls,
            parts_per_call: n.div_ceil(read_calls),
            read_call_min_parts: n / read_calls,
            steps_per_call_max: l_s,
            step_call_min_steps: l_s / 2,
        }
    }

    /// The parts of each read call of a list of `n` parts, in order: the
    /// first `n mod c_r` calls read `ceil(n / c_r)` parts and the others
    /// `floor(n / c_r)`. One call of 0 parts for an empty list.
    pub fn chunks(&self, n: u64) -> Vec<u64> {
        let c = self.read_calls.max(1);
        let (q, r) = (n / c, n % c);
        (0..c).map(|i| if i < r { q + 1 } else { q }).collect()
    }
}

/// What [`answer_words_max`] gives `w_max` for (`STEPS.md` section 13.11,
/// "The size of the first step call").
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WordsOf<'a> {
    /// A rule set, with no copy.
    RuleSet,
    /// A copy of the rule set with this argument, and the number of its
    /// parts `n` when the tool has the parts of the copy.
    Copy { argument: &'a U256, parts: Option<u64> },
}

/// `C_r = K' × Q' × R` (`STEPS.md` section 13.11): `R` is the number of
/// different verdict places `readingOf[o] − 1` of the outcomes `o` whose
/// `readingOf[o]` is not 0, and `K'` and `Q'` are the lengths of the kind
/// and qualifier lists after the projection (`FORMAT.md` section 17.2).
/// Every counted part belongs to one of these classes.
pub fn reading_classes(rs: &RuleSet) -> u128 {
    let mut places: Vec<u32> = rs.reading_of.iter().filter(|&&r| r != 0).map(|&r| r - 1).collect();
    places.sort_unstable();
    places.dedup();
    let (k, q, _) = rs.lengths();
    let k2 = if rs.keep_kind { k } else { k.min(1) };
    let q2 = if rs.keep_qualifier { q } else { q.min(1) };
    k2 as u128 * q2 as u128 * places.len() as u128
}

/// `w_max`, a word count that the answer table of a tally of the rule set
/// `rs`, or of a copy of it, cannot pass (`STEPS.md` section 13.11, "The
/// size of the first step call"), by mode:
///
/// - `Listed`: 0.
/// - `Capped`, `CappedByArgument` and `Sorted`: `C_r` for a rule set, and 0
///   in `Capped` with cap 0. For a copy of `n` parts, `min(C_r, n)`, and 0 in
///   `Capped` with cap 0 or `CappedByArgument` with argument 0. Without the
///   parts of the copy, 0 in `CappedByArgument` with argument 0, and else the
///   rule set's `w_max`.
/// - `BinaryCounts`: `ceil((128 + 33 × C_r) / 2)` for a rule set. For a copy
///   with argument `a` and `n` parts, `ceil((D(a) + C_p × (1 + D(n))) / 2)`
///   with `C_p = min(n, C_r)`. Without the parts of the copy, `ceil((D(a) +
///   33 × C_r) / 2)`. `D(x)` is the number of base-4 digits of `x`.
///
/// `C_r` is [`reading_classes`].
pub fn answer_words_max(rs: &RuleSet, of: WordsOf<'_>) -> u128 {
    let c_r = reading_classes(rs);
    match rs.mode {
        Mode::Listed => 0,
        Mode::Capped | Mode::CappedByArgument | Mode::Sorted => {
            if rs.mode == Mode::Capped && rs.cap == U256::ZERO {
                return 0;
            }
            match of {
                WordsOf::RuleSet => c_r,
                WordsOf::Copy { argument, parts } => {
                    if rs.mode == Mode::CappedByArgument && *argument == U256::ZERO {
                        return 0;
                    }
                    match parts {
                        Some(n) => c_r.min(u128::from(n)),
                        None => c_r,
                    }
                }
            }
        }
        Mode::BinaryCounts => match of {
            WordsOf::RuleSet => (128 + 33 * c_r).div_ceil(2),
            WordsOf::Copy { argument, parts } => {
                let d_a = digits(argument).len() as u128;
                match parts {
                    Some(n) => {
                        let c_p = c_r.min(u128::from(n));
                        let d_n = digits(&U256::from_u128(u128::from(n))).len() as u128;
                        (d_a + c_p * (1 + d_n)).div_ceil(2)
                    }
                    None => (d_a + 33 * c_r).div_ceil(2),
                }
            }
        },
    }
}

/// `a + b × 2^(64 × at)` on four 64-bit limbs, the least significant first.
/// The sums of [`first_step_gas`] are below 2^256.
fn add_at(a: &mut [u64; 4], at: usize, b: u128) {
    let mut carry = b;
    for limb in a[at..].iter_mut() {
        let s = u128::from(*limb) + (carry & u128::from(u64::MAX));
        *limb = s as u64;
        carry = (carry >> 64) + (s >> 64);
        if carry == 0 {
            break;
        }
    }
}

/// `F_1 = begin + answerWord × w + stepCall + memoCheckEntry × m'`
/// (`STEPS.md` section 13.10): the gas for which the step fund pays a first
/// step call that does not find a record in the memo, at the figures of the
/// gas table `gas`, with `w` words of the answer table and `m'`
/// (`checked_entries`) entries of the memo check. The value is exact: it is
/// below 2^193.
pub fn first_step_gas(gas: &GasTable, w: u128, checked_entries: u64) -> U256 {
    let mut f = [0u64; 4];
    add_at(&mut f, 0, u128::from(gas.begin));
    add_at(&mut f, 0, u128::from(gas.step_call));
    add_at(&mut f, 0, u128::from(gas.memo_check_entry) * u128::from(checked_entries));
    let aw = u128::from(gas.answer_word);
    add_at(&mut f, 0, aw * (w & u128::from(u64::MAX)));
    add_at(&mut f, 1, aw * (w >> 64));
    limbs_u256(&f)
}

/// `m'` of `STEPS.md` section 13.10: `m` when `m` is at most the gas table's
/// `memoCheckMaxEntries`, and 0 when it is not.
pub fn checked_entries(gas: &GasTable, m: &U256) -> u64 {
    if *m > U256::from_u128(u128::from(gas.memo_check_max_entries)) {
        return 0;
    }
    // m is at most a u64 here, so its low 8 bytes are m.
    let mut b = [0u8; 8];
    b.copy_from_slice(&m.0[24..]);
    u64::from_be_bytes(b)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Figures of the example of the reads and steps of one rule set: a part
    /// 23,192 gas, a read call's fixed gas 81,051, a step 2,572 gas and a
    /// step call's fixed gas 192,695, with class words of 0 gas.
    fn example() -> GasTable {
        GasTable { read_part: 23_192, read_call: 81_051, step: 2_572, step_call: 192_695, ..GasTable::default() }
    }

    /// No measured call sizes.
    const NONE: MeasuredCalls = MeasuredCalls { read_parts: None, steps: None };

    /// The read calls, the parts of the largest one and `readCallMinParts`
    /// of a plan.
    fn reads(p: &FeePlan) -> (u64, u64, u64) {
        (p.read_calls, p.parts_per_call, p.read_call_min_parts)
    }

    /// `L_s` and `stepCallMinSteps` of a plan.
    fn steps(p: &FeePlan) -> (u64, u64) {
        (p.steps_per_call_max, p.step_call_min_steps)
    }

    #[test]
    fn the_example_figures() {
        let g = example();
        assert_eq!(read_parts_max(2, &g, 32_000_000, None), 1_376);
        let p = FeePlan::new(1_377, 2, &g, 32_000_000, &NONE);
        assert_eq!(
            p,
            FeePlan {
                read_calls: 2,
                parts_per_call: 689,
                read_call_min_parts: 688,
                steps_per_call_max: 12_366,
                step_call_min_steps: 6_183
            }
        );
        assert_eq!(p.chunks(1_377), vec![689, 688]);
        let p = FeePlan::new(1_376, 2, &g, 32_000_000, &NONE);
        assert_eq!(reads(&p), (1, 1_376, 1_376));
    }

    #[test]
    fn class_words_count_four_counters_to_a_word() {
        assert_eq!(class_words(2, 1, 4), 2);
        assert_eq!(class_words(2, 1, 5), 3);
        assert_eq!(class_words(2, 5, 4), 10);
        assert_eq!(class_words(0, 1, 4), 0);
        assert_eq!(class_words(1, 1, 1), 1);
        assert_eq!(class_words(u32::MAX, u32::MAX, u32::MAX), (u128::from(u32::MAX).pow(3)).div_ceil(4));
    }

    #[test]
    fn class_words_take_room_from_the_reads() {
        let mut g = example();
        g.class_word_touched = 5_000;
        g.class_word_first = 20_000;
        // (32,000,000 − 81,051 − 10 × 25,000) / 23,192 = 1,365.
        assert_eq!(read_parts_max(10, &g, 32_000_000, None), 1_365);
        // 81,051 + 10 × 25,000 = 331,051 is more than 331,050: L is 0.
        assert!(read_fixed_above_limit(10, &g, 331_050));
        assert_eq!(read_parts_max(10, &g, 331_050, None), 0);
        // At 331,051 the fixed gas fits, and no part does: L is 0 too.
        assert!(!read_fixed_above_limit(10, &g, 331_051));
        assert_eq!(read_parts_max(10, &g, 331_051, None), 0);
    }

    #[test]
    fn an_empty_list_has_one_read_call_of_no_part() {
        let g = example();
        let p = FeePlan::new(0, 2, &g, 32_000_000, &NONE);
        assert_eq!(reads(&p), (1, 0, 0));
        assert_eq!(p.chunks(0), vec![0]);
        // Also when L is 0: c_r is 1 and readCallMinParts 0.
        let p = FeePlan::new(0, 2, &g, 81_050, &NONE);
        assert_eq!(reads(&p), (1, 0, 0));
        let big = GasTable { read_part: 40_000_000, ..example() };
        assert_eq!(reads(&FeePlan::new(0, 0, &big, 32_000_000, &NONE)), (1, 0, 0));
    }

    #[test]
    fn figures_of_no_gas_give_no_bound() {
        // readPart 0 and step 0: L and L_s have no bound.
        let free = GasTable { read_part: 0, step: 0, ..example() };
        assert_eq!(read_parts_max(2, &free, 32_000_000, None), u64::MAX);
        assert_eq!(steps_max(&free, 32_000_000, None), u64::MAX);
        // c_r is 1: 2,000,000 parts in one read call.
        let p = FeePlan::new(2_000_000, 2, &free, 32_000_000, &NONE);
        assert_eq!(reads(&p), (1, 2_000_000, 2_000_000));
        // No bound and no measured number: L_s is 2^64 − 1, and
        // stepCallMinSteps floor((2^64 − 1) / 2) = 2^63 − 1.
        assert_eq!(steps(&p), (u64::MAX, 9_223_372_036_854_775_807));
    }

    #[test]
    fn a_read_call_above_the_gas_limit_gives_l_0() {
        let g = example();
        // readCall 81,051 is more than 81,050: L is 0, and each read call
        // reads one part. stepCall 192,695 is more than 81,050: L_s is 0.
        assert!(read_fixed_above_limit(2, &g, 81_050));
        assert_eq!(read_parts_max(2, &g, 81_050, None), 0);
        let p = FeePlan::new(1, 2, &g, 81_050, &NONE);
        assert_eq!(
            p,
            FeePlan {
                read_calls: 1,
                parts_per_call: 1,
                read_call_min_parts: 1,
                steps_per_call_max: 0,
                step_call_min_steps: 0
            }
        );
        let p = FeePlan::new(5, 2, &g, 81_050, &NONE);
        assert_eq!(reads(&p), (5, 1, 1));
        assert_eq!(p.chunks(5), vec![1, 1, 1, 1, 1]);
        // L is 0 whatever readPart is: readPart 0 too.
        let free = GasTable { read_part: 0, ..example() };
        assert_eq!(read_parts_max(2, &free, 81_050, None), 0);
        assert_eq!(reads(&FeePlan::new(4, 2, &free, 81_050, &NONE)), (4, 1, 1));
        // Class words whose gas does not fit a u128 product: above any limit.
        let wide = GasTable { class_word_touched: u64::MAX, class_word_first: u64::MAX, ..example() };
        assert!(read_fixed_above_limit(u64::MAX, &wide, u64::MAX));
        assert_eq!(read_parts_max(u64::MAX, &wide, u64::MAX, None), 0);
    }

    #[test]
    fn room_for_the_fixed_gas_and_not_one_part_gives_l_0() {
        let g = example();
        // floor((100,000 − 81,051) / 23,192) = floor(18,949 / 23,192) = 0.
        assert!(!read_fixed_above_limit(0, &g, 100_000));
        assert_eq!(read_parts_max(0, &g, 100_000, None), 0);
        // n 3: c_r = n = 3, threshold 1.
        let p = FeePlan::new(3, 0, &g, 100_000, &NONE);
        assert_eq!(reads(&p), (3, 1, 1));
        // floor((32,000,000 − 81,051) / 40,000,000) = 0.
        let big = GasTable { read_part: 40_000_000, ..example() };
        assert_eq!(reads(&FeePlan::new(1, 0, &big, 32_000_000, &NONE)), (1, 1, 1));
    }

    #[test]
    fn a_step_call_above_the_gas_limit_or_of_no_step_gives_l_s_0() {
        let g = example();
        // stepCall 192,695 is more than 100,000: L_s is 0.
        assert_eq!(steps_max(&g, 100_000, None), 0);
        assert_eq!(steps(&FeePlan::new(1, 2, &g, 100_000, &NONE)), (0, 0));
        // stepCall above the limit comes before step 0: L_s is 0.
        let free = GasTable { step: 0, ..example() };
        assert_eq!(steps_max(&free, 100_000, None), 0);
        // floor((32,000,000 − 192,695) / 40,000,000) = 0.
        let slow = GasTable { step: 40_000_000, ..example() };
        assert_eq!(steps(&FeePlan::new(1, 0, &slow, 32_000_000, &NONE)), (0, 0));
        // floor(31,807,305 / 31,807,305) = 1: L_s 1 gives the threshold 0.
        let one = GasTable { step: 31_807_305, ..example() };
        assert_eq!(steps(&FeePlan::new(1, 0, &one, 32_000_000, &NONE)), (1, 0));
        // stepCall equal to the limit: room 0, L_s 0.
        assert_eq!(steps_max(&g, 192_695, None), 0);
    }

    #[test]
    fn the_measured_largest_step_call_bounds_l_s() {
        let g = example();
        // Below the formula 12,366: L_s 4,000, threshold 2,000.
        let m = MeasuredCalls { steps: Some(4_000), ..NONE };
        assert_eq!(steps(&FeePlan::new(1, 2, &g, 32_000_000, &m)), (4_000, 2_000));
        // Above the formula: L_s 12,366, threshold 6,183.
        let m = MeasuredCalls { steps: Some(20_000), ..NONE };
        assert_eq!(steps(&FeePlan::new(1, 2, &g, 32_000_000, &m)), (12_366, 6_183));
        // With step 0 (no bound): the measured number, 9,001, threshold 4,500.
        let free = GasTable { step: 0, ..example() };
        let m = MeasuredCalls { steps: Some(9_001), ..NONE };
        assert_eq!(steps(&FeePlan::new(1, 2, &free, 32_000_000, &m)), (9_001, 4_500));
        // With stepCall above the limit: 0, whatever the measured number.
        let m = MeasuredCalls { steps: Some(50), ..NONE };
        assert_eq!(steps(&FeePlan::new(1, 2, &g, 100_000, &m)), (0, 0));
        // A measured number of 0 steps: L_s 0.
        assert_eq!(steps_max(&g, 32_000_000, Some(0)), 0);
        // The measured step call does not change the reads.
        let m = MeasuredCalls { steps: Some(4_000), ..NONE };
        assert_eq!(reads(&FeePlan::new(1_377, 2, &g, 32_000_000, &m)), (2, 689, 688));
    }

    #[test]
    fn the_measured_largest_read_call_bounds_l() {
        let g = example();
        // L = min(1,376, 500) = 500; c_r = ceil(1,377 / 500) = 3;
        // ceil(1,377 / 3) = floor(1,377 / 3) = 459.
        let m = MeasuredCalls { read_parts: Some(500), ..NONE };
        assert_eq!(read_parts_max(2, &g, 32_000_000, Some(500)), 500);
        assert_eq!(reads(&FeePlan::new(1_377, 2, &g, 32_000_000, &m)), (3, 459, 459));
        // A measured number above the formula: L 1,376.
        assert_eq!(read_parts_max(2, &g, 32_000_000, Some(2_000)), 1_376);
        // With readPart 0 (no bound): L 700; c_r = ceil(2,000,000 / 700) =
        // 2,858; ceil(2,000,000 / 2,858) = 700 and floor = 699.
        let free = GasTable { read_part: 0, ..example() };
        let m = MeasuredCalls { read_parts: Some(700), ..NONE };
        assert_eq!(reads(&FeePlan::new(2_000_000, 2, &free, 32_000_000, &m)), (2_858, 700, 699));
        // The fixed gas above the limit: L 0, whatever the measured number.
        let m = MeasuredCalls { read_parts: Some(10), ..NONE };
        assert_eq!(read_parts_max(2, &g, 81_050, Some(10)), 0);
        assert_eq!(reads(&FeePlan::new(2, 2, &g, 81_050, &m)), (2, 1, 1));
    }

    /// A rule set of `K` kinds, `Q` qualifiers and `V` verdicts in the mode
    /// `mode`, with the readings `reading_of` and the cap `cap`.
    fn rule_set(mode: Mode, cap: u128, (k, q, v): (usize, usize, usize), reading_of: [u32; 4]) -> RuleSet {
        let h = |s: String| form::keccak256(s.as_bytes());
        RuleSet {
            mode,
            keep_kind: true,
            keep_qualifier: true,
            reading_of,
            lists: crate::decl::LabelLists {
                kinds: (0..k).map(|i| h(format!("K{i}"))).collect(),
                qualifiers: (0..q).map(|i| h(format!("Q{i}"))).collect(),
                verdicts: (0..v).map(|i| h(format!("V{i}"))).collect(),
            },
            maps: crate::decl::Maps::default(),
            evaluator: [0; 20],
            evaluator_code_hash: [0; 32],
            declaration: [0; 32],
            entry_key: [0; 32],
            counts_key: [0; 32],
            cap: U256::from_u128(cap),
            run_labels: eval::RunLabels { cell: [0; 32], end: [0; 32], record: [0; 32], zero: [0; 32], succ: [0; 32] },
        }
    }

    fn copy(argument: &U256, parts: Option<u64>) -> WordsOf<'_> {
        WordsOf::Copy { argument, parts }
    }

    /// The cases of `STEPS.md` section 13.11 on the rule set of the example
    /// of `FORMAT.md` section 17.3 (`K` 2, `Q` 1, `V` 4, 8 parts, with the
    /// verdict places 0, 1 and 3 read: `R` 3, `C_r` 6). The `w` of that
    /// example's lists (3 in the capped and sorted modes, 5 for the
    /// binary-count list of section 18.3) is at most each `w_max`.
    #[test]
    fn w_max_in_each_mode_of_section_13_11() {
        let readings = [0, 1, 2, 4];
        let (zero, two, six) = (U256::ZERO, U256::from_u128(2), U256::from_u128(6));
        let r = rule_set(Mode::Listed, 0, (2, 1, 4), readings);
        assert_eq!(reading_classes(&r), 6);
        assert_eq!(answer_words_max(&r, WordsOf::RuleSet), 0);
        assert_eq!(answer_words_max(&r, copy(&zero, Some(8))), 0);
        for mode in [Mode::Capped, Mode::CappedByArgument, Mode::Sorted] {
            let r = rule_set(mode, 1, (2, 1, 4), readings);
            assert_eq!(answer_words_max(&r, WordsOf::RuleSet), 6);
            assert_eq!(answer_words_max(&r, copy(&two, Some(8))), 6);
            assert_eq!(answer_words_max(&r, copy(&two, Some(2))), 2);
            assert_eq!(answer_words_max(&r, copy(&two, None)), 6);
            assert!(answer_words_max(&r, copy(&two, Some(8))) >= 3);
        }
        // Capped with cap 0, and CappedByArgument with argument 0.
        let r = rule_set(Mode::Capped, 0, (2, 1, 4), readings);
        assert_eq!(answer_words_max(&r, WordsOf::RuleSet), 0);
        assert_eq!(answer_words_max(&r, copy(&two, Some(8))), 0);
        assert_eq!(answer_words_max(&r, copy(&two, None)), 0);
        let r = rule_set(Mode::CappedByArgument, 0, (2, 1, 4), readings);
        assert_eq!(answer_words_max(&r, WordsOf::RuleSet), 6);
        assert_eq!(answer_words_max(&r, copy(&zero, Some(8))), 0);
        assert_eq!(answer_words_max(&r, copy(&zero, None)), 0);
        // BinaryCounts: ceil((128 + 33 × 6) / 2) = 163 for the rule set; for
        // the copy with argument 6 (2 digits) and 8 parts (2 digits), C_p =
        // 6 and ceil((2 + 6 × 3) / 2) = 10; without the parts, ceil((2 +
        // 198) / 2) = 100.
        let r = rule_set(Mode::BinaryCounts, 0, (2, 1, 4), readings);
        assert_eq!(answer_words_max(&r, WordsOf::RuleSet), 163);
        assert_eq!(answer_words_max(&r, copy(&six, Some(8))), 10);
        assert!(answer_words_max(&r, copy(&six, Some(8))) >= 5);
        assert_eq!(answer_words_max(&r, copy(&six, None)), 100);
    }

    /// Cases of this test's own: equal readings count one place, the
    /// projection, a copy of fewer parts than classes, and no reading.
    #[test]
    fn w_max_own_cases() {
        let (zero, three) = (U256::ZERO, U256::from_u128(3));
        // Two outcomes read at the place 0: R is 2. Without the kind kept, K'
        // is 1: C_r = 1 × 5 × 2 = 10.
        let mut r = rule_set(Mode::Listed, 0, (2, 5, 4), [1, 1, 3, 0]);
        r.keep_kind = false;
        assert_eq!(reading_classes(&r), 10);
        assert_eq!(answer_words_max(&r, copy(&three, Some(1_000))), 0);
        let mut r = rule_set(Mode::Capped, 7, (2, 5, 4), [1, 1, 3, 0]);
        r.keep_kind = false;
        assert_eq!(answer_words_max(&r, WordsOf::RuleSet), 10);
        assert_eq!(answer_words_max(&r, copy(&zero, Some(4))), 4);
        let mut r = rule_set(Mode::CappedByArgument, 0, (2, 5, 4), [1, 1, 3, 0]);
        r.keep_qualifier = false;
        assert_eq!(reading_classes(&r), 4);
        assert_eq!(answer_words_max(&r, copy(&three, Some(1_000))), 4);
        assert_eq!(answer_words_max(&r, copy(&three, Some(0))), 0);
        let r = rule_set(Mode::Sorted, 0, (3, 2, 4), [0, 4, 4, 4]);
        assert_eq!(answer_words_max(&r, WordsOf::RuleSet), 6);
        assert_eq!(answer_words_max(&r, copy(&zero, Some(u64::MAX))), 6);
        // BinaryCounts with 0 parts: no present class, ceil(D(a) / 2); with
        // 2^64 − 1 parts (32 digits) and C_r = 6: ceil((1 + 6 × 33) / 2) = 100.
        let r = rule_set(Mode::BinaryCounts, 0, (3, 2, 4), [0, 4, 4, 4]);
        assert_eq!(answer_words_max(&r, copy(&U256::MAX, Some(0))), 64);
        assert_eq!(answer_words_max(&r, copy(&zero, Some(u64::MAX))), 100);
        // No reading: no counted part, C_r = 0.
        let r = rule_set(Mode::BinaryCounts, 0, (3, 2, 4), [0; 4]);
        assert_eq!(answer_words_max(&r, WordsOf::RuleSet), 64);
        let r = rule_set(Mode::Sorted, 0, (3, 2, 4), [0; 4]);
        assert_eq!(answer_words_max(&r, WordsOf::RuleSet), 0);
    }

    /// `F_1` with the figures of the example of `STEPS.md` section 13.10:
    /// `begin` 361,000, `answerWord` 22,100, `memoCheckEntry` 0, `stepCall`
    /// 192,695 and `w` 3: 361,000 + 66,300 + 192,695 = 619,995.
    #[test]
    fn f1_of_the_example_and_its_width() {
        let mut g = GasTable { begin: 361_000, answer_word: 22_100, step_call: 192_695, ..GasTable::default() };
        assert_eq!(first_step_gas(&g, 3, 0), U256::from_u128(619_995));
        g.memo_check_entry = 1_000;
        assert_eq!(first_step_gas(&g, 3, 9), U256::from_u128(628_995));
        assert_eq!(first_step_gas(&g, 0, 0), U256::from_u128(553_695));
        // The largest figures: no wrap at 128 bits. (2^64 − 1) × (2^128 − 1)
        // + 2 × (2^64 − 1) + (2^64 − 1)^2.
        let big = GasTable {
            begin: u64::MAX,
            answer_word: u64::MAX,
            step_call: u64::MAX,
            memo_check_entry: u64::MAX,
            ..GasTable::default()
        };
        let f = first_step_gas(&big, u128::MAX, u64::MAX);
        // 2^192 − 2^128 − 2^64 + 1 + 2^65 − 2 + 2^128 − 2^65 + 1 = 2^192 − 2^64.
        let mut want = [0u8; 32];
        want[8..16].copy_from_slice(&[0xff; 8]);
        want[16..24].copy_from_slice(&[0xff; 8]);
        assert_eq!(f, U256(want));
    }

    #[test]
    fn checked_entries_of_m() {
        let g = GasTable { memo_check_max_entries: 9, ..GasTable::default() };
        assert_eq!(checked_entries(&g, &U256::from_u128(9)), 9);
        assert_eq!(checked_entries(&g, &U256::from_u128(0)), 0);
        assert_eq!(checked_entries(&g, &U256::from_u128(10)), 0);
        assert_eq!(checked_entries(&g, &U256::MAX), 0);
        let g = GasTable { memo_check_max_entries: u64::MAX, ..GasTable::default() };
        assert_eq!(checked_entries(&g, &U256::from_u128(u128::from(u64::MAX))), u64::MAX);
    }

    #[test]
    fn near_equal_chunks_and_the_bound_condition() {
        let g = example();
        for n in [1u64, 2, 1_375, 1_376, 1_377, 2_752, 2_753, 100_000, 1_892_000, 2_000_000] {
            let p = FeePlan::new(n, 2, &g, 32_000_000, &NONE);
            let c = p.chunks(n);
            assert_eq!(c.len() as u64, p.read_calls);
            assert_eq!(c.iter().sum::<u64>(), n);
            assert!(c.iter().all(|&x| x == p.read_call_min_parts || x == p.parts_per_call));
            assert!(p.parts_per_call <= 1_376);
            assert!(p.read_call_min_parts >= 1);
            // At most c_r + 1 read calls of q_r parts or more when n ≥ c_r².
            if u128::from(n) >= u128::from(p.read_calls).pow(2) {
                assert!((p.read_calls + 1) * p.read_call_min_parts > n);
            }
        }
    }
}
