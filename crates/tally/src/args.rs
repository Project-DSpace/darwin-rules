//! The gas table, the argument bytes of a copy, its code and its address
//! (`STEPS.md` sections 13.5 and 13.10).

use std::fmt;

use eval::U256;
use form::{Key, keccak256};

use crate::Address;

/// The number of bytes of the argument bytes of a copy.
pub const ARGS_LEN: usize = 285;

/// The number of bytes of a copy's code: the 45 bytes of the proxy, then the
/// argument bytes.
pub const COPY_CODE_LEN: usize = 45 + ARGS_LEN;

/// The first 10 bytes of the EIP-1167 minimal proxy, before the 20 bytes of
/// the implementation.
pub const PROXY_HEAD: [u8; 10] = [0x36, 0x3d, 0x3d, 0x37, 0x3d, 0x3d, 0x3d, 0x36, 0x3d, 0x73];

/// The last 15 bytes of the EIP-1167 minimal proxy, after the 20 bytes of
/// the implementation.
pub const PROXY_TAIL: [u8; 15] =
    [0x5a, 0xf4, 0x3d, 0x82, 0x80, 0x3e, 0x90, 0x3d, 0x91, 0x60, 0x2b, 0x57, 0xfd, 0x5b, 0xf3];

/// The gas table of a copy: the 17 `uint64` fields of `STEPS.md` section
/// 13.10, in their order. Each is the gas that the step fund pays for one
/// unit, except the three counts `read_call_min_parts`,
/// `step_call_min_steps` and `memo_check_max_entries`. In a gas table set
/// from measured figures ("The step figures"), `begin` is the fixed gas of
/// the first step call with `begin` and `seal`, `step` the gas paid for one
/// step (0 when the rule set has no step figure), and `step_call` only the
/// L1 data gas of the calldata of a step call.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct GasTable {
    pub read_part: u64,
    pub class_word_touched: u64,
    pub class_word_first: u64,
    pub read_call: u64,
    pub read_call_min_parts: u64,
    pub evaluate_fixed: u64,
    pub evaluate_step: u64,
    pub memo_hit: u64,
    pub begin: u64,
    pub answer_word: u64,
    pub step: u64,
    pub step_call: u64,
    pub step_call_min_steps: u64,
    pub forward: u64,
    pub forward_in_call: u64,
    pub memo_check_entry: u64,
    pub memo_check_max_entries: u64,
}

impl GasTable {
    /// The names of the 17 fields, in their order, as the ABI names them.
    pub const NAMES: [&'static str; 17] = [
        "readPart",
        "classWordTouched",
        "classWordFirst",
        "readCall",
        "readCallMinParts",
        "evaluateFixed",
        "evaluateStep",
        "memoHit",
        "begin",
        "answerWord",
        "step",
        "stepCall",
        "stepCallMinSteps",
        "forward",
        "forwardInCall",
        "memoCheckEntry",
        "memoCheckMaxEntries",
    ];

    /// The 17 fields, in their order.
    pub fn fields(&self) -> [u64; 17] {
        [
            self.read_part,
            self.class_word_touched,
            self.class_word_first,
            self.read_call,
            self.read_call_min_parts,
            self.evaluate_fixed,
            self.evaluate_step,
            self.memo_hit,
            self.begin,
            self.answer_word,
            self.step,
            self.step_call,
            self.step_call_min_steps,
            self.forward,
            self.forward_in_call,
            self.memo_check_entry,
            self.memo_check_max_entries,
        ]
    }

    /// The gas table of 17 fields, in their order.
    pub fn from_fields(f: [u64; 17]) -> GasTable {
        GasTable {
            read_part: f[0],
            class_word_touched: f[1],
            class_word_first: f[2],
            read_call: f[3],
            read_call_min_parts: f[4],
            evaluate_fixed: f[5],
            evaluate_step: f[6],
            memo_hit: f[7],
            begin: f[8],
            answer_word: f[9],
            step: f[10],
            step_call: f[11],
            step_call_min_steps: f[12],
            forward: f[13],
            forward_in_call: f[14],
            memo_check_entry: f[15],
            memo_check_max_entries: f[16],
        }
    }

    /// The 136 bytes of the table: each field as 8 big-endian bytes.
    pub fn to_bytes(&self) -> [u8; 136] {
        let mut out = [0u8; 136];
        for (i, v) in self.fields().iter().enumerate() {
            out[8 * i..8 * i + 8].copy_from_slice(&v.to_be_bytes());
        }
        out
    }

    /// The table of 136 bytes. `None` for any other length.
    pub fn from_bytes(b: &[u8]) -> Option<GasTable> {
        if b.len() != 136 {
            return None;
        }
        let mut f = [0u64; 17];
        for (i, v) in f.iter_mut().enumerate() {
            let mut w = [0u8; 8];
            w.copy_from_slice(&b[8 * i..8 * i + 8]);
            *v = u64::from_be_bytes(w);
        }
        Some(GasTable::from_fields(f))
    }
}

/// The arguments of a copy (`ITallyJudge.Args`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Args {
    /// A rule set that the factory made.
    pub rule_set: Address,
    /// The `content` of every parent pool.
    pub content: Key,
    /// The parts head `h_0` of the parts list.
    pub parts_head: Key,
    /// The run's argument.
    pub argument: U256,
    /// The bytes of a pool id in a packed part, 1 to 32.
    pub id_width: u8,
    /// The token's smallest units paid for one gas, times 10^18.
    pub price_per_gas: U256,
    /// The gas table.
    pub gas: GasTable,
}

/// Why bytes are not the argument bytes of a copy.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ArgsError {
    /// The bytes are not 285 bytes long.
    Length(usize),
}

impl fmt::Display for ArgsError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ArgsError::Length(n) => write!(f, "the argument bytes of a copy have {ARGS_LEN} bytes, not {n}"),
        }
    }
}

impl std::error::Error for ArgsError {}

/// The 285 argument bytes, packed with no padding, big-endian: `ruleSet`
/// (20), `content`, `partsHead`, `argument` (32 each), `idWidth` (1),
/// `pricePerGas` (32), then the gas table (136) (`STEPS.md` section 13.5).
pub fn args_bytes(a: &Args) -> Vec<u8> {
    let mut out = Vec::with_capacity(ARGS_LEN);
    out.extend_from_slice(&a.rule_set);
    out.extend_from_slice(&a.content);
    out.extend_from_slice(&a.parts_head);
    out.extend_from_slice(&a.argument.0);
    out.push(a.id_width);
    out.extend_from_slice(&a.price_per_gas.0);
    out.extend_from_slice(&a.gas.to_bytes());
    out
}

impl Args {
    /// The arguments of 285 argument bytes: the inverse of [`args_bytes`].
    /// No field is checked: `idWidth` can be any byte here, as in the bytes
    /// that `addressOf` takes.
    pub fn decode(b: &[u8]) -> Result<Args, ArgsError> {
        if b.len() != ARGS_LEN {
            return Err(ArgsError::Length(b.len()));
        }
        let word = |at: usize| -> Key {
            let mut w = [0u8; 32];
            w.copy_from_slice(&b[at..at + 32]);
            w
        };
        let mut rule_set = [0u8; 20];
        rule_set.copy_from_slice(&b[..20]);
        Ok(Args {
            rule_set,
            content: word(20),
            parts_head: word(52),
            argument: U256(word(84)),
            id_width: b[116],
            price_per_gas: U256(word(117)),
            gas: GasTable::from_bytes(&b[149..285]).expect("136 bytes"),
        })
    }
}

/// `argsHash()`: keccak256 of the argument bytes.
pub fn args_hash(args: &[u8]) -> Key {
    keccak256(args)
}

/// The code of a copy: the EIP-1167 minimal proxy to `implementation`,
/// then the argument bytes (`STEPS.md` section 13.5).
pub fn copy_code(implementation: &Address, args: &[u8]) -> Vec<u8> {
    let mut code = Vec::with_capacity(45 + args.len());
    code.extend_from_slice(&PROXY_HEAD);
    code.extend_from_slice(implementation);
    code.extend_from_slice(&PROXY_TAIL);
    code.extend_from_slice(args);
    code
}

/// The init code of a copy: the loader of `FORMAT.md` section 12.4 for the
/// 330 bytes of a copy's code, then the code. The loader is the 14 bytes
/// `63 0000014a 80 600e 6000 39 6000 f3` of `STEPS.md` section 13.5 for any
/// argument bytes, as in the factory's `addressOf`; for 285 argument bytes
/// the init code has 344 bytes.
pub fn copy_init_code(implementation: &Address, args: &[u8]) -> Vec<u8> {
    let code = copy_code(implementation, args);
    let mut init = Vec::with_capacity(14 + code.len());
    init.extend_from_slice(&crate::loader(COPY_CODE_LEN).expect("330 is in the range of a u32"));
    init.extend_from_slice(&code);
    init
}

/// The address of the copy of the argument bytes `args` that the factory at
/// `factory` makes with the implementation `implementation`: CREATE2 with
/// salt 0 over the init code of [`copy_init_code`] (`STEPS.md` section
/// 13.5). This is the address that the factory's `addressOf(args)` gives
/// for any bytes (`STEPS.md` section 13.2): the factory makes a copy only
/// of 285 argument bytes, but `addressOf` does not refuse other lengths and
/// keeps the loader of 330 bytes for them.
pub fn copy_address(factory: &Address, implementation: &Address, args: &[u8]) -> Address {
    crate::create2(factory, &[0u8; 32], &copy_init_code(implementation, args))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample() -> Args {
        let mut f = [0u64; 17];
        for (i, v) in f.iter_mut().enumerate() {
            *v = 0x0102_0304_0506_0700 + i as u64;
        }
        Args {
            rule_set: [0x11; 20],
            content: [0x22; 32],
            parts_head: [0x33; 32],
            argument: U256::from_u128(6),
            id_width: 32,
            price_per_gas: U256::from_u128(1_500_000_000_000_000_000),
            gas: GasTable::from_fields(f),
        }
    }

    #[test]
    fn the_offsets_of_section_13_5() {
        let a = sample();
        let b = args_bytes(&a);
        assert_eq!(b.len(), ARGS_LEN);
        assert_eq!(b[..20], [0x11; 20]);
        assert_eq!(b[20..52], [0x22; 32]);
        assert_eq!(b[52..84], [0x33; 32]);
        assert_eq!(b[84..116], U256::from_u128(6).0);
        assert_eq!(b[116], 32);
        assert_eq!(b[117..149], U256::from_u128(1_500_000_000_000_000_000).0);
        assert_eq!(b[149..157], 0x0102_0304_0506_0700u64.to_be_bytes());
        assert_eq!(b[277..285], (0x0102_0304_0506_0700u64 + 16).to_be_bytes());
        assert_eq!(Args::decode(&b).unwrap(), a);
        assert_eq!(Args::decode(&b[1..]), Err(ArgsError::Length(284)));
        assert_eq!(GasTable::from_bytes(&a.gas.to_bytes()), Some(a.gas));
        assert_eq!(GasTable::NAMES.len(), 17);
    }

    #[test]
    fn the_code_and_the_address() {
        let a = sample();
        let b = args_bytes(&a);
        let imp = [0x44u8; 20];
        let code = copy_code(&imp, &b);
        assert_eq!(code.len(), COPY_CODE_LEN);
        assert_eq!(code[..10], PROXY_HEAD);
        assert_eq!(code[10..30], imp);
        assert_eq!(code[30..45], PROXY_TAIL);
        assert_eq!(code[45..], b[..]);
        let init = copy_init_code(&imp, &b);
        assert_eq!(init.len(), 344);
        assert_eq!(init[..14], [0x63, 0x00, 0x00, 0x01, 0x4a, 0x80, 0x60, 0x0e, 0x60, 0x00, 0x39, 0x60, 0x00, 0xf3]);
        let factory = [0x55u8; 20];
        let mut pre = vec![0xffu8];
        pre.extend_from_slice(&factory);
        pre.extend_from_slice(&[0u8; 32]);
        pre.extend_from_slice(&keccak256(&init));
        let h = keccak256(&pre);
        assert_eq!(copy_address(&factory, &imp, &b)[..], h[12..]);
        assert_eq!(args_hash(&b), keccak256(&b));
    }

    /// `addressOf` keeps the 330-byte loader for argument bytes of any
    /// length, so `copy_address` does the same.
    #[test]
    fn the_address_of_other_lengths_keeps_the_loader_of_330() {
        let imp = [0x44u8; 20];
        let factory = [0x55u8; 20];
        let prefix = [0x63, 0x00, 0x00, 0x01, 0x4a, 0x80, 0x60, 0x0e, 0x60, 0x00, 0x39, 0x60, 0x00, 0xf3];
        for n in [0usize, 1, 284, 286, 400] {
            let b = vec![0x5au8; n];
            let init = copy_init_code(&imp, &b);
            assert_eq!(init[..14], prefix, "length {n}");
            assert_eq!(init[14..], copy_code(&imp, &b)[..], "length {n}");
            let mut pre = vec![0xffu8];
            pre.extend_from_slice(&factory);
            pre.extend_from_slice(&[0u8; 32]);
            pre.extend_from_slice(&keccak256(&init));
            assert_eq!(copy_address(&factory, &imp, &b)[..], keccak256(&pre)[12..], "length {n}");
        }
    }
}
