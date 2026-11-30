//! A WebAssembly build of the form tools and the reference evaluator, for
//! JavaScript and TypeScript (`js/darwin-rules.mjs`).
//!
//! The exports work on two buffers that the module keeps:
//!
//! 1. The caller asks for the input buffer with `rules_input(len)`, which
//!    returns its address in the module's memory, and writes `len` bytes
//!    there. The input is a list of fields, each a length (4 bytes,
//!    big-endian) and then that many bytes.
//! 2. The caller calls one function. It returns 0 when it succeeds and 1
//!    when it fails.
//! 3. The caller reads the output buffer at `rules_output_ptr()`, with the
//!    length `rules_output_len()`: JSON or text when the call succeeds, and
//!    a message when it fails.
//!
//! The functions and their fields:
//!
//! | Export | Fields | Output |
//! | --- | --- | --- |
//! | `rules_encode` | BendTT text, entry name | the form as JSON |
//! | `rules_key` | one group | its hash, keys and creation code hash as JSON |
//! | `rules_check` | one group, then the stored keys (32 bytes each, in one field) | the store's answer as JSON |
//! | `rules_typecheck` | the groups of a form, in order | the type check's answer as JSON |
//! | `rules_show` | groups | BendTT text |
//! | `rules_evaluate` | entry key, argument (32 bytes, big-endian), the five run labels, the number of parts (4 bytes), three labels for each part, the groups, then optionally an empty field and the maximum number of steps (8 bytes, big-endian) | the status, result and steps as JSON |
//!
//! A label field of `rules_evaluate` is the byte 0 and a 32-byte label
//! hash, or the byte 1 and the label's bytes.
//!
//! The maximum number of steps of `rules_evaluate` is optional, and it has
//! no default value. Without it, the machine runs until the run is
//! finished, and the JSON is `{"status","result","steps"}`. With it, the
//! machine does at most that number of steps. The JSON then also has
//! `stepsDecimal`: the step count as a string of decimal digits, because
//! JavaScript reads the number `steps` without precision above 2^53. When
//! the run is not finished after that number of steps, the status is
//! `Running`, the result is `null`, and `steps` is the number of steps
//! done. Any 64-bit number is a correct maximum, 0 included: with 0, the
//! machine does no step. The empty field before the maximum shows that the
//! last field is not a group, because the store refuses an empty group.
//!
//! The store's checks, check 7 included, use loops and no recursion, so
//! they give their answer here on a form of any depth. The type check calls
//! the kernel's functions, which recurse as deep as the terms are. A
//! WebAssembly stack is smaller than the stack that Bend gives its kernel,
//! so a very deep form can stop the type check here and still pass in the
//! binary `rules`.

use std::cell::RefCell;

use form::{Group, Key, Stored};

thread_local! {
    static INPUT: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
    static OUTPUT: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
}

/// Makes the input buffer `len` bytes long and returns its address.
#[allow(unsafe_code)]
#[unsafe(no_mangle)]
pub extern "C" fn rules_input(len: u32) -> u32 {
    INPUT.with(|b| {
        let mut b = b.borrow_mut();
        b.clear();
        b.resize(len as usize, 0);
        b.as_mut_ptr() as usize as u32
    })
}

/// The address of the output buffer.
#[allow(unsafe_code)]
#[unsafe(no_mangle)]
pub extern "C" fn rules_output_ptr() -> u32 {
    OUTPUT.with(|b| b.borrow_mut().as_mut_ptr() as usize as u32)
}

/// The length of the output buffer.
#[allow(unsafe_code)]
#[unsafe(no_mangle)]
pub extern "C" fn rules_output_len() -> u32 {
    OUTPUT.with(|b| b.borrow().len() as u32)
}

/// A function of the module: the fields of the input buffer in, the output
/// bytes or a message out.
type Export = fn(&[&[u8]]) -> Result<Vec<u8>, String>;

/// Runs `f` on the fields of the input buffer, writes its output, and
/// returns 0, or 1 with the message.
fn call(f: Export) -> u32 {
    let result = INPUT.with(|b| {
        let b = b.borrow();
        match fields(&b) {
            Ok(fs) => f(&fs),
            Err(e) => Err(e),
        }
    });
    let (code, out) = match result {
        Ok(out) => (0, out),
        Err(e) => (1, e.into_bytes()),
    };
    OUTPUT.with(|b| *b.borrow_mut() = out);
    code
}

/// `rules_encode`: BendTT text and an entry name.
#[allow(unsafe_code)]
#[unsafe(no_mangle)]
pub extern "C" fn rules_encode() -> u32 {
    call(encode)
}

/// `rules_key`: one group.
#[allow(unsafe_code)]
#[unsafe(no_mangle)]
pub extern "C" fn rules_key() -> u32 {
    call(key)
}

/// `rules_check`: one group and the stored keys.
#[allow(unsafe_code)]
#[unsafe(no_mangle)]
pub extern "C" fn rules_check() -> u32 {
    call(check)
}

/// `rules_typecheck`: the groups of a form.
#[allow(unsafe_code)]
#[unsafe(no_mangle)]
pub extern "C" fn rules_typecheck() -> u32 {
    call(typecheck)
}

/// `rules_show`: groups.
#[allow(unsafe_code)]
#[unsafe(no_mangle)]
pub extern "C" fn rules_show() -> u32 {
    call(show)
}

/// `rules_evaluate`: the inputs of a run, the groups, and optionally the
/// maximum number of steps.
#[allow(unsafe_code)]
#[unsafe(no_mangle)]
pub extern "C" fn rules_evaluate() -> u32 {
    call(evaluate)
}

// ------------------------------------------------------------------ fields

/// The fields of an input: each a 4-byte big-endian length, then that many
/// bytes.
pub fn fields(input: &[u8]) -> Result<Vec<&[u8]>, String> {
    let mut out = Vec::new();
    let mut at = 0usize;
    while at < input.len() {
        let len_bytes = input.get(at..at + 4).ok_or("the input ends inside the length of a field")?;
        let len = u32::from_be_bytes([len_bytes[0], len_bytes[1], len_bytes[2], len_bytes[3]]) as usize;
        let start = at + 4;
        let end = start.checked_add(len).ok_or("a field length is too large")?;
        out.push(input.get(start..end).ok_or("the input ends inside a field")?);
        at = end;
    }
    Ok(out)
}

/// Writes fields as an input: the inverse of [`fields`].
pub fn frame(fs: &[&[u8]]) -> Vec<u8> {
    let mut out = Vec::new();
    for f in fs {
        out.extend_from_slice(&(f.len() as u32).to_be_bytes());
        out.extend_from_slice(f);
    }
    out
}

fn want(fs: &[&[u8]], n: usize, what: &str) -> Result<(), String> {
    if fs.len() == n { Ok(()) } else { Err(format!("{what} takes {n} fields, and the input has {}", fs.len())) }
}

fn decode(bytes: &[u8], i: usize) -> Result<Group, String> {
    form::decode(bytes).map_err(|e| format!("group {i} does not decode: {e}"))
}

// ------------------------------------------------------------------ JSON

/// A JSON string.
fn js(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn hex32(k: &Key) -> String {
    js(&format!("0x{}", form::hex(k)))
}

fn list(items: impl IntoIterator<Item = String>) -> String {
    format!("[{}]", items.into_iter().collect::<Vec<_>>().join(","))
}

// ------------------------------------------------------------------ functions

/// The form of an entry of BendTT text.
pub fn encode(fs: &[&[u8]]) -> Result<Vec<u8>, String> {
    want(fs, 2, "encode")?;
    let entry = std::str::from_utf8(fs[1]).map_err(|_| "the entry name is not UTF-8".to_string())?;
    let f = form::encode_text(fs[0], entry).map_err(|e| e.to_string())?;
    let groups = f.groups.iter().map(|g| {
        let order = match g.order {
            form::Order::Canonical => "canonical",
            form::Order::Tied => "tied",
            form::Order::Cycle => "cycle",
        };
        format!(
            "{{\"bytes\":{},\"hash\":{},\"keys\":{},\"names\":{},\"order\":{},\"opaque\":{}}}",
            js(&format!("0x{}", form::hex(&g.bytes))),
            hex32(&g.hash),
            list(g.keys.iter().map(hex32)),
            list(g.names.iter().map(|n| js(n.as_str()))),
            js(order),
            g.opaque
        )
    });
    Ok(format!("{{\"entry\":{},\"groups\":{}}}", hex32(&f.entry), list(groups)).into_bytes())
}

/// The hash, the keys and the creation code hash of a group.
pub fn key(fs: &[&[u8]]) -> Result<Vec<u8>, String> {
    want(fs, 1, "key")?;
    let g = decode(fs[0], 0)?;
    let creation = form::key::creation_code(g.bytes()).ok_or("the group is too large for the loader")?;
    Ok(format!(
        "{{\"hash\":{},\"keys\":{},\"creationHash\":{}}}",
        hex32(&g.hash()),
        list(g.keys().iter().map(hex32)),
        hex32(&form::keccak256(&creation))
    )
    .into_bytes())
}

/// The store's checks on one group, with the stored keys given.
pub fn check(fs: &[&[u8]]) -> Result<Vec<u8>, String> {
    want(fs, 2, "check")?;
    if !fs[1].len().is_multiple_of(32) {
        return Err("the stored keys are not a whole number of 32-byte keys".to_string());
    }
    let stored: Vec<Key> = fs[1]
        .chunks(32)
        .map(|c| {
            let mut k = [0u8; 32];
            k.copy_from_slice(c);
            k
        })
        .collect();
    let answer = match form::check(fs[0], &|k: &Key| stored.contains(k)) {
        Ok(()) => "{\"accepted\":true}".to_string(),
        Err(r) => format!(
            "{{\"accepted\":false,\"code\":{},\"name\":{},\"at\":{}}}",
            r.code.number(),
            js(r.code.name()),
            r.at
        ),
    };
    Ok(answer.into_bytes())
}

/// Bend's type check on the groups of a form, in order.
pub fn typecheck(fs: &[&[u8]]) -> Result<Vec<u8>, String> {
    let groups = fs.iter().enumerate().map(|(i, b)| decode(b, i)).collect::<Result<Vec<_>, _>>()?;
    let answer = match form::typecheck_form(&groups) {
        Ok(()) => "{\"ok\":true}".to_string(),
        Err((i, e)) => format!("{{\"ok\":false,\"group\":{i},\"message\":{}}}", js(&e.to_string())),
    };
    Ok(answer.into_bytes())
}

/// The text view of groups.
pub fn show(fs: &[&[u8]]) -> Result<Vec<u8>, String> {
    let groups = fs.iter().enumerate().map(|(i, b)| decode(b, i)).collect::<Result<Vec<_>, _>>()?;
    Ok(form::show_all(&groups).into_bytes())
}

fn key_field(b: &[u8], what: &str) -> Result<Key, String> {
    b.try_into().map_err(|_| format!("{what} is not 32 bytes"))
}

/// A label field: the byte 0 and a label hash, or the byte 1 and the
/// label's bytes.
fn label_field(b: &[u8], what: &str) -> Result<Key, String> {
    match b.split_first() {
        Some((0, h)) => key_field(h, what),
        Some((1, label)) => Ok(form::keccak256(label)),
        _ => Err(format!("{what} does not start with the byte 0 or 1")),
    }
}

/// The fields after the part labels: the groups, and the maximum number of
/// steps when the last two fields are an empty field and 8 bytes. An empty
/// field is never a group (the store refuses it), so no list of groups
/// alone can be read as a list with a maximum.
fn groups_and_bound<'a>(rest: &'a [&'a [u8]]) -> Result<(&'a [&'a [u8]], Option<u64>), String> {
    match rest {
        [groups @ .., [], bound] => {
            let b: [u8; 8] =
                (*bound).try_into().map_err(|_| "the maximum number of steps is not 8 bytes".to_string())?;
            Ok((groups, Some(u64::from_be_bytes(b))))
        }
        _ => Ok((rest, None)),
    }
}

/// Runs the reference evaluator. The groups are stored with the store's
/// checks, in the order given. With a maximum number of steps, the machine
/// does at most that number of steps, and the JSON also gives the step
/// count as decimal digits in `stepsDecimal`; a run that is not finished
/// then has the status `Running`.
pub fn evaluate(fs: &[&[u8]]) -> Result<Vec<u8>, String> {
    if fs.len() < 8 {
        return Err("evaluate takes at least 8 fields".to_string());
    }
    let entry = key_field(fs[0], "the entry key")?;
    let argument = eval::U256(key_field(fs[1], "the argument")?);
    let labels = eval::RunLabels {
        cell: label_field(fs[2], "the label cell")?,
        end: label_field(fs[3], "the label end")?,
        record: label_field(fs[4], "the label record")?,
        zero: label_field(fs[5], "the label zero")?,
        succ: label_field(fs[6], "the label succ")?,
    };
    let count_bytes: [u8; 4] = fs[7].try_into().map_err(|_| "the number of parts is not 4 bytes".to_string())?;
    let count = u32::from_be_bytes(count_bytes) as usize;
    let first_group = 8usize.checked_add(count.checked_mul(3).ok_or("too many parts")?).ok_or("too many parts")?;
    if fs.len() < first_group {
        return Err(format!("the input has fewer label fields than {count} parts take"));
    }
    let mut parts = Vec::with_capacity(count);
    for i in 0..count {
        let at = 8 + 3 * i;
        parts.push([
            label_field(fs[at], "a part's kind")?,
            label_field(fs[at + 1], "a part's qualifier")?,
            label_field(fs[at + 2], "a part's verdict")?,
        ]);
    }
    let (groups, bound) = groups_and_bound(&fs[first_group..])?;
    let mut stored = Stored::new();
    for (i, g) in groups.iter().enumerate() {
        stored.store(g).map_err(|e| format!("a store refuses group {i}: {e}"))?;
    }
    let (status, result, steps) = match bound {
        None => eval::evaluate(&stored, entry, argument, labels, parts).map_err(|e| e.to_string())?,
        Some(n) => {
            let mut m = eval::Machine::begin(&stored, entry, argument, labels, parts).map_err(|e| e.to_string())?;
            m.step(n);
            (m.status(), m.result(), m.steps())
        }
    };
    let result = if status == eval::Status::Value { hex32(&result) } else { "null".to_string() };
    let decimal = if bound.is_some() { format!(",\"stepsDecimal\":\"{steps}\"") } else { String::new() };
    Ok(format!("{{\"status\":{},\"result\":{result},\"steps\":{steps}{decimal}}}", js(status.name())).into_bytes())
}

#[cfg(test)]
mod tests {
    use super::*;

    const LIB: &str = include_str!("../../../fixtures/eval/lib.bendtt");
    const TYPED: &str = include_str!("../../../fixtures/eval/typed.bendtt");

    fn book() -> String {
        format!("{LIB}\n{TYPED}")
    }

    fn groups_of(entry: &str) -> (Key, Vec<Vec<u8>>) {
        let f = form::encode_text(book().as_bytes(), entry).unwrap();
        (f.entry, f.groups.into_iter().map(|g| g.bytes).collect())
    }

    fn text(out: Vec<u8>) -> String {
        String::from_utf8(out).unwrap()
    }

    #[test]
    fn fields_round_trip() {
        let fs: [&[u8]; 3] = [b"abc", b"", b"z"];
        let input = frame(&fs);
        assert_eq!(fields(&input).unwrap(), fs.to_vec());
        assert!(fields(&input[..input.len() - 1]).is_err());
        assert!(fields(&[0, 0, 0]).is_err());
    }

    #[test]
    fn the_buffers() {
        rules_input(3);
        INPUT.with(|b| b.borrow_mut().copy_from_slice(&[1, 2, 3]));
        let code = call(|fs| Ok(fs.concat()));
        assert_eq!(code, 1, "three bytes are not a whole field");
        let input = frame(&[b"hi".as_slice()]);
        rules_input(input.len() as u32);
        INPUT.with(|b| b.borrow_mut().copy_from_slice(&input));
        assert_eq!(call(|fs| Ok(fs.concat())), 0);
        assert_eq!(rules_output_len(), 2);
        OUTPUT.with(|b| assert_eq!(b.borrow().as_slice(), b"hi"));
    }

    #[test]
    fn encode_key_and_show() {
        let out = text(encode(&[book().as_bytes(), b"Const"]).unwrap());
        assert!(out.starts_with("{\"entry\":\"0x"));
        let (entry, groups) = groups_of("Const");
        assert!(out.contains(&format!("0x{}", form::hex(&entry))));
        let last = groups.last().unwrap();
        let k = text(key(&[last]).unwrap());
        assert!(k.contains(&format!("0x{}", form::hex(&entry))));
        let refs: Vec<&[u8]> = groups.iter().map(Vec::as_slice).collect();
        let shown = text(show(&refs).unwrap());
        assert_eq!(shown, form::show_all(&groups.iter().map(|g| form::decode(g).unwrap()).collect::<Vec<_>>()));
        assert!(encode(&[b"not a book ::", b"X"]).is_err());
    }

    #[test]
    fn check_with_and_without_stored_keys() {
        let (_, groups) = groups_of("Const");
        let first = text(check(&[&groups[0], b""]).unwrap());
        assert_eq!(first, "{\"accepted\":true}");
        if groups.len() > 1 {
            let last = groups.last().unwrap();
            let refused = text(check(&[last, b""]).unwrap());
            assert!(refused.contains("\"name\":\"unknown key\""), "{refused}");
            let mut keys = Vec::new();
            for g in &groups[..groups.len() - 1] {
                for k in form::decode(g).unwrap().keys() {
                    keys.extend_from_slice(&k);
                }
            }
            assert_eq!(text(check(&[last, &keys]).unwrap()), "{\"accepted\":true}");
        }
        assert!(check(&[&groups[0], b"abc"]).is_err());
    }

    #[test]
    fn typecheck_a_typed_entry() {
        let (_, groups) = groups_of("Head");
        let refs: Vec<&[u8]> = groups.iter().map(Vec::as_slice).collect();
        assert_eq!(text(typecheck(&refs).unwrap()), "{\"ok\":true}");
    }

    #[test]
    fn evaluate_matches_the_reference() {
        // The case const-0 of fixtures/eval/cases.txt: Const on 0 and no
        // part gives Value True in 13 steps.
        let (entry, groups) = groups_of("Const");
        let mut fs: Vec<Vec<u8>> = vec![entry.to_vec(), [0u8; 32].to_vec()];
        for l in ["Cons", "Nil", "Item", "Zero", "Succ"] {
            let mut f = vec![1u8];
            f.extend_from_slice(l.as_bytes());
            fs.push(f);
        }
        fs.push(0u32.to_be_bytes().to_vec());
        fs.extend(groups.iter().cloned());
        let refs: Vec<&[u8]> = fs.iter().map(Vec::as_slice).collect();
        let out = text(evaluate(&refs).unwrap());
        let want =
            format!("{{\"status\":\"Value\",\"result\":\"0x{}\",\"steps\":13}}", form::hex(&form::keccak256(b"True")));
        assert_eq!(out, want);
        // The same with the label hash of Zero in place of its bytes.
        let mut by_hash = fs.clone();
        let mut z = vec![0u8];
        z.extend_from_slice(&form::keccak256(b"Zero"));
        by_hash[5] = z;
        let refs: Vec<&[u8]> = by_hash.iter().map(Vec::as_slice).collect();
        assert_eq!(text(evaluate(&refs).unwrap()), want);
    }

    /// The fields of the case const-0 (Const on 0, no part: Value True in
    /// 13 steps), and the JSON that `evaluate` gives for it with no maximum
    /// number of steps, which has no `stepsDecimal` field.
    fn const_0() -> (Vec<Vec<u8>>, String) {
        let (entry, groups) = groups_of("Const");
        let mut fs: Vec<Vec<u8>> = vec![entry.to_vec(), [0u8; 32].to_vec()];
        for l in ["Cons", "Nil", "Item", "Zero", "Succ"] {
            let mut f = vec![1u8];
            f.extend_from_slice(l.as_bytes());
            fs.push(f);
        }
        fs.push(0u32.to_be_bytes().to_vec());
        fs.extend(groups.iter().cloned());
        let plain =
            format!("{{\"status\":\"Value\",\"result\":\"0x{}\",\"steps\":13}}", form::hex(&form::keccak256(b"True")));
        (fs, plain)
    }

    /// `evaluate` on `fs`, with the maximum number of steps `bound` when it
    /// is given.
    fn evaluate_with(fs: &[Vec<u8>], bound: Option<u64>) -> String {
        let mut all = fs.to_vec();
        if let Some(n) = bound {
            all.push(Vec::new());
            all.push(n.to_be_bytes().to_vec());
        }
        let refs: Vec<&[u8]> = all.iter().map(Vec::as_slice).collect();
        text(evaluate(&refs).unwrap())
    }

    #[test]
    fn no_maximum_gives_no_steps_decimal() {
        let (fs, plain) = const_0();
        assert_eq!(evaluate_with(&fs, None), plain);
    }

    #[test]
    fn a_maximum_at_or_above_the_run_gives_the_whole_run() {
        let (fs, plain) = const_0();
        // The JSON of the run with no maximum, and the step count as
        // decimal digits.
        let whole = format!("{},\"stepsDecimal\":\"13\"}}", plain.strip_suffix('}').unwrap());
        for bound in [13, 14, 1_000_000, u64::MAX] {
            assert_eq!(evaluate_with(&fs, Some(bound)), whole, "maximum {bound}");
        }
    }

    #[test]
    fn a_maximum_below_the_run_stops_it_running() {
        let (fs, _) = const_0();
        for bound in [1u64, 5, 12] {
            assert_eq!(
                evaluate_with(&fs, Some(bound)),
                format!("{{\"status\":\"Running\",\"result\":null,\"steps\":{bound},\"stepsDecimal\":\"{bound}\"}}"),
                "maximum {bound}"
            );
        }
    }

    #[test]
    fn a_maximum_of_zero_does_no_step() {
        let (fs, _) = const_0();
        assert_eq!(
            evaluate_with(&fs, Some(0)),
            "{\"status\":\"Running\",\"result\":null,\"steps\":0,\"stepsDecimal\":\"0\"}"
        );
    }

    #[test]
    fn the_maximum_field_is_8_bytes() {
        let (mut fs, _) = const_0();
        fs.push(Vec::new());
        fs.push(vec![0u8; 4]);
        let refs: Vec<&[u8]> = fs.iter().map(Vec::as_slice).collect();
        assert_eq!(evaluate(&refs).unwrap_err(), "the maximum number of steps is not 8 bytes");
        // An empty field with no field after it is not the mark of a
        // maximum: it is read as a group, which the store refuses.
        let (mut fs, _) = const_0();
        fs.push(Vec::new());
        let refs: Vec<&[u8]> = fs.iter().map(Vec::as_slice).collect();
        assert!(evaluate(&refs).unwrap_err().starts_with("a store refuses group"));
    }

    #[test]
    fn json_strings_are_escaped() {
        assert_eq!(js("a\"b\\c\n\u{1}"), "\"a\\\"b\\\\c\\n\\u0001\"");
    }
}
