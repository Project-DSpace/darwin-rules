//! Check 7 with the work method of FORMAT.md section 12.2: the same answer
//! as the kernel's functions, with a `Pat.cmp` table that keeps the work
//! small, and with no recursion.

use form::check::{check_live, check_live_kernel};
use form::{Code, Refusal, check, decode, encode_text};

fn none(_: &form::Key) -> bool {
    false
}

/// A definition `F` whose case tree takes its argument apart to `depth`
/// levels, and whose body is the call `(F arg)`.
///
/// Level `L` of the pattern is a pair whose first part is matched with the
/// label `K` and whose second part is again a pair: its first part is level
/// `L + 1`, and its second part is matched with the label `W` or `V`, or
/// bound to a variable, by the place of `L` in a cycle of four. The last
/// level is matched with the label `E`.
fn deep_case_tree(depth: usize, arg: &str) -> String {
    let second = ["", "W", "", "V"];
    let mut text = String::from("F : *2 =\n  ");
    for _ in 0..depth {
        text.push_str("λ{(,): λ{.K: λ{(,): ");
    }
    text.push_str("λ{.E: ");
    // The second parts are pending from the deepest level up.
    for l in (0..depth).rev() {
        match second[l % 4] {
            "" => text.push_str("λc => "),
            w => text.push_str(&format!("λ{{.{w}: ")),
        }
    }
    text.push_str(&format!("(F {arg})"));
    for l in 0..depth {
        if !second[l % 4].is_empty() {
            text.push_str("; λ{}}");
        }
    }
    text.push_str("; λ{}}");
    for _ in 0..depth {
        text.push_str("}; λ{}}}");
    }
    text.push('\n');
    text
}

/// An argument of the shape of the pattern, `half` levels deep, with the
/// labels `W` and `V` in another cycle, ending with `.E`.
///
/// `Pat.visit` compares the whole argument again at deeper paths, so the
/// kernel's functions, which compute each `Pat.cmp` result again, do work
/// that grows exponentially with the depth. The call descends.
fn deep_arg(half: usize) -> String {
    let fields = ["W", "V", "W", "V"];
    let mut arg = String::from(".E");
    for m in (0..half).rev() {
        arg = format!("(.K, ({arg}, .{}))", fields[m % 4]);
    }
    arg
}

fn group_of(text: &str) -> form::Group {
    let form = encode_text(text.as_bytes(), "F").unwrap_or_else(|e| panic!("{e}\n{text}"));
    assert_eq!(form.groups.len(), 1);
    decode(&form.groups[0].bytes).unwrap()
}

#[test]
fn a_small_deep_case_tree_agrees_with_the_kernel() {
    for depth in [4, 8, 12] {
        let text = deep_case_tree(depth, &deep_arg(depth / 2));
        let g = group_of(&text);
        assert_eq!(check_live_kernel(&g), Ok(()), "{text}");
        assert_eq!(check_live(&g), Ok(()), "{text}");
    }
}

#[test]
fn a_call_on_an_unknown_label_does_not_descend() {
    let text = deep_case_tree(4, ".Z");
    let g = group_of(&text);
    let refused = Err(Refusal::new(Code::NotLive, 0));
    assert_eq!(check_live_kernel(&g), refused, "{text}");
    assert_eq!(check_live(&g), refused, "{text}");
}

#[test]
fn a_deep_case_tree_is_checked_quickly() {
    // At depth 48, the kernel's functions would compute about 10^11
    // `Pat.cmp` results. With the table of section 12.2, the check computes
    // the result for each path and argument once.
    let text = deep_case_tree(48, &deep_arg(24));
    let form = encode_text(text.as_bytes(), "F").unwrap();
    assert_eq!(check(&form.groups[0].bytes, &none), Ok(()));
}

/// The bytes of one member of type `*2` whose body is a spine of `n` `App`
/// nodes, `(((.A .A) .A) ... .A)`, written out from FORMAT.md sections 4
/// and 5 in post-order: `.A`, `.A`, `App`, `.A`, `App`, and so on.
fn spine(n: usize) -> Vec<u8> {
    let lab_a: [u8; 6] = [0x0d, 0, 0, 0, 1, b'A'];
    let n0 = 14usize;
    let body_root = n0 + 12 + 6 + n * 16 - 10;
    let mut b = vec![0x01, 0, 0, 0, 1, 0x00];
    b.extend_from_slice(&((n0 + 7) as u32).to_be_bytes());
    b.extend_from_slice(&(body_root as u32).to_be_bytes());
    b.extend_from_slice(&[0x0d, 0, 0, 0, 2, b'Q', b'2', 0x04, 0, 0, 0, 7]);
    b.extend_from_slice(&lab_a);
    let mut f = n0 + 12;
    for _ in 0..n {
        let x = b.len();
        b.extend_from_slice(&lab_a);
        let at = b.len();
        b.extend_from_slice(&[0x08, 0x01]);
        b.extend_from_slice(&((at - f) as u32).to_be_bytes());
        b.extend_from_slice(&((at - x) as u32).to_be_bytes());
        f = at;
    }
    assert_eq!(f, body_root);
    b
}

#[test]
fn a_deep_spine_is_checked_on_the_default_stack() {
    // A test thread has the default stack of a Rust thread. The checks use
    // loops, so a spine of 200,000 `App` nodes gives its answer: accepted,
    // since the head of the spine is a label.
    let g = spine(200_000);
    assert_eq!(check(&g, &none), Ok(()));
    // A small spine agrees with the kernel's functions.
    let small = decode(&spine(3)).unwrap();
    assert_eq!(check_live(&small), Ok(()));
    assert_eq!(check_live_kernel(&small), Ok(()));
}

/// Appends `bytes` and returns their offset.
fn put(b: &mut Vec<u8>, bytes: &[u8]) -> usize {
    let at = b.len();
    b.extend_from_slice(bytes);
    at
}

fn u32_of(v: usize) -> [u8; 4] {
    u32::try_from(v).expect("a u32").to_be_bytes()
}

/// `App Q1 (Ref 0) (Var v)`, a call of member 0. Returns the offset of the
/// `App`.
fn self_call(b: &mut Vec<u8>, v: usize) -> usize {
    put(b, &[0x13, 0, 0, 0, 0]);
    let mut var = vec![0x00];
    var.extend_from_slice(&u32_of(v));
    put(b, &var);
    put(b, &[0x08, 0x01, 0, 0, 0, 10, 0, 0, 0, 5])
}

/// `λ{(,): λ2 p λ2 u λ2 z1 ... λ2 zb => T}`, where `T` is
/// `((... (f x, f x) ...), f x)` with `c` calls of member 0 on `Var v`.
/// Returns the offset of the `Prj`.
fn arm(b: &mut Vec<u8>, binders: usize, calls: usize, v: usize) -> usize {
    let mut root = self_call(b, v);
    for _ in 1..calls {
        let a = self_call(b, v);
        let at = b.len();
        let mut tup = vec![0x0a, 0x01];
        tup.extend_from_slice(&u32_of(at - root));
        tup.extend_from_slice(&u32_of(at - a));
        root = put(b, &tup);
    }
    for _ in 0..binders + 2 {
        let at = b.len();
        let mut lam = vec![0x07, 0x02];
        lam.extend_from_slice(&u32_of(at - root));
        root = put(b, &lam);
    }
    let at = b.len();
    let mut prj = vec![0x0b];
    prj.extend_from_slice(&u32_of(at - root));
    put(b, &prj)
}

/// `Mat k h m` at the end of `b`.
fn mat(b: &mut Vec<u8>, k: u8, h: usize, m: usize) -> usize {
    let at = b.len();
    let mut node = vec![0x0e];
    node.extend_from_slice(&u32_of(at - h));
    node.extend_from_slice(&u32_of(at - m));
    node.extend_from_slice(&[0, 0, 0, 1, k]);
    put(b, &node)
}

/// One member of type `Rfl` whose body is
/// `λ{(,): λ{.S: A1; λ{.T: A2; λ{}}}}`, where `A1` is `arm(b, c, p)` and
/// `A2` is `arm(b, c, v2)`; p is `Var b+1`, the first field of the tag, so a
/// call on p descends. Without `v2`, the body is `λ{(,): λ{.S: A1; λ{}}}`.
fn self_calls(binders: usize, calls: usize, v2: Option<usize>) -> Vec<u8> {
    let mut b = vec![0x01, 0, 0, 0, 1, 0x00, 0, 0, 0, 14, 0, 0, 0, 0, 0x11];
    let first = arm(&mut b, binders, calls, binders + 1);
    let m = match v2 {
        Some(v) => {
            let second = arm(&mut b, binders, calls, v);
            let e = put(&mut b, &[0x0f]);
            mat(&mut b, b'T', second, e)
        }
        None => put(&mut b, &[0x0f]),
    };
    let ms = mat(&mut b, b'S', first, m);
    let at = b.len();
    let mut prj = vec![0x0b];
    prj.extend_from_slice(&u32_of(at - ms));
    let root = put(&mut b, &prj);
    b[10..14].copy_from_slice(&u32_of(root));
    b
}

#[test]
fn self_calls_under_binders_agree_with_the_kernel() {
    // Each call is a `Term.called` that compares its argument. The guard
    // keeps its binders from one call to the next, and in the second arm
    // the walk has taken the binders of the first arm out of the guard.
    for (binders, calls) in [(1, 1), (3, 5), (40, 40)] {
        let p = binders + 1;
        for v2 in [None, Some(p), Some(binders)] {
            let bytes = self_calls(binders, calls, v2);
            let g = decode(&bytes).unwrap();
            let want = if v2 == Some(binders) { Err(Refusal::new(Code::NotLive, 0)) } else { Ok(()) };
            assert_eq!(check_live_kernel(&g), want, "{binders} binders, {calls} calls, {v2:?}");
            assert_eq!(check_live(&g), want, "{binders} binders, {calls} calls, {v2:?}");
            assert_eq!(check(&bytes, &none), want, "{binders} binders, {calls} calls, {v2:?}");
        }
    }
}

/// `App Q1 (App Q1 (Ref 0) .L) (Var 1)`, a call of member 0 whose first
/// argument is the label `L`, the 2 bytes of `label`, big-endian. Returns
/// the offset of the outer `App`.
fn label_call(b: &mut Vec<u8>, label: u16) -> usize {
    let r = put(b, &[0x13, 0, 0, 0, 0]);
    let mut lab = vec![0x0d, 0, 0, 0, 2];
    lab.extend_from_slice(&label.to_be_bytes());
    let l = put(b, &lab);
    let at = b.len();
    let mut inner = vec![0x08, 0x01];
    inner.extend_from_slice(&u32_of(at - r));
    inner.extend_from_slice(&u32_of(at - l));
    let inner = put(b, &inner);
    let v = put(b, &[0x00, 0, 0, 0, 1]);
    let at = b.len();
    let mut outer = vec![0x08, 0x01];
    outer.extend_from_slice(&u32_of(at - inner));
    outer.extend_from_slice(&u32_of(at - v));
    put(b, &outer)
}

/// `λ{(,): λ2 p λ2 u => M1}`, where `Mi` is `(λ{.Li: Mi+1; λ{}} x)` for `i`
/// from 1 to `matches`, x is `Var 2`, and the label `Li` is the 2 bytes of
/// `base + i`. The last `M` is `((... (f .L p, f .L p) ...), f .L p)` with
/// `calls` calls, where `L` is the 2 bytes of `call`. Returns the offset of
/// the `Prj`.
fn label_arm(b: &mut Vec<u8>, matches: u16, base: u16, calls: usize, call: u16) -> usize {
    let mut root = label_call(b, call);
    for _ in 1..calls {
        let a = label_call(b, call);
        let at = b.len();
        let mut tup = vec![0x0a, 0x01];
        tup.extend_from_slice(&u32_of(at - root));
        tup.extend_from_slice(&u32_of(at - a));
        root = put(b, &tup);
    }
    for i in (1..=matches).rev() {
        let e = put(b, &[0x0f]);
        let at = b.len();
        let mut node = vec![0x0e];
        node.extend_from_slice(&u32_of(at - root));
        node.extend_from_slice(&u32_of(at - e));
        node.extend_from_slice(&[0, 0, 0, 2]);
        node.extend_from_slice(&(base + i).to_be_bytes());
        let m = put(b, &node);
        let v = put(b, &[0x00, 0, 0, 0, 2]);
        let at = b.len();
        let mut app = vec![0x08, 0x01];
        app.extend_from_slice(&u32_of(at - m));
        app.extend_from_slice(&u32_of(at - v));
        root = put(b, &app);
    }
    for _ in 0..2 {
        let at = b.len();
        let mut lam = vec![0x07, 0x02];
        lam.extend_from_slice(&u32_of(at - root));
        root = put(b, &lam);
    }
    let at = b.len();
    let mut prj = vec![0x0b];
    prj.extend_from_slice(&u32_of(at - root));
    put(b, &prj)
}

/// One member of type `Rfl` whose body is
/// `λ2 x => λ{(,): λ{.S: A1; λ{.T: A2; λ{}}}}`, where `A1` is
/// `label_arm(matches, 0, calls, call)` and `A2` is
/// `label_arm(matches, 1000, calls, call2)`. Without `call2`, the body is
/// `λ2 x => λ{(,): λ{.S: A1; λ{}}}`.
fn label_calls(matches: u16, calls: usize, call: u16, call2: Option<u16>) -> Vec<u8> {
    let mut b = vec![0x01, 0, 0, 0, 1, 0x00, 0, 0, 0, 14, 0, 0, 0, 0, 0x11];
    let first = label_arm(&mut b, matches, 0, calls, call);
    let m = match call2 {
        Some(c2) => {
            let second = label_arm(&mut b, matches, 1000, calls, c2);
            let e = put(&mut b, &[0x0f]);
            mat(&mut b, b'T', second, e)
        }
        None => put(&mut b, &[0x0f]),
    };
    let ms = mat(&mut b, b'S', first, m);
    let at = b.len();
    let mut prj = vec![0x0b];
    prj.extend_from_slice(&u32_of(at - ms));
    let p = put(&mut b, &prj);
    let at = b.len();
    let mut lam = vec![0x07, 0x02];
    lam.extend_from_slice(&u32_of(at - p));
    let root = put(&mut b, &lam);
    b[10..14].copy_from_slice(&u32_of(root));
    b
}

#[test]
fn label_calls_under_matches_agree_with_the_kernel() {
    // Each call compares its first argument, a label, with the hits of the
    // guard at the root of the column of x. A call is allowed when a match
    // on x with that label is above it. In the second arm, the walk has
    // taken the hits of the first arm out of the guard.
    for (matches, calls) in [(1u16, 1), (3, 2), (20, 20)] {
        let cases = [
            (matches, None, true),
            (1, None, true),
            (matches + 1, None, false),
            (matches, Some(1000 + matches), true),
            (matches, Some(1001), true),
            (matches, Some(matches), false),
            (matches, Some(1), false),
        ];
        for (call, call2, live) in cases {
            let bytes = label_calls(matches, calls, call, call2);
            let g = decode(&bytes).unwrap();
            let want = if live { Ok(()) } else { Err(Refusal::new(Code::NotLive, 0)) };
            let what = format!("{matches} matches, {calls} calls, label {call}, {call2:?}");
            assert_eq!(check_live_kernel(&g), want, "{what}");
            assert_eq!(check_live(&g), want, "{what}");
            assert_eq!(check(&bytes, &none), want, "{what}");
        }
    }
}
