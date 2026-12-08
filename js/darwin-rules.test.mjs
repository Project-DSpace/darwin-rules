// Checks that each tally function of darwin-rules.mjs gives what the export
// of the WebAssembly build gives for the same fields, on the vectors of the
// tests of crates/wasm. Run it after scripts/wasm.sh has copied
// darwin-rules.wasm next to this file:
//
//   node --test js/

import { test } from "node:test";
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";

import { load, fromHex, toHex } from "./darwin-rules.mjs";

const wasm = await readFile(new URL("./darwin-rules.wasm", import.meta.url));
const rules = await load(wasm);
const { instance } = await WebAssembly.instantiate(wasm, {});
const x = instance.exports;

/** The answer of the export `name` to `fields`, framed here as the module reads them. */
function raw(name, fields) {
  const total = fields.reduce((n, f) => n + 4 + f.length, 0);
  const input = new Uint8Array(total);
  let at = 0;
  for (const f of fields) {
    new DataView(input.buffer).setUint32(at, f.length, false);
    input.set(f, at + 4);
    at += 4 + f.length;
  }
  const where = x.rules_input(input.length);
  new Uint8Array(x.memory.buffer, where, input.length).set(input);
  const code = x[name]();
  const out = new TextDecoder().decode(new Uint8Array(x.memory.buffer, x.rules_output_ptr(), x.rules_output_len()));
  if (code !== 0) {
    throw new Error(out);
  }
  return JSON.parse(out);
}

const fill = (n, b) => new Uint8Array(n).fill(b);
const be = (n, bytes) => {
  const out = new Uint8Array(bytes);
  let v = BigInt(n);
  for (let i = bytes - 1; i >= 0; i -= 1) {
    out[i] = Number(v & 0xffn);
    v >>= 8n;
  }
  return out;
};
const cat = (...parts) => {
  const out = new Uint8Array(parts.reduce((n, p) => n + p.length, 0));
  let at = 0;
  for (const p of parts) {
    out.set(p, at);
    at += p.length;
  }
  return out;
};

test("tallyPack and tallyHead equal the exports", () => {
  const part = { pools: fill(20, 0x0a), id: 7, claim: fill(32, 0xcc), k: 1, q: 0 };
  const field = cat(part.pools, be(7, 32), part.claim, be(1, 4), be(0, 4));
  const want = raw("rules_tally_pack", [Uint8Array.of(1), Uint8Array.of(1), Uint8Array.of(1), field]);
  const got = rules.tallyPack([part], 1, 1, 1);
  assert.deepEqual(got, want);
  // The vector of the wasm test: 0x0a × 20, the id 7 in 1 byte, 0xcc × 32,
  // the places 1 and 0 in 1 byte each.
  assert.equal(got.packed, toHex(cat(fill(20, 0x0a), Uint8Array.of(7), fill(32, 0xcc), Uint8Array.of(1, 0))));
  assert.equal(got.partLen, 55);
  const head = rules.tallyHead(got.packed, 55);
  assert.deepEqual(head, raw("rules_tally_head", [fromHex(got.packed), be(55, 4)]));
  // A place out of 32 bits, and a width out of 8 bits, are refused here.
  assert.throws(() => rules.tallyPack([{ ...part, k: 2 ** 32 }], 1, 1, 1));
  assert.throws(() => rules.tallyPack([part], 256, 1, 1));
  // A width of 0 is refused by the export.
  assert.throws(() => rules.tallyPack([part], 0, 1, 1));
});

test("tallyDecode equals the export", () => {
  const key = fill(32, 0);
  assert.deepEqual(rules.tallyDecode(Uint8Array.of(2), key), raw("rules_tally_decode", [Uint8Array.of(2), key]));
  assert.equal(rules.tallyDecode(Uint8Array.of(2), key).accepted, false);
});

test("tallyPlan equals the export", () => {
  // The gas table of the wasm test: readPart 23,192, readCall 81,051,
  // step 2,572 and stepCall 192,695, in the order of the 17 figures of the
  // argument bytes (8 bytes each).
  const figures = new Array(17).fill(0n);
  figures[0] = 23_192n;
  figures[3] = 81_051n;
  figures[10] = 2_572n;
  figures[11] = 192_695n;
  const gas = cat(...figures.map((f) => be(f, 8)));
  const want = raw("rules_tally_plan", [be(1_377, 8), be(2, 8), gas, be(32_000_000, 8)]);
  assert.deepEqual(rules.tallyPlan(1_377, 2, gas, 32_000_000), want);
  assert.deepEqual(rules.tallyPlan("1377", 2n, toHex(gas), "32000000"), want);
  assert.throws(() => rules.tallyPlan(2n ** 64n, 2, gas, 1));
  assert.throws(() => rules.tallyPlan(1, 2, gas.slice(1), 1));
  // The largest measured calls: L = min(1,376, 500) = 500, so 3 read calls
  // of 459 parts; L_s = min(12,366, 4,000) = 4,000, threshold 2,000.
  const measured = raw("rules_tally_plan", [be(1_377, 8), be(2, 8), gas, be(32_000_000, 8), be(500, 8), be(4_000, 8)]);
  assert.deepEqual(rules.tallyPlan(1_377, 2, gas, 32_000_000, { readParts: 500, steps: 4_000 }), measured);
  assert.deepEqual(measured, {
    readCalls: "3",
    partsPerCall: "459",
    readCallMinParts: "459",
    stepsPerCallMax: "4000",
    stepCallMinSteps: "2000",
  });
  // An empty measurement gives the plan of no measured call.
  assert.deepEqual(rules.tallyPlan(1_377, 2, gas, 32_000_000, {}), want);
  // A gas limit below readCall and stepCall: L 0 and L_s 0, no refusal.
  assert.deepEqual(rules.tallyPlan(1, 2, gas, 1_000), {
    readCalls: "1",
    partsPerCall: "1",
    readCallMinParts: "1",
    stepsPerCallMax: "0",
    stepCallMinSteps: "0",
  });
});

test("tallyWordsMax and tallyFirstStepGas equal the exports", () => {
  // The code of a rule set in the mode BinaryCounts with K 2, Q 1, V 4 and
  // readingOf 0, 1, 2, 4 (STEPS.md section 13.3): 420 + 32 × 7 bytes, the
  // lists filled with 0x11.
  const code = cat(
    Uint8Array.of(0, 4, 1, 1),
    be(0, 4),
    be(1, 4),
    be(2, 4),
    be(4, 4),
    be(2, 4),
    be(1, 4),
    be(4, 4),
    be(0, 4),
    be(0, 4),
    be(0, 4),
    be(0, 4),
    fill(420 - 48, 0),
    fill(32 * 7, 0x11),
  );
  assert.deepEqual(rules.tallyWordsMax(code), raw("rules_tally_words_max", [code]));
  assert.deepEqual(rules.tallyWordsMax(code), { readingClasses: "6", wMax: "163" });
  assert.deepEqual(rules.tallyWordsMax(code, 6), raw("rules_tally_words_max", [code, be(6, 32)]));
  assert.deepEqual(rules.tallyWordsMax(code, 6n, "8"), raw("rules_tally_words_max", [code, be(6, 32), be(8, 8)]));
  assert.deepEqual(rules.tallyWordsMax(code, 6n, "8"), { readingClasses: "6", wMax: "10" });
  assert.throws(() => rules.tallyWordsMax(code, undefined, 8));
  // begin 361,000, answerWord 22,100 and stepCall 192,695 (the figures 9,
  // 10 and 12 of the gas table), w 3 and m' 0: F_1 619,995.
  const figures = new Array(17).fill(0n);
  figures[8] = 361_000n;
  figures[9] = 22_100n;
  figures[11] = 192_695n;
  const gas = cat(...figures.map((f) => be(f, 8)));
  const want = raw("rules_tally_first_step_gas", [gas, be(3, 16), be(0, 8)]);
  assert.deepEqual(rules.tallyFirstStepGas(gas, 3, 0), want);
  assert.deepEqual(want, { f1: "619995" });
  assert.throws(() => rules.tallyFirstStepGas(gas, 2n ** 128n, 0));
});

test("tallyMemoKey equals the export", () => {
  const labels = { cell: fill(32, 1), end: fill(32, 2), record: fill(32, 3), zero: fill(32, 4), succ: fill(32, 5) };
  const entries = [
    [fill(32, 6), fill(32, 7), fill(32, 8)],
    [fill(32, 9), fill(32, 10), fill(32, 11)],
  ];
  const want = raw("rules_tally_memo_key", [
    fill(20, 0xee),
    fill(32, 0xcc),
    fill(32, 2),
    be(6, 32),
    labels.cell,
    labels.end,
    labels.record,
    labels.zero,
    labels.succ,
    cat(...entries.flat()),
  ]);
  const got = rules.tallyMemoKey({
    evaluator: fill(20, 0xee),
    codeHash: fill(32, 0xcc),
    entryKey: fill(32, 2),
    argument: 6,
    labels,
    entries,
  });
  assert.deepEqual(got, want);
});

test("tallyMemoKey refuses an entry that is not three label hashes", () => {
  const labels = { cell: fill(32, 1), end: fill(32, 2), record: fill(32, 3), zero: fill(32, 4), succ: fill(32, 5) };
  const input = (entries) => ({
    evaluator: fill(20, 0xee),
    codeHash: fill(32, 0xcc),
    entryKey: fill(32, 2),
    argument: 6,
    labels,
    entries,
  });
  // Six hashes in entries of two and four: a multiple of three in total,
  // which a flat join would regroup as two entries.
  assert.throws(
    () =>
      rules.tallyMemoKey(
        input([
          [fill(32, 6), fill(32, 7)],
          [fill(32, 8), fill(32, 9), fill(32, 10), fill(32, 11)],
        ]),
      ),
    /the entry 0 is not a list of three label hashes/,
  );
  // The second entry has two hashes and the third has four.
  assert.throws(
    () =>
      rules.tallyMemoKey(
        input([
          [fill(32, 6), fill(32, 7), fill(32, 8)],
          [fill(32, 9), fill(32, 10)],
          [fill(32, 11), fill(32, 12), fill(32, 13), fill(32, 14)],
        ]),
      ),
    /the entry 1 is not a list of three label hashes/,
  );
  // An entry that is a single hash, not a list.
  assert.throws(() => rules.tallyMemoKey(input([fill(32, 6)])), /the entry 0 is not a list of three label hashes/);
  // The empty list is accepted.
  assert.deepEqual(
    rules.tallyMemoKey(input([])),
    raw("rules_tally_memo_key", [
      fill(20, 0xee),
      fill(32, 0xcc),
      fill(32, 2),
      be(6, 32),
      labels.cell,
      labels.end,
      labels.record,
      labels.zero,
      labels.succ,
      new Uint8Array(0),
    ]),
  );
});

test("tallyPresent and tallyEncode equal the exports on a rule set", () => {
  // The rule set of the wasm test tally_present_encode_and_memo_key:
  // BinaryCounts (mode 4), both flags kept, readingOf 0, K = 2, Q = 1,
  // V = 4, no maps, evaluator 0xee x 20, code hash 0xcc x 32, declaration
  // 0, entry key 0x01 x 32, counts key 0x02 x 32 and cap 0. Its labels are
  // words of one repeated byte here, in place of the keccak256 of their
  // names: a label changes no place. The code is laid out as RuleSet::code
  // of crates/tally lays it out: 420 bytes, then the label words.
  const word = (b) => fill(32, b);
  const code = cat(
    Uint8Array.of(0x00, 4, 1, 1),
    ...[0, 0, 0, 0].map((r) => be(r, 4)),
    ...[2, 1, 4, 0, 0, 0, 0].map((n) => be(n, 4)),
    fill(20, 0xee),
    fill(32, 0xcc),
    fill(32, 0),
    fill(32, 1),
    fill(32, 2),
    fill(32, 0),
    word(0x40),
    word(0x41),
    word(0x42),
    word(0x43),
    word(0x44),
    fill(32, 0),
    word(0x10),
    word(0x11),
    word(0x20),
    word(0x30),
    word(0x31),
    word(0x32),
    word(0x33),
  );
  assert.equal(code.length, 420 + 32 * 7);
  // The counters 5, 2, 0, 0, 0, 0, 0, 1 and the argument 6 of the wasm test,
  // each counter as 8 bytes and the argument as a 32-byte word.
  const counts = [5, 2, 0, 0, 0, 0, 0, 1];
  const c = cat(...counts.map((n) => be(n, 8)));
  const encoded = rules.tallyEncode(code, 6, counts);
  assert.deepEqual(encoded, raw("rules_tally_encode", [code, be(6, 32), c]));
  assert.deepEqual(encoded.places, [
    [0, 0, 1],
    [1, 0, 2],
    [0, 0, 0],
    [0, 0, 1],
    [1, 0, 1],
    [0, 0, 1],
    [1, 0, 2],
    [1, 0, 3],
    [1, 0, 1],
  ]);
  const presented = rules.tallyPresent(code, 6, counts);
  assert.deepEqual(presented, raw("rules_tally_present", [code, be(6, 32), c]));
  assert.deepEqual(presented.places, [
    [0, 0, 0],
    [0, 0, 0],
    [0, 0, 0],
    [0, 0, 0],
    [0, 0, 0],
    [0, 0, 1],
    [0, 0, 1],
    [1, 0, 3],
  ]);
  // The same inputs as hex, a bigint and decimal strings.
  assert.deepEqual(rules.tallyPresent(toHex(code), 6n, counts.map(String)), presented);
  // A counter out of 64 bits is refused here.
  assert.throws(() => rules.tallyPresent(code, 6, [2n ** 64n, 0, 0, 0, 0, 0, 0, 0]));
});

test("tallyPresent and tallyEncode give the errors of the exports", () => {
  // Code that is not the code of a rule set: each function gives the
  // error of its export.
  const code = Uint8Array.of(0x00);
  const counts = [5, 2, 0, 0, 0, 0, 0, 1];
  const c = cat(...counts.map((n) => be(n, 8)));
  for (const [name, f] of [
    ["rules_tally_present", rules.tallyPresent],
    ["rules_tally_encode", rules.tallyEncode],
  ]) {
    let want;
    try {
      want = raw(name, [code, be(6, 32), c]);
    } catch (e) {
      want = e.message;
    }
    let got;
    try {
      got = f(code, 6, counts);
    } catch (e) {
      got = e.message;
    }
    assert.deepEqual(got, want);
  }
});
