// The WebAssembly build of crates/wasm, for JavaScript and TypeScript, in
// Node and in a browser.
//
//   import { load } from "./darwin-rules.mjs";
//   const rules = await load();              // darwin-rules.wasm next to this file
//   const form = rules.encode(bookText, "Main");
//
// Bytes are Uint8Array values. A label is given as a string: "0x" and 64
// hex digits is a label hash, and any other string is the label's text.

const encoder = new TextEncoder();
const decoder = new TextDecoder();

/** The bytes of hex digits, with or without "0x". */
export function fromHex(text) {
  const t = text.startsWith("0x") ? text.slice(2) : text;
  if (t.length % 2 !== 0 || !/^[0-9a-fA-F]*$/.test(t)) {
    throw new Error(`not hex digits: ${text}`);
  }
  const out = new Uint8Array(t.length / 2);
  for (let i = 0; i < out.length; i += 1) {
    out[i] = parseInt(t.slice(2 * i, 2 * i + 2), 16);
  }
  return out;
}

/** "0x" and the hex digits of some bytes. */
export function toHex(bytes) {
  return "0x" + Array.from(bytes, (b) => b.toString(16).padStart(2, "0")).join("");
}

function bytesOf(value) {
  if (value instanceof Uint8Array) {
    return value;
  }
  if (typeof value === "string") {
    return fromHex(value);
  }
  throw new Error("give bytes as a Uint8Array or a hex string");
}

/** A 256-bit unsigned number as 32 bytes, big-endian. */
function word(n) {
  let v = BigInt(n);
  if (v < 0n || v >= 1n << 256n) {
    throw new Error("the argument must be an unsigned 256-bit number");
  }
  const out = new Uint8Array(32);
  for (let i = 31; i >= 0; i -= 1) {
    out[i] = Number(v & 0xffn);
    v >>= 8n;
  }
  return out;
}

/**
 * An unsigned number of `bits` bits: a BigInt, a string of decimal digits,
 * or a Number that is a safe integer (a Number above 2^53 is not exact:
 * give a BigInt or a string). `what` names the number in an error.
 */
function unsigned(n, bits, what) {
  let v;
  if (typeof n === "bigint") {
    v = n;
  } else if (typeof n === "string" && /^[0-9]+$/.test(n)) {
    v = BigInt(n);
  } else if (typeof n === "number" && Number.isSafeInteger(n)) {
    v = BigInt(n);
  } else {
    throw new Error(`${what} is a BigInt, a string of decimal digits, or a safe integer`);
  }
  if (v < 0n || v >= 1n << BigInt(bits)) {
    throw new Error(`${what} must be an unsigned ${bits}-bit number`);
  }
  return v;
}

/** An unsigned 64-bit number as 8 bytes, big-endian (see `unsigned`). */
function u64Field(n, what) {
  const out = new Uint8Array(8);
  new DataView(out.buffer).setBigUint64(0, unsigned(n, 64, what), false);
  return out;
}

/** An unsigned 32-bit number as 4 bytes, big-endian (see `unsigned`). */
function u32Field(n, what) {
  const out = new Uint8Array(4);
  new DataView(out.buffer).setUint32(0, Number(unsigned(n, 32, what)), false);
  return out;
}

/** An unsigned 8-bit number as 1 byte (see `unsigned`). */
function byteField(n, what) {
  return Uint8Array.of(Number(unsigned(n, 8, what)));
}

/** Bytes of exactly `length` bytes, from a Uint8Array or a hex string. */
function fixed(value, length, what) {
  const b = bytesOf(value);
  if (b.length !== length) {
    throw new Error(`${what} is not ${length} bytes`);
  }
  return b;
}

/** A pool id as a 32-byte word: an unsigned 256-bit number, or a Uint8Array of 32 bytes. */
function idWord(id) {
  if (id instanceof Uint8Array) {
    return fixed(id, 32, "the pool id");
  }
  return word(id);
}

/** Fields of `size` bytes each, in one field. */
function joined(items, size, what) {
  const out = new Uint8Array(size * items.length);
  items.forEach((item, i) => out.set(fixed(item, size, what), size * i));
  return out;
}

/** A label field: the byte 0 and a label hash, or the byte 1 and the text. */
function labelField(label) {
  if (typeof label === "string" && /^0x[0-9a-fA-F]{64}$/.test(label)) {
    return Uint8Array.of(0, ...fromHex(label));
  }
  if (typeof label === "string") {
    return Uint8Array.of(1, ...encoder.encode(label));
  }
  throw new Error("a label is a string");
}

/** The input of an export: each field as a 4-byte big-endian length and its bytes. */
function frame(fields) {
  const total = fields.reduce((n, f) => n + 4 + f.length, 0);
  const out = new Uint8Array(total);
  const view = new DataView(out.buffer);
  let at = 0;
  for (const f of fields) {
    view.setUint32(at, f.length, false);
    out.set(f, at + 4);
    at += 4 + f.length;
  }
  return out;
}

async function wasmBytes(source) {
  const where = source ?? new URL("./darwin-rules.wasm", import.meta.url);
  if (where instanceof Uint8Array || where instanceof ArrayBuffer) {
    return where;
  }
  if (typeof Response !== "undefined" && where instanceof Response) {
    return new Uint8Array(await where.arrayBuffer());
  }
  const url = where instanceof URL ? where : new URL(String(where), import.meta.url);
  if (url.protocol === "file:") {
    const { readFile } = await import("node:fs/promises");
    return readFile(url);
  }
  const response = await fetch(url);
  if (!response.ok) {
    throw new Error(`fetching ${url}: ${response.status}`);
  }
  return new Uint8Array(await response.arrayBuffer());
}

/**
 * Loads the WebAssembly file and returns its functions. `source` is the
 * file's bytes, a URL, a path relative to this module, or a Response; with
 * no source, darwin-rules.wasm next to this module.
 */
export async function load(source) {
  const { instance } = await WebAssembly.instantiate(await wasmBytes(source), {});
  const x = instance.exports;

  function call(name, fields) {
    const input = frame(fields);
    const at = x.rules_input(input.length);
    new Uint8Array(x.memory.buffer, at, input.length).set(input);
    const code = x[name]();
    const out = new Uint8Array(x.memory.buffer, x.rules_output_ptr(), x.rules_output_len()).slice();
    const text = decoder.decode(out);
    if (code !== 0) {
      throw new Error(text);
    }
    return text;
  }

  return {
    /** The form of `entry` in BendTT text: { entry, groups: [{ bytes, hash, keys, names, order, opaque }] }. */
    encode(text, entry) {
      return JSON.parse(call("rules_encode", [encoder.encode(text), encoder.encode(entry)]));
    },
    /** The hash, keys and creation code hash of one group. */
    key(group) {
      return JSON.parse(call("rules_key", [bytesOf(group)]));
    },
    /** The store's checks on one group, with the stored keys given: { accepted, code, name, at }. */
    check(group, storedKeys = []) {
      const keys = new Uint8Array(32 * storedKeys.length);
      storedKeys.forEach((k, i) => keys.set(bytesOf(k), 32 * i));
      return JSON.parse(call("rules_check", [bytesOf(group), keys]));
    },
    /** Bend's type check on the groups of a form, in order: { ok, group, message }. */
    typecheck(groups) {
      return JSON.parse(call("rules_typecheck", groups.map(bytesOf)));
    },
    /** The groups in BendTT syntax. */
    show(groups) {
      return call("rules_show", groups.map(bytesOf));
    },
    /**
     * Runs the reference evaluator: { status, result, steps }.
     * `labels` has the members cell, end, record, zero and succ; each part is
     * a list of three labels (kind, qualifier, verdict); `groups` are stored
     * with the store's checks, in order.
     *
     * `maxSteps` is optional and has no default value. Without it, the
     * machine runs until the run is finished. With it (a BigInt, a string of
     * decimal digits, or a safe integer, from 0 to 2^64 - 1), the machine
     * does at most `maxSteps` steps, and the answer also has `stepsDecimal`:
     * the step count as a string of decimal digits, exact above 2^53. When
     * the run is not finished after `maxSteps` steps, `status` is "Running",
     * `result` is null and `steps` is the number of steps done.
     */
    evaluate({ entryKey, argument, labels, parts = [], groups }, maxSteps) {
      const count = new Uint8Array(4);
      new DataView(count.buffer).setUint32(0, parts.length, false);
      const fields = [
        bytesOf(entryKey),
        word(argument),
        ...["cell", "end", "record", "zero", "succ"].map((k) => labelField(labels[k])),
        count,
        ...parts.flatMap((p) => p.map(labelField)),
        ...groups.map(bytesOf),
      ];
      if (maxSteps !== undefined) {
        // An empty field, then the maximum: the module reads an empty field
        // as the mark that the last field is not a group.
        fields.push(new Uint8Array(0), u64Field(maxSteps, "the maximum number of steps"));
      }
      return JSON.parse(call("rules_evaluate", fields));
    },
    /**
     * Packs the parts of a tally copy (STEPS.md section 13.6): { packed,
     * partLen }. Each part is { pools, id, claim, k, q }: the Pools contract
     * (20 bytes), the pool id (an unsigned 256-bit number, or a Uint8Array
     * of 32 bytes), the claim word (32
     * bytes), the kind place and the qualifier place (each from 0 to
     * 2^32 - 1). The widths are from 1 to 32 (id) and from 1 to 4 (places).
     */
    tallyPack(parts, idWidth, kindWidth, qualifierWidth) {
      const fields = [
        byteField(idWidth, "the id width"),
        byteField(kindWidth, "the kind width"),
        byteField(qualifierWidth, "the qualifier width"),
        ...parts.map((p) => {
          const f = new Uint8Array(92);
          f.set(fixed(p.pools, 20, "the Pools contract"), 0);
          f.set(idWord(p.id), 20);
          f.set(fixed(p.claim, 32, "the claim word"), 52);
          f.set(u32Field(p.k, "the kind place"), 84);
          f.set(u32Field(p.q, "the qualifier place"), 88);
          return f;
        }),
      ];
      return JSON.parse(call("rules_tally_pack", fields));
    },
    /** The parts head and the hash chain of packed parts: { partsHead, chain }. */
    tallyHead(packed, partLen) {
      return JSON.parse(call("rules_tally_head", [bytesOf(packed), u32Field(partLen, "the length of one part")]));
    },
    /**
     * Decodes the group of a declaration (FORMAT.md section 16) under its key
     * (32 bytes): its fields with accepted true, or accepted false and the
     * refusal code.
     */
    tallyDecode(group, key) {
      return JSON.parse(call("rules_tally_decode", [bytesOf(group), fixed(key, 32, "the key")]));
    },
    /**
     * The presented list of Tally.present (FORMAT.md section 17): { places,
     * labels }. `ruleSetCode` is the code of a rule set, `argument` an
     * unsigned 256-bit number, and `counts` the counters (each an unsigned
     * 64-bit number).
     */
    tallyPresent(ruleSetCode, argument, counts) {
      return JSON.parse(call("rules_tally_present", tallyInputs(ruleSetCode, argument, counts)));
    },
    /** The binary-count encoding (FORMAT.md section 18): { places, labels }, with the inputs of tallyPresent. */
    tallyEncode(ruleSetCode, argument, counts) {
      return JSON.parse(call("rules_tally_encode", tallyInputs(ruleSetCode, argument, counts)));
    },
    /**
     * The memo key of a run (STEPS.md section 13.4): { key }. `evaluator` is
     * 20 bytes; `codeHash`, `entryKey` and each label of `labels` (cell, end,
     * record, zero, succ) are 32-byte hashes; `argument` is an unsigned
     * 256-bit number; each entry is a list of three 32-byte label hashes
     * (kind, qualifier, verdict).
     */
    tallyMemoKey({ evaluator, codeHash, entryKey, argument, labels, entries = [] }) {
      if (!Array.isArray(entries)) {
        throw new Error("the entries are a list");
      }
      entries.forEach((entry, i) => {
        if (!Array.isArray(entry) || entry.length !== 3) {
          throw new Error(`the entry ${i} is not a list of three label hashes`);
        }
      });
      const fields = [
        fixed(evaluator, 20, "the evaluator"),
        fixed(codeHash, 32, "the code hash"),
        fixed(entryKey, 32, "the entry key"),
        word(argument),
        ...["cell", "end", "record", "zero", "succ"].map((k) => fixed(labels[k], 32, `the label ${k}`)),
        joined(entries.flat(), 32, "a label hash of an entry"),
      ];
      return JSON.parse(call("rules_tally_memo_key", fields));
    },
    /**
     * The call plan of a copy (STEPS.md section 13.10, "The thresholds that
     * a tool sets"): { readCalls, partsPerCall, readCallMinParts,
     * stepsPerCallMax, stepCallMinSteps } as strings of decimal digits.
     * `n`, `classWords` and `gasLimit` are unsigned 64-bit numbers;
     * `gasTable` is the 136 bytes of the gas table in the argument bytes of
     * a copy. `measured`, when given, holds the sizes of the largest calls
     * that fitted at the measurement of the rule set: `readParts` (the parts
     * of the largest read call) and `steps` (the steps of the largest step
     * call that fitted at every measured place of a run), each an unsigned
     * 64-bit number, or left out when the caller has no such number.
     */
    tallyPlan(n, classWords, gasTable, gasLimit, measured) {
      const fields = [
        u64Field(n, "the number of parts"),
        u64Field(classWords, "the number of class words"),
        fixed(gasTable, 136, "the gas table"),
        u64Field(gasLimit, "the gas limit"),
      ];
      if (measured !== undefined) {
        const optional = (v, what) => (v === undefined || v === null ? new Uint8Array(0) : u64Field(v, what));
        fields.push(
          optional(measured.readParts, "the parts of the largest measured read call"),
          optional(measured.steps, "the steps of the largest measured step call"),
        );
      }
      return JSON.parse(call("rules_tally_plan", fields));
    },
    /**
     * w_max of a rule set or of a copy (STEPS.md section 13.11): {
     * readingClasses, wMax } as strings of decimal digits. `ruleSetCode` is
     * the code of a rule set. For a copy, `argument` is its argument (an
     * unsigned 256-bit number) and `parts` the number of its parts (an
     * unsigned 64-bit number) when the caller has the parts; without
     * `argument`, the result is the rule set's w_max.
     */
    tallyWordsMax(ruleSetCode, argument, parts) {
      const fields = [bytesOf(ruleSetCode)];
      if (argument !== undefined) {
        fields.push(word(argument));
        if (parts !== undefined) {
          fields.push(u64Field(parts, "the number of parts"));
        }
      } else if (parts !== undefined) {
        throw new Error("the number of parts is given only with the argument of a copy");
      }
      return JSON.parse(call("rules_tally_words_max", fields));
    },
    /**
     * F_1 of STEPS.md section 13.10: { f1 } as a string of decimal digits.
     * `gasTable` is the 136 bytes of the gas table in the argument bytes of
     * a copy, `w` an unsigned 128-bit number and `checkedEntries` (m') an
     * unsigned 64-bit number.
     */
    tallyFirstStepGas(gasTable, w, checkedEntries) {
      const wBytes = new Uint8Array(16);
      let v = unsigned(w, 128, "the number of words");
      for (let i = 15; i >= 0; i -= 1) {
        wBytes[i] = Number(v & 0xffn);
        v >>= 8n;
      }
      return JSON.parse(
        call("rules_tally_first_step_gas", [
          fixed(gasTable, 136, "the gas table"),
          wBytes,
          u64Field(checkedEntries, "the number of checked entries"),
        ]),
      );
    },
  };
}

/** The fields of rules_tally_present and rules_tally_encode. */
function tallyInputs(ruleSetCode, argument, counts) {
  const c = new Uint8Array(8 * counts.length);
  counts.forEach((n, i) => c.set(u64Field(n, "a counter"), 8 * i));
  return [bytesOf(ruleSetCode), word(argument), c];
}
