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
 * A maximum number of steps as 8 bytes, big-endian. It is a BigInt, a
 * string of decimal digits, or a Number that is a safe integer (a Number
 * above 2^53 is not exact: give a BigInt or a string).
 */
function stepsField(n) {
  let v;
  if (typeof n === "bigint") {
    v = n;
  } else if (typeof n === "string" && /^[0-9]+$/.test(n)) {
    v = BigInt(n);
  } else if (typeof n === "number" && Number.isSafeInteger(n)) {
    v = BigInt(n);
  } else {
    throw new Error("the maximum number of steps is a BigInt, a string of decimal digits, or a safe integer");
  }
  if (v < 0n || v >= 1n << 64n) {
    throw new Error("the maximum number of steps must be an unsigned 64-bit number");
  }
  const out = new Uint8Array(8);
  new DataView(out.buffer).setBigUint64(0, v, false);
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
        fields.push(new Uint8Array(0), stepsField(maxSteps));
      }
      return JSON.parse(call("rules_evaluate", fields));
    },
  };
}
