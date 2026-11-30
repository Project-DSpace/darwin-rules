#!/usr/bin/env bash
# Writes vectors/checks.json: groups with the answer of a store that runs
# the checks of FORMAT.md section 12.1, for each pair of checks whose order
# changes the refusal and for the live check. The Rust tests and the store
# contract's tests read the file.
#
# The generator is the example crates/form/examples/checks.rs. It builds
# each group from its description in the format's terms (the terms of its
# members, and the changes that make it invalid), encodes it with the form
# crate's encoder where a book can give it, and computes the answer with the
# crate's own checks. It stops with an error when a description and the
# encoder give different bytes, or when an answer does not agree with the
# vector's name.
#
# With --check, the script writes the file to a temporary place, compares
# it with vectors/checks.json, and prints "CHECKS unchanged" when they are
# equal. When they differ, it prints the difference and a message, and exits
# 1.
set -euo pipefail
export LC_ALL=C

cd "$(dirname "$0")/.."

cargo build --locked --release -p form --example checks
# Cargo puts the binary under CARGO_TARGET_DIR when that variable is set.
checks="${CARGO_TARGET_DIR:-target}/release/examples/checks"

out="$(mktemp)"
trap 'rm -f "$out"' EXIT
if ! "$checks" > "$out"; then
  echo "CHECKS not written: the generator crates/form/examples/checks.rs stopped with the error above"
  exit 1
fi

mkdir -p vectors
if [ "${1:-}" = "--check" ]; then
  if cmp -s "$out" vectors/checks.json; then
    echo "CHECKS unchanged"
  else
    diff "$out" vectors/checks.json || true
    echo "CHECKS changed: vectors/checks.json is not the output of crates/form/examples/checks.rs (lines with < are the generator's, lines with > are the file's). Run bash scripts/checks.sh to write the file again."
    exit 1
  fi
else
  cp "$out" vectors/checks.json
  sha256sum vectors/checks.json
fi
