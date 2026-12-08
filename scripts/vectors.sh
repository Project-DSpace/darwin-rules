#!/usr/bin/env bash
# Writes two files of vectors:
#
# - vectors/keys.json: for each entry of the generic fixtures in
#   fixtures/eval/, the bytes of each group of its form, the group hash, the
#   key of each member, the names of the members and keccak256 of the
#   group's creation code (FORMAT.md, sections 9, 10 and 12.4).
# - vectors/tally.json: the bytes of the tally judge for fixed inputs
#   (STEPS.md section 13, FORMAT.md sections 16 to 18), written by
#   crates/tally/examples/tally_vectors.rs. When vectors/tally-generic.json
#   is there, its generic declarations and tallies are in the file too.
#
# When the variable FORM_STORE holds the address of a form store,
# vectors/keys.json also gives the address of each group's code for a store
# at that address, and names that address in its member "store". Without
# it, "store" is null and the file gives no code address.
#
# With --check, the script writes the two files to a temporary place,
# compares them with the files in vectors/, and prints "VECTORS unchanged"
# when both are equal. When a file differs or is not there, it prints the
# difference and "VECTORS changed", and exits 1.
set -euo pipefail
export LC_ALL=C

cd "$(dirname "$0")/.."

cargo build --locked --release -p sender --bin rules
cargo build --locked --release -p tally --example tally_vectors
# Cargo puts the binaries under CARGO_TARGET_DIR when that variable is set.
target="${CARGO_TARGET_DIR:-target}"
rules="$target/release/rules"
tally_vectors="$target/release/examples/tally_vectors"

books=(fixtures/eval/lib.bendtt fixtures/eval/typed.bendtt fixtures/eval/untyped/*.bendtt)
entries=(Const Empty Head Parity IsZero Arg Rest Keep Loop.self Loop.let Erase Unused Rows Partial Apply.label)

args=()
for e in "${entries[@]}"; do
  args+=("--entry=$e")
done
if [ -n "${FORM_STORE:-}" ]; then
  args+=("--store=$FORM_STORE")
fi

generic=()
if [ -f vectors/tally-generic.json ]; then
  generic=(vectors/tally-generic.json)
fi

mkdir -p vectors
if [ "${1:-}" = "--check" ]; then
  keys_out="$(mktemp)"
  tally_out="$(mktemp)"
  "$rules" key "${books[@]}" "${args[@]}" --json > "$keys_out"
  "$tally_vectors" "${generic[@]}" > "$tally_out"
  same=1
  for pair in "$keys_out:vectors/keys.json" "$tally_out:vectors/tally.json"; do
    out="${pair%%:*}"
    file="${pair#*:}"
    if [ ! -f "$file" ]; then
      echo "$file is not there"
      same=0
    elif ! cmp -s "$out" "$file"; then
      diff "$out" "$file" || true
      same=0
    fi
  done
  rm -f "$keys_out" "$tally_out"
  if [ "$same" = 1 ]; then
    echo "VECTORS unchanged"
  else
    echo "VECTORS changed"
    exit 1
  fi
else
  "$rules" key "${books[@]}" "${args[@]}" --json > vectors/keys.json
  "$tally_vectors" "${generic[@]}" > vectors/tally.json
  sha256sum vectors/keys.json vectors/tally.json
fi
