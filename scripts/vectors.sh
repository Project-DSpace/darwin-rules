#!/usr/bin/env bash
# Writes vectors/keys.json: for each entry of the generic fixtures in
# fixtures/eval/, the bytes of each group of its form, the group hash, the
# key of each member, the names of the members and keccak256 of the group's
# creation code (FORMAT.md, sections 9, 10 and 12.4).
#
# When the variable FORM_STORE holds the address of a form store, the file
# also gives the address of each group's code for a store at that address,
# and names that address in its member "store". Without it, "store" is
# null and the file gives no code address.
#
# With --check, the script writes the file to a temporary place, compares
# it with vectors/keys.json, and prints "VECTORS unchanged" when they are
# equal. When they differ, it prints the difference and exits 1.
set -euo pipefail
export LC_ALL=C

cd "$(dirname "$0")/.."

cargo build --locked --release -p sender --bin rules
# Cargo puts the binary under CARGO_TARGET_DIR when that variable is set.
rules="${CARGO_TARGET_DIR:-target}/release/rules"

books=(fixtures/eval/lib.bendtt fixtures/eval/typed.bendtt fixtures/eval/untyped/*.bendtt)
entries=(Const Empty Head Parity IsZero Arg Rest Keep Loop.self Loop.let Erase Unused Rows Partial Apply.label)

args=()
for e in "${entries[@]}"; do
  args+=("--entry=$e")
done
if [ -n "${FORM_STORE:-}" ]; then
  args+=("--store=$FORM_STORE")
fi

mkdir -p vectors
if [ "${1:-}" = "--check" ]; then
  out="$(mktemp)"
  "$rules" key "${books[@]}" "${args[@]}" --json > "$out"
  if cmp -s "$out" vectors/keys.json; then
    rm -f "$out"
    echo "VECTORS unchanged"
  else
    diff "$out" vectors/keys.json || true
    rm -f "$out"
    echo "VECTORS changed"
    exit 1
  fi
else
  "$rules" key "${books[@]}" "${args[@]}" --json > vectors/keys.json
  sha256sum vectors/keys.json
fi
