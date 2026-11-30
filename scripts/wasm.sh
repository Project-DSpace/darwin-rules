#!/usr/bin/env bash
# Builds the WebAssembly file of crates/wasm two times, each from a clean
# target folder, and compares the SHA-256 of the two files. When they are
# equal, it prints "WASM identical <sha256>". When they differ, it prints
# both and exits 1.
#
#   scripts/wasm.sh [--update]
#
# The file js/darwin-rules.wasm.sha256 records the SHA-256 of the file that
# this repository builds, in the format that `sha256sum -c` reads in js/:
# the hash, two spaces, darwin-rules.wasm. Without an argument, the script
# then compares the SHA-256 of the build with that record. When they differ,
# it prints both and exits 1, and it does not copy the file. With --update,
# the script writes the SHA-256 of the build to js/darwin-rules.wasm.sha256
# instead. Last, the script copies the file to js/darwin-rules.wasm.
#
# The script first adds the target wasm32-unknown-unknown with rustup.
# Source paths are written relative to the repository and to Cargo's home
# folder, so that the file does not depend on where the repository is.
set -euo pipefail

update=0
case "$#:${1:-}" in
  0:) ;;
  1:--update) update=1 ;;
  *)
    echo "usage: scripts/wasm.sh [--update]" >&2
    exit 2
    ;;
esac

cd "$(dirname "$0")/.."
root="$(pwd)"
cargo_home="${CARGO_HOME:-$HOME/.cargo}"
record=js/darwin-rules.wasm.sha256

rustup target add wasm32-unknown-unknown

export RUSTFLAGS="--remap-path-prefix=${root}=. --remap-path-prefix=${cargo_home}=cargo"
export CARGO_INCREMENTAL=0

sums=()
for n in 1 2; do
  dir="target/wasm-build-$n"
  rm -rf "$dir"
  cargo build --locked --release --target wasm32-unknown-unknown -p rules-wasm --target-dir "$dir"
  file="$dir/wasm32-unknown-unknown/release/rules_wasm.wasm"
  sums+=("$(sha256sum "$file" | cut -d' ' -f1)")
done

if [ "${sums[0]}" != "${sums[1]}" ]; then
  echo "WASM differs: ${sums[0]} ${sums[1]}"
  exit 1
fi

echo "WASM identical ${sums[0]}"

if [ "$update" -eq 1 ]; then
  printf '%s  darwin-rules.wasm\n' "${sums[0]}" > "$record"
  echo "WASM recorded in $record"
else
  if [ ! -f "$record" ]; then
    echo "WASM not recorded: $record does not exist. To write it, run bash scripts/wasm.sh --update."
    exit 1
  fi
  recorded="$(cut -d' ' -f1 "$record")"
  if [ "${sums[0]}" != "$recorded" ]; then
    echo "WASM differs from the record: the build has the SHA-256 ${sums[0]}, and $record has $recorded."
    echo "To record the SHA-256 of this build, run bash scripts/wasm.sh --update."
    exit 1
  fi
  echo "WASM equals the record in $record"
fi

# The file is copied only after the comparison with the record, so that
# js/darwin-rules.wasm never holds a file with another SHA-256.
cp "target/wasm-build-1/wasm32-unknown-unknown/release/rules_wasm.wasm" js/darwin-rules.wasm
