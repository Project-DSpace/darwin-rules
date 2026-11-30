#!/usr/bin/env bash
# The whole test of the repository, in this order: the layout of the Rust
# code (cargo fmt), the build, the Rust tests, clippy, the WebAssembly build
# and its comparison with js/darwin-rules.wasm.sha256, the build, layout and
# tests of the contracts, the differential check of the store, the
# differential check of the evaluator, and the checks that vectors/keys.json,
# vectors/checks.json, contracts/creation/*.hex and vectors/creation.json are
# the output of the code.
#
#   scripts/test.sh <store seed> <store count> <evaluator seed> <evaluator books>
#
# The two differential checks read case files that only their own scripts
# write, and they run with the largest gas limit that forge takes. So
# forge test runs every contract test except test/StoreDiff.t.sol and
# test/EvalDiff.t.sol, and the script then runs
#
#   scripts/storediff.sh <store seed> <store count>
#   scripts/evaldiff.sh <evaluator seed> <evaluator books>
#
# with the defaults of those scripts for their other arguments. The test of
# the store prints its number of disagreements and does not fail on it, so
# this script requires the line "STOREDIFF 0 disagreements of <store count>
# cases" (forge indents it). The script stops at the first part that fails, and prints
# "TEST passed" at the end.
#
# The script requires cargo with rustfmt and clippy, rustup, and forge and
# cast of Foundry on the PATH.
set -euo pipefail
export LC_ALL=C

if [ $# -ne 4 ]; then
  echo "usage: scripts/test.sh <store seed> <store count> <evaluator seed> <evaluator books>" >&2
  exit 2
fi

cd "$(dirname "$0")/.."

cargo fmt --all --check
cargo build --locked --release --workspace
cargo test --locked --release --workspace
cargo clippy --locked --workspace --all-targets -- -D warnings
bash scripts/wasm.sh

(
  cd contracts
  forge build
  forge fmt --check
  forge test -vv --no-match-path "test/{StoreDiff,EvalDiff}.t.sol"
)

out="$(mktemp)"
trap 'rm -f "$out"' EXIT
bash scripts/storediff.sh "$1" "$2" | tee "$out"
if ! grep -qE "^ *STOREDIFF 0 disagreements of $2 cases$" "$out"; then
  echo "the differential check of the store did not give 0 disagreements of $2 cases"
  exit 1
fi
bash scripts/evaldiff.sh "$3" "$4"

bash scripts/vectors.sh --check
bash scripts/checks.sh --check
bash scripts/creation.sh --check
echo "TEST passed"
