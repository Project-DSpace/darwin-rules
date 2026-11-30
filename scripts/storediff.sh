#!/usr/bin/env bash
# The differential check of the store: writes cases with the Rust checks of
# crates/form, then sends each case to a fresh FormStore in a forge test and
# compares the answers (FORMAT.md section 12.1).
#
#   scripts/storediff.sh <seed> <count> [cases per file] [gas per store call] [disagreements shown] [percent mutated]
#
# The cases go to contracts/storediff/, which git ignores: one JSON file for
# each group of cases, index.json, and cases.txt with one line per case
# (number, origin, the Rust answer, the stored keys, the bytes). The script
# prints the generator's count of each answer, the test's line
# "STOREDIFF <d> disagreements of <n> cases", the store's count of each
# answer, and the line of cases.txt of each disagreement shown.
#
# Defaults of this script, for its own runs: 200 cases per file (small
# enough for forge's JSON cheat codes), every gas the test has for each
# store call, 40 disagreements shown, 75 percent of the cases mutated (the
# others are valid groups as the encoder writes them, which reach the later
# checks more often). An empty argument takes the default.
set -euo pipefail
export LC_ALL=C

if [ $# -lt 2 ]; then
  echo "usage: scripts/storediff.sh <seed> <count> [cases per file] [gas per store call] [disagreements shown] [percent mutated]" >&2
  exit 2
fi
seed=$1
count=$2
per=${3:-200}
gas=${4:-}
shown=${5:-40}
mutate=${6:-75}

cd "$(dirname "$0")/.."
out=contracts/storediff
rm -f "$out"/cases-*.json "$out"/index.json "$out"/cases.txt

cargo run --locked --quiet --release -p form --example storediff -- \
  --seed "$seed" --count "$count" --per-file "$per" --out "$out" --root . --mutate "$mutate"

cd contracts
export STOREDIFF_SHOWN="$shown"
if [ -n "$gas" ]; then
  export STOREDIFF_GAS="$gas"
fi
log="$(mktemp)"
# The test runs every case in one test function, so it gets the largest gas
# limit forge takes.
status=0
forge test --match-path test/StoreDiff.t.sol --gas-limit 9223372036854775807 -vv > "$log" 2>&1 || status=$?
grep -E "STOREDIFF|Suite result|FAIL|Error" "$log" || true
if [ "$status" -ne 0 ]; then
  tail -n 40 "$log"
  rm -f "$log"
  exit "$status"
fi
for id in $(grep -oE "STOREDIFF case [0-9]+" "$log" | awk '{print $3}'); do
  grep -E "^$id \|" storediff/cases.txt | cut -c1-600
done
rm -f "$log"
