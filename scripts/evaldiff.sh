#!/usr/bin/env bash
# A differential check of the evaluator contract against the reference
# machine of crates/eval, on random books.
#
#   scripts/evaldiff.sh <seed> <books> [bound] [batch]
#
# The program crates/eval/examples/evaldiff.rs makes <books> random books
# from <seed>, runs each on three inputs with the reference machine, with
# at most [bound] steps a run (default 20000), and writes one file for each
# run that ends to contracts/cache/evaldiff. Then the test
# contracts/test/EvalDiff.t.sol stores the groups of each case through a
# FormStore and runs it on a FormEvaluator in three ways, [batch] cases
# (default 300) in each forge run. The script prints the generator's
# counts, the first disagreements, and at the end one line
#
#   EVALDIFF <d> disagreements of <n> cases
#
# It exits 0 when every forge run passed (d is 0), and 1 otherwise.
# Foundry must be on the PATH (or its setup sourced before the script).
set -euo pipefail
export LC_ALL=C

if [ $# -lt 2 ] || [ $# -gt 4 ]; then
  echo "usage: scripts/evaldiff.sh <seed> <books> [bound] [batch]" >&2
  exit 2
fi
seed=$1
books=$2
bound=${3:-20000}
batch=${4:-300}

cd "$(dirname "$0")/.."
dir=contracts/cache/evaldiff
rm -rf "$dir"
mkdir -p "$dir"

cargo run --locked --quiet --release -p eval --example evaldiff -- "$seed" "$books" "$bound" "$dir"

cd contracts
count=$(cat cache/evaldiff/count)
total_d=0
total_n=0
failed=0
from=0
while [ "$from" -lt "$count" ]; do
  to=$((from + batch))
  if [ "$to" -gt "$count" ]; then
    to=$count
  fi
  log=cache/evaldiff/forge-$from.log
  status=0
  EVALDIFF_FROM=$from EVALDIFF_TO=$to \
    forge test --match-path test/EvalDiff.t.sol -vv --gas-limit 9223372036854775807 > "$log" 2>&1 || status=$?
  line=$(grep -m 1 -E "EVALDIFF [0-9]+ disagreements of [0-9]+ cases" "$log" || true)
  if [ -z "$line" ]; then
    echo "cases $from to $to: no result line, forge exited $status"
    tail -n 40 "$log"
    failed=1
  else
    d=$(echo "$line" | awk '{print $2}')
    n=$(echo "$line" | awk '{print $5}')
    total_d=$((total_d + d))
    total_n=$((total_n + n))
    if [ "$d" != "0" ]; then
      grep -E "^ +case [0-9]+" "$log" | head -n 20 || true
    fi
    if [ "$status" != "0" ]; then
      failed=1
    fi
  fi
  from=$to
done
echo "EVALDIFF $total_d disagreements of $total_n cases"
if [ "$failed" != "0" ] || [ "$total_n" != "$count" ]; then
  exit 1
fi
