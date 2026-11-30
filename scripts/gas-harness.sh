#!/usr/bin/env bash
# Runs the evaluator's gas and state harness (contracts/test/gas-harness) on
# a local anvil node with real transactions.
#
#   scripts/gas-harness.sh <out dir> [<cases dir>] [-- harness options]
#
# Without <cases dir>, the script builds the `rules` program, writes one case
# file for each line of fixtures/eval/cases.txt to <out dir>/cases (each run
# with the reference evaluator), and uses that folder. With <cases dir>, it
# uses the case files in it (cases.py writes them). Then it runs
# contracts/test/gas-harness/run.sh, and at the end prints the tables of
# report.py. The options after -- go to harness.py (see its description).
# The script exits 0 when every case passed every check.
#
# Cargo, forge, anvil, curl and python3 must be on the PATH (or Foundry's
# setup sourced before the script).
set -euo pipefail
export LC_ALL=C

if [ $# -lt 1 ]; then
  echo "usage: scripts/gas-harness.sh <out dir> [<cases dir>] [-- harness options]" >&2
  exit 2
fi
mkdir -p "$1"
out=$(cd "$1" && pwd)
shift
cases=
if [ $# -gt 0 ] && [ "$1" != "--" ]; then
  cases=$(cd "$1" && pwd)
  shift
fi
if [ $# -gt 0 ] && [ "$1" = "--" ]; then
  shift
fi

cd "$(dirname "$0")/.."
root=$(pwd)
harness="$root/contracts/test/gas-harness"

if [ -z "$cases" ]; then
  cargo build --locked --release -p sender --bin rules
  rules="${CARGO_TARGET_DIR:-$root/target}/release/rules"
  cases="$out/cases"
  rm -rf "$cases"
  mkdir -p "$cases"
  python3 "$harness/cases.py" fixtures "$cases" "$rules" fixtures/eval/cases.txt \
    fixtures/eval/lib.bendtt fixtures/eval/typed.bendtt \
    fixtures/eval/untyped/loop-self.bendtt fixtures/eval/untyped/loop-let.bendtt \
    fixtures/eval/untyped/erase.bendtt fixtures/eval/untyped/unused.bendtt \
    fixtures/eval/untyped/rows.bendtt fixtures/eval/untyped/partial.bendtt \
    fixtures/eval/untyped/apply-label.bendtt
fi

bash "$harness/run.sh" "$out" "$cases" "$@"
python3 "$harness/report.py" "$out/results"
