#!/usr/bin/env bash
# Runs harness.py on each case file of a folder, each case on a fresh local
# anvil node. See README.md in this folder.
#
#   contracts/test/gas-harness/run.sh <out dir> <cases dir> [harness options]
#
# The script builds the store, the evaluator and the driver with forge
# (--force, so that every artifact comes from one compilation and the source
# unit ids of the source map agree),
# copies their artifacts and the evaluator's source files to
# <out dir>/artifacts, then for each <cases dir>/*.json starts anvil, runs
# harness.py on the case, and stops anvil. The results go to
# <out dir>/results. forge, anvil, curl and python3 must be on the PATH.
# The variable GAS_PORT sets anvil's port (default 18655).
set -euo pipefail
if [ $# -lt 2 ]; then
  echo "usage: run.sh <out dir> <cases dir> [harness options]" >&2
  exit 2
fi
here=$(cd "$(dirname "$0")" && pwd)
contracts=$(cd "$here/../.." && pwd)
mkdir -p "$1"
out=$(cd "$1" && pwd)
cases=$(cd "$2" && pwd)
shift 2

art="$out/artifacts"
mkdir -p "$art/src/eval"
(cd "$contracts" && forge build --force src/FormStore.sol src/FormEvaluator.sol test/gas/GasDriver.sol > "$art/forge-build.log" 2>&1) || { tail -n 40 "$art/forge-build.log"; exit 1; }
cp "$contracts/out/FormStore.sol/FormStore.json" "$contracts/out/FormEvaluator.sol/FormEvaluator.json" "$contracts/out/GasDriver.sol/GasDriver.json" "$art/"
cp "$contracts/src/FormEvaluator.sol" "$art/src/"
cp "$contracts"/src/eval/*.sol "$art/src/eval/"
# The source unit id of each file in the evaluator's source map: the "id"
# member of an artifact of that file.
python3 - "$contracts/out" "$art/source-ids.json" <<'PY'
import glob, json, sys
ids = {}
for name in ('eval/Values.sol', 'eval/Machine.sol', 'eval/Step.sol', 'eval/Arena.sol'):
    base = name.split('/')[-1]
    for f in sorted(glob.glob(f'{sys.argv[1]}/{base}/*.json')):
        a = json.load(open(f))
        if 'id' in a:
            ids[name] = a['id']
            break
json.dump(ids, open(sys.argv[2], 'w'))
print('source ids', ids)
PY
sha256sum "$art"/*.json "$art"/src/*.sol "$art"/src/eval/*.sol

port=${GAS_PORT:-18655}
anvil_pid=
cleanup() {
  if [ -n "${anvil_pid:-}" ]; then kill "$anvil_pid" 2>/dev/null || true; wait "$anvil_pid" 2>/dev/null || true; fi
}
trap cleanup EXIT

mkdir -p "$out/results"
for f in "$cases"/*.json; do
  echo "CASE $(basename "$f")"
  anvil --port "$port" --hardfork cancun --gas-limit 4000000000 --code-size-limit 98304 --silent > "$out/anvil.log" 2>&1 &
  anvil_pid=$!
  for _ in $(seq 1 100); do
    if curl -s -X POST -H 'Content-Type: application/json' --data '{"jsonrpc":"2.0","id":1,"method":"eth_chainId","params":[]}' "http://127.0.0.1:$port" > /dev/null 2>&1; then break; fi
    sleep 0.2
  done
  python3 "$here/harness.py" "http://127.0.0.1:$port" "$art" "$out/results" "$f" "$@"
  kill "$anvil_pid" 2>/dev/null || true
  wait "$anvil_pid" 2>/dev/null || true
  anvil_pid=
done
echo "HARNESS done"
