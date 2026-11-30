#!/usr/bin/env bash
# Builds the contracts in contracts/ with forge and writes the creation code
# of FormStore and FormEvaluator:
#
#   contracts/creation/FormStore.hex
#   contracts/creation/FormEvaluator.hex
#
# Each file holds the creation code as `forge inspect <name> bytecode` gives
# it, on one line. The creation code of FormEvaluator does not include its
# constructor argument (the address of the form store), which a deployment
# adds after it.
#
# It also writes vectors/creation.json: for each contract, the length in
# bytes of its creation code, the size in bytes of its runtime code, and the
# keccak256 and the SHA-256 of its creation code; and the compiler version
# and settings, copied from contracts/foundry.toml.
#
# With --check, the script builds again, writes the three files to a
# temporary place, compares them with the files in the repository, and
# prints "CREATION unchanged" when they are equal. When they differ, it
# prints the difference and exits 1.
#
# The script requires bash, sed, sha256sum, and forge and cast of Foundry.
set -euo pipefail
export LC_ALL=C

cd "$(dirname "$0")/.."
root="$(pwd)"

names=(FormStore FormEvaluator)
# The settings of contracts/foundry.toml that go into the build.
settings=(solc_version evm_version optimizer optimizer_runs via_ir auto_detect_remappings)

# The value of `key` in contracts/foundry.toml, as it is written there.
setting() {
  local line
  line="$(grep -E "^$1[[:space:]]*=" contracts/foundry.toml || true)"
  if [ -z "$line" ]; then
    echo "contracts/foundry.toml has no $1" >&2
    exit 1
  fi
  printf '%s' "$line" | sed -E 's/^[^=]*=[[:space:]]*//; s/[[:space:]]+$//'
}

values=()
for s in "${settings[@]}"; do
  v="$(setting "$s")"
  values+=("$v")
done

# The bytes of the hex text "0x..." on the standard input, to the standard
# output.
unhex() {
  local hex
  hex="$(cat)"
  hex="${hex#0x}"
  printf '%b' "$(printf '%s' "$hex" | sed 's/../\\x&/g')"
}

# Writes the three files into the folder $1: $1/FormStore.hex,
# $1/FormEvaluator.hex and $1/creation.json.
write() {
  local out="$1"
  local built
  # forge prints its notes; they are shown only when the build fails.
  if ! built="$(cd contracts && forge build --force 2>&1)"; then
    printf '%s\n' "$built" >&2
    exit 1
  fi
  local n code runtime
  {
    echo "{"
    echo "  \"about\": \"The creation code of each contract as forge builds it from contracts/, with the settings of contracts/foundry.toml. creationLength and runtimeSize are in bytes; keccak256 and sha256 are hashes of the creation code. The creation code of FormEvaluator does not include its constructor argument.\","
    echo "  \"compiler\": {"
    local i
    for i in "${!settings[@]}"; do
      local sep=","
      [ "$i" -eq $((${#settings[@]} - 1)) ] && sep=""
      echo "    \"${settings[$i]}\": ${values[$i]}$sep"
    done
    echo "  },"
    echo "  \"contracts\": {"
    i=0
    for n in "${names[@]}"; do
      i=$((i + 1))
      code="$(cd contracts && forge inspect "$n" bytecode)"
      runtime="$(cd contracts && forge inspect "$n" deployedBytecode)"
      case "$code" in
        0x*) ;;
        *) echo "forge gave no creation code for $n" >&2; exit 1 ;;
      esac
      if printf '%s' "$code" | grep -q '__'; then
        echo "the creation code of $n has a library link" >&2
        exit 1
      fi
      printf '%s\n' "$code" > "$out/$n.hex"
      local length=$(( (${#code} - 2) / 2 ))
      local size=$(( (${#runtime} - 2) / 2 ))
      local keccak sha
      keccak="$(cast keccak "$code")"
      sha="0x$(printf '%s' "$code" | unhex | sha256sum | cut -d' ' -f1)"
      local sep=","
      [ "$i" -eq "${#names[@]}" ] && sep=""
      echo "    \"$n\": {"
      echo "      \"file\": \"contracts/creation/$n.hex\","
      echo "      \"creationLength\": $length,"
      echo "      \"runtimeSize\": $size,"
      echo "      \"keccak256\": \"$keccak\","
      echo "      \"sha256\": \"$sha\""
      echo "    }$sep"
    done
    echo "  }"
    echo "}"
  } > "$out/creation.json"
}

if [ "${1:-}" = "--check" ]; then
  tmp="$(mktemp -d)"
  trap 'rm -rf "$tmp"' EXIT
  write "$tmp"
  same=1
  for n in "${names[@]}"; do
    if ! cmp -s "$tmp/$n.hex" "contracts/creation/$n.hex"; then
      echo "contracts/creation/$n.hex differs from the build:"
      diff <(fold -w 64 "$tmp/$n.hex") <(fold -w 64 "contracts/creation/$n.hex") | head -n 20 || true
      same=0
    fi
  done
  if ! cmp -s "$tmp/creation.json" vectors/creation.json; then
    echo "vectors/creation.json differs from the build:"
    diff "$tmp/creation.json" vectors/creation.json || true
    same=0
  fi
  if [ "$same" -eq 1 ]; then
    echo "CREATION unchanged"
  else
    echo "CREATION changed"
    exit 1
  fi
else
  mkdir -p contracts/creation vectors
  write "$root/contracts/creation"
  mv contracts/creation/creation.json vectors/creation.json
  sha256sum contracts/creation/*.hex vectors/creation.json
fi
