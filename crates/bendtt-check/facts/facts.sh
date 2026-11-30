#!/bin/bash
# Establishes the facts of Lean 4.34.0 that the port's parser depends on
# (Char.isWhitespace, Char.isAlphanum, String.fromUTF8? and
# IO.FS.readFile on invalid UTF-8), and how the Bend 2.0.39 kernel binary
# answers small byte-level texts. FACTS.md records the answers.
# Usage (one line):
#   LEAN=<Lean 4.34.0 folder> BENDTT=<kernel binary> bash crates/bendtt-check/facts/facts.sh <output folder>
set -u
set -o pipefail
out=${1:?output folder}
mkdir -p "$out/texts"
LEAN=${LEAN:?set LEAN to the folder of Lean 4.34.0 (with bin/lean and src/lean)}
KERNEL=${BENDTT:?set BENDTT to the kernel binary that Bend 2.0.39 builds}
here=$(cd "$(dirname "$0")" && pwd)

echo "== lean version"
"$LEAN/bin/lean" --version

echo "== Lean sources: Char predicates"
f=$(grep -rln "def isWhitespace" "$LEAN/src/lean/Init" | head -n 3)
echo "files: $f"
for name in isWhitespace isAlphanum isAlpha isUpper isLower isDigit ofUInt8; do
  grep -rn -A 3 "def $name\b" "$LEAN/src/lean/Init/Data/Char" "$LEAN/src/lean/Init/Prelude.lean" 2>/dev/null | head -n 12
done

echo "== Lean sources: IO.FS.readFile"
grep -rn -B 2 -A 8 "def readFile " "$LEAN/src/lean/Init/System/IO.lean" | head -n 30
grep -rn -A 6 "invalid UTF-8\|Tried to read" "$LEAN/src/lean/Init/System/IO.lean" | head -n 20

echo "== Lean sources: String.fromUTF8? and validateUTF8"
grep -rn "def fromUTF8?\|def validateUTF8\|def utf8DecodeChar?\|def fromUTF8!" "$LEAN/src/lean/Init" | head -n 10

echo "== probe.lean"
cp "$here/probe.lean" "$out/probe.lean"
(cd "$out" && "$LEAN/bin/lean" --run probe.lean) 2>&1

echo "== kernel binary on byte texts"
export LEAN_STACK_SIZE_KB=4194304
run() { # run <case name> <file>
  local name=$1 file=$2
  "$KERNEL" "$file" > "$out/k.stdout" 2> "$out/k.stderr"
  local code=$?
  echo "case $name: exit $code"
  echo "  stdout:"; sed -n l "$out/k.stdout" | sed 's/^/    /'
  echo "  stderr:"; sed -n l "$out/k.stderr" | sed 's/^/    /'
}
t="$out/texts"
printf 'A : *1 = *1\n' > "$t/base"; run base "$t/base"
: > "$t/empty"; run empty "$t/empty"
printf 'A : *1 = *1 # a final comment with no line feed' > "$t/final-comment"; run final-comment "$t/final-comment"
printf 'A : *1 = ' > "$t/truncated"; run truncated "$t/truncated"
printf '\xEF\xBB\xBFA : *1 = *1\n' > "$t/bom"; run bom "$t/bom"
printf 'opaque : *1 = *1\n' > "$t/named-opaque"; run named-opaque "$t/named-opaque"
printf 'A : *1 = x3\n' > "$t/free-x3"; run free-x3 "$t/free-x3"

echo "== separators: 'A :' <byte> '*1 = *1' passes only if the byte is a space"
pass=""
for b in $(seq 0 127); do
  printf 'A :%b*1 = *1\n' "$(printf '\\x%02x' "$b")" > "$t/sep"
  if [ "$("$KERNEL" "$t/sep" 2>/dev/null | head -n 1)" = "ALL PROOFS CHECK" ]; then pass="$pass $b"; fi
done
echo "separator bytes accepted:$pass"
for seq in 'C2A0' 'C285' 'E280A8' 'E38080' 'E28080'; do
  hex=$(echo "$seq" | sed 's/../\\x&/g')
  printf "A :${hex}*1 = *1\n" > "$t/sep"
  echo "separator $seq: $("$KERNEL" "$t/sep" 2>&1 | head -n 2 | tr '\n' '|')"
done

echo "== name bytes: 'A' <byte> 'B : *1 = *1' passes only if the byte is a name byte"
pass=""
for b in $(seq 0 127); do
  printf 'A%bB : *1 = *1\n' "$(printf '\\x%02x' "$b")" > "$t/name"
  if [ "$("$KERNEL" "$t/name" 2>/dev/null | head -n 1)" = "ALL PROOFS CHECK" ]; then pass="$pass $b"; fi
done
echo "name bytes accepted:$pass"
for seq in 'C3A9' 'CEBB' 'C2AA'; do
  hex=$(echo "$seq" | sed 's/../\\x&/g')
  printf "A${hex}B : *1 = *1\n" > "$t/name"
  echo "name $seq: $("$KERNEL" "$t/name" 2>&1 | head -n 2 | tr '\n' '|')"
done

echo "== invalid UTF-8 inside a comment"
for seq in 'FF' '80' 'C080' 'EDA080' 'F4908080' 'E288' 'C2'; do
  hex=$(echo "$seq" | sed 's/../\\x&/g')
  printf "# ${hex}\nA : *1 = *1\n" > "$t/bad-$seq"
  run "invalid-$seq" "$t/bad-$seq"
done

echo "== missing file and usage"
run missing-file "$t/no-such-file"
"$KERNEL" > "$out/k.stdout" 2> "$out/k.stderr"; echo "case no-arguments: exit $?"; sed -n l "$out/k.stdout"
"$KERNEL" a b > "$out/k.stdout" 2> "$out/k.stderr"; echo "case two-arguments: exit $?"; sed -n l "$out/k.stdout"
echo "end"
