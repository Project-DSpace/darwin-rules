#!/bin/bash
# Fact 7 (FACTS.md): which calls of the Bend 2.0.39 kernel's checker, live
# check and validator are jumps in the kernel binary's generated C (Lean
# 4.34.0's EmitC turns a function's tail call to itself into
# `goto _start`), so that they take no stack in the Lean binary.
# Usage (one line):
#   LEAN=<Lean 4.34.0 folder> BENDTT=<kernel binary> bash crates/bendtt-check/facts/tailcalls-check.sh
# The generated C is bendtt.c, in the folder of the kernel binary.
set -u
set -o pipefail
L=${LEAN:?set LEAN to the folder of Lean 4.34.0 (with src/lean)}
B=$(dirname "${BENDTT:?set BENDTT to the kernel binary that Bend 2.0.39 builds}")
echo "start $(date -u +%Y-%m-%dT%H:%M:%SZ)"
f=$(grep -rl 'def emitTailCall' "$L" --include=EmitC.lean 2>/dev/null | head -1)
echo "== EmitC: ${f:-not found}"
if [ -n "$f" ]; then
  for d in isTailCall emitTailCall; do
    n=$(grep -n "def $d" "$f" | head -1 | cut -d: -f1)
    [ -n "$n" ] && sed -n "${n},$((n+6))p" "$f"
  done
  grep -n 'goto _start' "$f" | head -5
fi
c=$B/bendtt.c
echo "== generated C: $c"
sha256sum "$c"
# Each function definition of the checker, live check and validator (a
# header line ends in "){"): its name, and in it every call to a kernel
# function and every goto _start. A definition runs to the next header.
awk '
  /^(LEAN_EXPORT |static )?[a-z_0-9]+[*]? ?[A-Za-z_0-9]+[(].*[)] ?[{]$/ {
    name=$0; sub(/[(].*/, "", name); sub(/.* /, "", name); sub(/^[*]/, "", name); infn=0
    if (name ~ /^l_Term_(infer|check|uses|called|live|tree)|^l_Ctx_(fail|need|fit)|^l_Pat_|^l_Guard_|^l_Arg_|^l_Def_check|^l_Book_check|^l_List_|^l_main|^_lean_main/) { infn=1; print "-- " NR ": " name }
    next
  }
  infn && /goto _start/ { print NR ": jump" }
  infn && /= l_[A-Za-z_0-9]+[(]/ { s=$0; sub(/^[^=]*= /, "", s); sub(/[(].*/, "", s); print NR ": call " s }
' "$c"
echo "end"
