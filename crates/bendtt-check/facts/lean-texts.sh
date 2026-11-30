#!/bin/bash
# Records the Lean kernel binary's answer on each generic test text of the
# crate (crates/bendtt-check/tests/texts/*.bendtt): its standard output in
# <name>.lean-out and its exit code in <name>.lean-exit, beside the text.
# The test run_main_agrees_with_the_lean_binary_on_every_text compares the
# port with these files.
# Usage (one line, from the repository's root folder):
#   BENDTT=<kernel binary> bash crates/bendtt-check/facts/lean-texts.sh
set -u
set -o pipefail
lean=${BENDTT:?set BENDTT to the kernel binary that Bend 2.0.39 builds}
texts=crates/bendtt-check/tests/texts
echo "start $(date -u +%Y-%m-%dT%H:%M:%SZ)"
sha256sum "$lean"
n=0
for f in "$texts"/*.bendtt; do
  b=${f%.bendtt}
  LEAN_STACK_SIZE_KB=4194304 "$lean" "$f" > "$b.lean-out" 2> /dev/null
  echo $? > "$b.lean-exit"
  echo "$(basename "$b") exit $(cat "$b.lean-exit") first $(head -c 60 "$b.lean-out" | head -1)"
  n=$((n + 1))
done
echo "recorded $n"
echo "end"
