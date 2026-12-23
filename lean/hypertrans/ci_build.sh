#!/bin/bash
# Portable build of every file of this folder, for CI runners (Linux or macOS) and for any machine with enough memory.
# No memory cap and no memory_pressure: build.sh, build_w2.sh and build_all.sh are the guarded versions for the author's 24 GB Mac.
# Usage: ci_build.sh [--list]     (--list prints the files in build order and stops)
# Fails on: a Lean error, a "declaration uses 'sorry'" warning, sorryAx or Lean.ofReduceBool in any '#print axioms' output.
set -u
HERE="$(cd "$(dirname "$0")" && pwd)"
PROJ="$HERE/../with_mathlib"
# the file list is the variable F of build_all.sh, the single place where the build order is kept
F="$(awk '/^F="/{f=1} f{print} f&&/"$/{exit}' "$HERE/build_all.sh" | sed 's/^F="//; s/"$//')"
[ "${1:-}" = "--list" ] && { echo $F | tr ' ' '\n'; exit 0; }
mkdir -p "$HERE/.olean"
cd "$PROJ" || exit 1
LP="$(lake env printenv LEAN_PATH)"; LEANBIN="$(lake env which lean)"
LOGDIR="${CI_LOGDIR:-$HERE/.ci_logs}"; mkdir -p "$LOGDIR"
n=0; ok=0
for b in $F; do
  n=$((n+1))
  if [ -f "$HERE/.olean/$b.olean" ] && [ "$HERE/.olean/$b.olean" -nt "$HERE/$b.lean" ] && [ -f "$LOGDIR/$b.log" ]; then
    # restored from the CI cache together with its log: re-check the log, do not rebuild
    :
  else
    echo "== $b ($n)"
    LEAN_PATH="$LP:$HERE/.olean" "$LEANBIN" -R "$HERE" -o "$HERE/.olean/$b.olean" "$HERE/$b.lean" > "$LOGDIR/$b.log" 2>&1
    rc=$?
    if [ $rc -ne 0 ] || grep -q "error:" "$LOGDIR/$b.log"; then echo "FAILED $b"; tail -30 "$LOGDIR/$b.log"; rm -f "$HERE/.olean/$b.olean"; exit 1; fi
  fi
  if grep -q "declaration uses 'sorry'\|sorryAx\|ofReduceBool" "$LOGDIR/$b.log"; then echo "FORBIDDEN AXIOM OR SORRY in $b"; grep -n "sorry\|ofReduceBool" "$LOGDIR/$b.log" | head; exit 1; fi
  ok=$((ok+1))
done
echo "ALL BUILT: $ok of $n files; no sorry, no sorryAx, no ofReduceBool in any output"
