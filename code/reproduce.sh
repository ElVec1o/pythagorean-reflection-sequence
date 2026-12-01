#!/usr/bin/env bash
# Quick reproduction: the certificates for the growth rate beta_2, then a Lean
# check of two libraries. It does not regenerate every number in the papers;
# the longer computations are listed in README.md, "Reproducing the computations".
set -euo pipefail
cd "$(dirname "$0")/.."
echo "== exact-rational certificates for beta_2"
python3 code/reproduce/certify_beta2_pole.py
python3 code/reproduce/certify_bulk_dressing.py
(cd code/beta2_gate && cargo run --release)
if [ "${1:-}" = "--lean" ]; then
  echo "== Lean (needs the Mathlib cache and several GB of memory)"
  (cd lean && lake build TriangleConnectors)
  (cd lean/with_mathlib && LEAN_NUM_THREADS=1 lake build GraphCoprimeNarrow)
fi
echo "done"
