#!/bin/bash
# Like build.sh but runs beside other Lean jobs (user OK 2026-12-24, up to 3 lanes): waits for >=33% free, 3000 MB cap.
# The Mathlib project is used read-only; .olean files go to ./.olean
HERE="$(cd "$(dirname "$0")" && pwd)"
PROJ="$HERE/../with_mathlib"
CAP="$HERE/../../code/zeta_probe/tools/runcap.sh"
mkdir -p "$HERE/.olean"
cd "$PROJ" || exit 1
for f in "$@"; do
  b="$(basename "$f" .lean)"
  until \
        [ "$(memory_pressure | awk '/free percentage/{gsub("%","");print $NF}')" -ge 33 ]; do sleep 5; done
  echo "== $b"
  # lake itself holds about 600 MB, so it is only asked for the search path and is gone before lean starts
  LP="$(lake env printenv LEAN_PATH)"; LEANBIN="$(lake env which lean)"
  LEAN_PATH="$LP:$HERE/.olean" RUNCAP_FREE_FLOOR_PCT=22 "$CAP" 3000 900 \
    "$LEANBIN" -R "$HERE" -o "$HERE/.olean/$b.olean" "$HERE/$b.lean" || { echo "FAILED $b"; exit 1; }
done
