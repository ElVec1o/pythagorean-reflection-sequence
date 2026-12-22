#!/bin/bash
# Usage: ./build_par.sh File.lean ...   Like build.sh but allows up to 3 of OUR lean processes at once.
# Each build waits (checks every 15 s) until: fewer than 3 hypertrans lean jobs run, swap used < 4500 MB, free memory >= 45%.
# Each lean is capped at 3000 MB by runcap.sh. Same read-only Mathlib project, .olean files in ./.olean
HERE="$(cd "$(dirname "$0")" && pwd)"
PROJ="$HERE/../with_mathlib"
CAP="$HERE/../../code/zeta_probe/tools/runcap.sh"
mkdir -p "$HERE/.olean"
cd "$PROJ" || exit 1
for f in "$@"; do
  b="$(basename "$f" .lean)"
  while :; do
    n=$(pgrep -f "hypertrans/.*\.lean" | wc -l | tr -d ' ')
    sw=$(sysctl -n vm.swapusage | awk '{gsub("M","",$6); print int($6)}')
    fr=$(memory_pressure | awk '/free percentage/{gsub("%","");print $NF}')
    [ "$n" -lt 3 ] && [ "$sw" -lt 4500 ] && [ "$fr" -ge 45 ] && break
    sleep $((10 + RANDOM % 10))
  done
  echo "== $b"
  LP="$(lake env printenv LEAN_PATH)"; LEANBIN="$(lake env which lean)"
  LEAN_PATH="$LP:$HERE/.olean" RUNCAP_FREE_FLOOR_PCT=30 "$CAP" 3000 900 \
    "$LEANBIN" -R "$HERE" -o "$HERE/.olean/$b.olean" "$HERE/$b.lean" || { echo "FAILED $b"; exit 1; }
done
