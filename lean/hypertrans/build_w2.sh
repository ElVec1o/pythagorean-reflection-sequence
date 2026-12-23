#!/bin/bash
# Usage: ./build_w2.sh File.lean ...
# Same as build_par.sh, with ONE difference: the cap is 3400 MB instead of 3000 MB, and a build only starts when
# memory_pressure reports >= 55% free (build_par.sh: 45%).  Used ONLY for HTW16, HTW20, HTW21 and HTQuasimodMain:
# their imports alone (HTCriterion or the p-adic files together with the analysis files behind HTW14; HTBrU for
# HTQuasimodMain) reach or exceed 3000 MB.  Everything else is built with build.sh or build_par.sh.  See NOTES.md.
HERE="$(cd "$(dirname "$0")" && pwd)"
PROJ="$HERE/../with_mathlib"
CAP="$HERE/../../code/zeta_probe/tools/runcap.sh"
mkdir -p "$HERE/.olean"
cd "$PROJ" || exit 1
for f in "$@"; do
  b="$(basename "$f" .lean)"
  while :; do
    n=$(pgrep -f "bin/lean " | wc -l | tr -d ' ')
    sw=$(sysctl -n vm.swapusage | awk '{gsub("M","",$6); print int($6)}')
    fr=$(memory_pressure | awk '/free percentage/{gsub("%","");print $NF}')
    [ "$n" -lt 1 ] && [ "$sw" -lt 4500 ] && [ "$fr" -ge 55 ] && break
    sleep $((10 + RANDOM % 10))
  done
  echo "== $b (cap 3400, free ${fr}%)"
  LP="$(lake env printenv LEAN_PATH)"; LEANBIN="$(lake env which lean)"
  LEAN_PATH="$LP:$HERE/.olean" RUNCAP_FREE_FLOOR_PCT=30 "$CAP" 3400 900 \
    "$LEANBIN" -R "$HERE" -o "$HERE/.olean/$b.olean" "$HERE/$b.lean" || { echo "FAILED $b"; exit 1; }
done
