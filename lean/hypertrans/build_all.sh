#!/bin/bash
# Compiles every file of this folder in dependency order (see build.sh for the memory cap).
F="HTBasic HTCore HTCriterion HTTransfer HTLambert HTLocal HTPlaces HTQinv HTProd HTField HTFm HTExp
HTRho HTRhoLoc HTRhoRes HTNil HTClosed HTWreathLoc HTWreathPole HTWreathRes HTWreathVal HTWreathLim HTParity HTWreath
HTDual HTForms HTUVPlace HTUVField HTUV HTIndepCore HTIndep HTIndepTransfer HTIndepData HTIndepApp
SF2 SF1 SF4 SF3 SF5 SF6 SF6b SF7 SF8 SF9 SF10 SF11a SF11"
# The imports of SF11 alone take 2940 to 3030 MB, so the cap sometimes stops it: up to 8 attempts, same cap.
for f in $F; do
  n=1; [ "$f" = SF11 ] && n=8
  until "$(dirname "$0")/build.sh" "$f.lean"; do n=$((n-1)); [ $n -le 0 ] && exit 1; done
done
echo "ALL BUILT"
