#!/bin/bash
# Compiles every file of this folder in dependency order (see build.sh for the memory cap).
F="HTBasic HTCore HTCriterion HTTransfer HTLambert HTLocal HTPlaces HTQinv HTProd HTField HTFm HTExp
HTRho HTRhoLoc HTRhoRes HTNil HTClosed HTWreathLoc HTWreathPole HTWreathRes HTWreathVal HTWreathLim HTParity HTWreath
HTDual HTForms HTUVPlace HTUVField HTUV HTIndepCore HTIndep HTIndepTransfer HTIndepData HTIndepApp
SF2 SF1 SF4 SF3 SF5 SF6 SF6b SF7 SF8 SF9 SF10 SF11a SF11
HTPairs HTSubst HTOddForms HTPairRes HTPairPlace HTPairX HTRatFunc SF12a SF12
HTRecCore HTRecPer HTRecPair HTRecForm HTRecField SF13a SF13
HKLin HKParity HKSection HKTree HKSol HKCount HKDefs HKBlocks HKFull HKAdm HKGadget HKQuad HKSet HKMain
HKSLParity HKSLSeq HKSLCluster HKSLTop HKSLGeneric HKSLEll HKSLCrit HKSLCore HKSLGadget HKSLQuad HKSLCount HKSLRing HKSLGen HKSLMat HKSLRescale HKSLMulti HKSLSign HKSLSet HKSLRow HKSLMain
HTBrWord HTBrGeom HTBrZeta HTBrTri HTBrEven HTBrEvenCl HTBrU HTBrIndep HTBrRec HTBrCog HTBrK HTBrSL
HTGeoOgden HTGeoPot HTGeoWord HTGeoRel HTGeoAut HTGeoMain HTGeoLink HTGeoTri
HTUN1
HTUN2
HTUN3
HTUN4
HTUN5
HTUN6
HTUN7
HTUN8
HTUN9
HTUN10
HTUN11
HTUN12
HTUN13
HTUN14
HTUN15
HTWM0
HTWM1
HTWM2
HTWM2b
HTWM2c
HTWM2l1
HTWM2l2
HTWM2l3
HTWM2l4
HTWM2l5
HTWM2l6
HTWM2l7
HTWM2l8
HTWM2f
HTWM3a
HTWM3c
HTWM3d
HTWM3e
HTWM3f
HTWM3g
HTWM3h
HTWM3j
HTWM3i
HTWM4a
HTWM4b
HTWM4c
HTWM4d
HTWM4e
HTWM5"
# The imports of SF11, SF12 and SF13 alone take 2940 to 3030 MB, so the cap sometimes stops them: up to 8 attempts, same cap.
for f in $F; do
  n=1; case "$f" in SF11|SF12|SF13|HTBr*|HTGeo*|HTWM*|HTUN*) n=8;; esac
  until "$(dirname "$0")/build.sh" "$f.lean"; do n=$((n-1)); [ $n -le 0 ] && exit 1; done
done
echo "ALL BUILT"
