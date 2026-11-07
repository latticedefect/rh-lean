#!/bin/sh
# compiles the three intake modules at the pin into work_kappa/out (own folder only)
cd /Users/tomblackburn/Developer/rh-lean
for M in ArgumentPrinciple VisibleZeros KappaRH; do
  mkdir -p work_kappa/out/bridge_port
  LEAN_PATH_EXTRA=$PWD/work_kappa/out
  lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/work_kappa/out lean -R work_kappa -o work_kappa/out/bridge_port/$M.olean work_kappa/bridge_port/$M.lean" > work_kappa/out/$M.log 2>&1
  echo "$M exit $?" >> work_kappa/out/status.txt
done
