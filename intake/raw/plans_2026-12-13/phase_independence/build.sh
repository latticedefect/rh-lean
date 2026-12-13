#!/bin/sh
# Compiles RH.PrimeDimensions (intake/raw/plans_2026-11-21/prime_dimensions, Mathlib only) and OAIStatements.lean and
# PhaseIndependence.lean into .lake/phase_independence_scratch/ (modules OAIStatements,
# PhaseIndependence; PhaseIndependence also imports Vendor.Whole.Nov07.KerrComplexTime from the lake build), then
# PrimeTouch.lean (imports Vendor.Whole.Nov16.TouchStep from the lake build) and GoldenWick.lean, then prints `#print axioms`
# for every theorem of the last three files. Outputs: OAIStatements.out, PhaseIndependence.out, PrimeTouch.out, GoldenWick.out,
# axioms.out.
# Usage (repository root): sh intake/raw/plans_2026-12-13/phase_independence/build.sh
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-12-13/phase_independence
B=.lake/phase_independence_scratch
mkdir -p $B
P="$PWD/$B:\$LEAN_PATH"
PD=intake/raw/plans_2026-11-21/prime_dimensions
lake env sh -c "LEAN_PATH=$P lean --root=$PD -o $B/PrimeDimensions.olean -i $B/PrimeDimensions.ilean $PD/PrimeDimensions.lean" > /dev/null 2>&1
echo "== PrimeDimensions (read from $PD, compiled here): exit $?"
for M in OAIStatements PhaseIndependence PrimeTouch GoldenWick; do
  t0=$(date +%s)
  lake env sh -c "LEAN_PATH=$P lean --root=$D -o $B/$M.olean -i $B/$M.ilean $D/$M.lean" > $D/$M.out 2>&1
  echo "== $M: exit $?, $(( $(date +%s) - t0 )) s"
done
A=$B/Axioms.lean
{ echo "import PhaseIndependence"; echo "import PrimeTouch"; echo "import GoldenWick"
  for M in PhaseIndependence PrimeTouch GoldenWick; do
    sed -n 's/^theorem \([A-Za-z0-9_.]*\).*/#print axioms RH.PhaseIndependence.\1/p' $D/$M.lean
  done; } > $A
t0=$(date +%s)
lake env sh -c "LEAN_PATH=$P lean $A" > $D/axioms.out 2>&1
echo "== axioms: exit $?, $(( $(date +%s) - t0 )) s"
cat $D/OAIStatements.out $D/PhaseIndependence.out $D/PrimeTouch.out $D/GoldenWick.out $D/axioms.out
