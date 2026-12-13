#!/bin/sh
# RH.PrimeDimensions, RH.GeometricClock and RH.CrossThread are in the tree (Vendor/Whole/Nov21/, `lake build` them).
# Compiles into .lake/phase_independence_scratch/, reading (not editing) three intake modules from their folders:
# RH.GoldenResidue (plans_2026-11-08/golden_residue, needs
# Definitions.Def_RH_Golden_Chi5), RH.GluedGenus (plans_2026-12-12/glued_genus, Mathlib only) and RH.Rank16Holonomy's
# Rank16Defs (plans_2026-12-13/rank16_holonomy); then this folder's OAIStatements, PhaseIndependence (imports
# Vendor.Whole.Nov07.KerrComplexTime), PrimeTouch (imports Vendor.Whole.Nov16.TouchStep), GoldenWick, PhaseJoins, AngleValuation
# and DeltaAngles; then prints `#print axioms` for every theorem of the last six files. The lake modules named must be built
# (`lake build <module>`). Each `lean` runs with `-M 10000 -j 2` (`-M 16000` for GluedGenus, which peaks near 10.3 GB) (a memory
# cap: an uncapped run beside another session's `lake build` was killed for memory on 2026-12-13). DeltaAngles takes a few minutes (`τ(p)` by `decide +kernel`).
# Outputs: <module>.out, axioms.out.
# Usage (repository root): sh intake/raw/plans_2026-12-13/phase_independence/build.sh
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-12-13/phase_independence
B=.lake/phase_independence_scratch
mkdir -p $B
P="$PWD/$B:\$LEAN_PATH"
R=intake/raw/plans_2026-11-08/golden_residue
lake env sh -c "LEAN_PATH=$P lean -M 10000 -j 2 --root=$R -o $B/GoldenResidue.olean -i $B/GoldenResidue.ilean $R/GoldenResidue.lean" > /dev/null 2>&1
echo "== GoldenResidue (read from $R, compiled here): exit $?"
for RM in plans_2026-12-12/glued_genus/GluedGenus plans_2026-12-13/rank16_holonomy/Rank16Defs; do
  R=intake/raw/$(dirname $RM); M=$(basename $RM)
  lake env sh -c "LEAN_PATH=$P lean -M 16000 -j 2 --root=$R -o $B/$M.olean -i $B/$M.ilean $R/$M.lean" > /dev/null 2>&1
  echo "== $M (read from $R, compiled here): exit $?"
done
for M in OAIStatements PhaseIndependence PrimeTouch GoldenWick PhaseJoins AngleValuation DeltaAngles; do
  t0=$(date +%s)
  lake env sh -c "LEAN_PATH=$P lean -M 10000 -j 2 --root=$D -o $B/$M.olean -i $B/$M.ilean $D/$M.lean" > $D/$M.out 2>&1
  echo "== $M: exit $?, $(( $(date +%s) - t0 )) s"
done
A=$B/Axioms.lean
{ for M in PhaseIndependence PrimeTouch GoldenWick PhaseJoins AngleValuation DeltaAngles; do echo "import $M"; done
  for M in PhaseIndependence PrimeTouch GoldenWick PhaseJoins AngleValuation DeltaAngles; do
    sed -n 's/^theorem \([A-Za-z0-9_.]*\).*/#print axioms RH.PhaseIndependence.\1/p' $D/$M.lean
  done; } > $A
t0=$(date +%s)
lake env sh -c "LEAN_PATH=$P lean -M 10000 -j 2 $A" > $D/axioms.out 2>&1
echo "== axioms: exit $?, $(( $(date +%s) - t0 )) s"
cat $D/OAIStatements.out $D/PhaseIndependence.out $D/PrimeTouch.out $D/GoldenWick.out $D/PhaseJoins.out $D/AngleValuation.out \
  $D/DeltaAngles.out $D/axioms.out
