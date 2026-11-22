#!/bin/sh
# Elaborates LatticeStates.lean with `#print axioms` appended, against ErgoTemp in .lake/hecke_touch_scratch/ (build_codes.sh)
# and the lake build (Vendor.Whole.Nov16.HawkingPage, the FoldOrbits theorems). Output: LatticeStates.out.
# Usage (repository root): sh intake/raw/plans_2026-11-22/hecke_touch/build_latticestates.sh
cd "$(dirname "$0")/../../../.."
H=intake/raw/plans_2026-11-22/hecke_touch
B=.lake/hecke_touch_scratch
P="$PWD/$B:\$LEAN_PATH:$PWD/.lake/intake_build"
[ -f $B/ErgoTemp.olean ] || sh $H/build_codes.sh > /dev/null 2>&1
t0=$(date +%s)
{ cat $H/LatticeStates.lean; for n in states_free defects_between state_horizons state_kappa state_entropy state_gluing state_temperature; do echo "#print axioms RH.LatticeStates.$n"; done; } > $B/LatticeStatesAxioms.lean
lake env sh -c "LEAN_PATH=$P lean -DmaxHeartbeats=4000000 $B/LatticeStatesAxioms.lean" > $H/LatticeStates.out 2>&1
echo "== LatticeStates: exit $?, $(( $(date +%s) - t0 )) s"
cat $H/LatticeStates.out
