#!/bin/sh
# Builds ExplicitPull and ZeroSq (build_smoothed.sh), compiles SmoothedPsi.lean to .lake/hecke_touch_scratch/RH_SmoothedPsi.olean,
# then elaborates GRHWire.lean against it, the outside tree's oleans and TopDoor in .lake/alpo_topshape_scratch/, and this
# repository's lake build (Vendor.Whole.Nov20.AlpoClose), with `#print axioms` appended. Output: GRHWire.out.
# Usage (repository root): sh intake/raw/plans_2026-11-22/hecke_touch/build_grhwire.sh
cd "$(dirname "$0")/../../../.."
H=intake/raw/plans_2026-11-22/hecke_touch
B=.lake/hecke_touch_scratch
P="$PWD/$B:$PWD/.lake/alpo_topshape_scratch:\$LEAN_PATH"
sh $H/build_smoothed.sh > /dev/null 2>&1
t0=$(date +%s)
cp $H/SmoothedPsi.lean $B/RH_SmoothedPsi.lean
lake env sh -c "LEAN_PATH=$P lean -DmaxHeartbeats=4000000 --root=$B -o $B/RH_SmoothedPsi.olean $B/RH_SmoothedPsi.lean" > /dev/null 2>&1
echo "== RH_SmoothedPsi olean: exit $?"
{ cat $H/GRHWire.lean; for n in grhChi_of_everyCharacter psi_bound_of_everyCharacter avgPsi_bound_of_everyCharacter avgPsi_littleO_of_everyCharacter avgPsi_littleO_of_vWin_hyps; do echo "#print axioms RH.GRHWire.$n"; done; } > $B/GRHWireAxioms.lean
lake env sh -c "LEAN_PATH=$P lean -DmaxHeartbeats=4000000 $B/GRHWireAxioms.lean" > $H/GRHWire.out 2>&1
echo "== GRHWire: exit $?, $(( $(date +%s) - t0 )) s"
cat $H/GRHWire.out
