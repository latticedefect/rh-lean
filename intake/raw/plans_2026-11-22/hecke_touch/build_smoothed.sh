#!/bin/sh
# Compiles ExplicitPull.lean and ZeroSq.lean to oleans (modules RH_ExplicitPull, RH_ZeroSq) in .lake/hecke_touch_scratch/
# against the outside tree's oleans in .lake/alpo_topshape_scratch/, then elaborates SmoothedPsi.lean with `#print axioms`
# appended. Outputs: ZeroSq.out, SmoothedPsi.out. Usage (repository root):
#   sh intake/raw/plans_2026-11-22/hecke_touch/build_smoothed.sh
cd "$(dirname "$0")/../../../.."
H=intake/raw/plans_2026-11-22/hecke_touch
B=.lake/hecke_touch_scratch
mkdir -p $B
P="$PWD/$B:$PWD/.lake/alpo_topshape_scratch:\$LEAN_PATH"
t0=$(date +%s)
cp $H/ExplicitPull.lean $B/RH_ExplicitPull.lean
lake env sh -c "LEAN_PATH=$P lean -DmaxHeartbeats=4000000 --root=$B -o $B/RH_ExplicitPull.olean $B/RH_ExplicitPull.lean" > /dev/null 2>&1
echo "== RH_ExplicitPull olean: exit $?"
cp $H/ZeroSq.lean $B/RH_ZeroSq.lean
lake env sh -c "LEAN_PATH=$P lean -DmaxHeartbeats=4000000 --root=$B -o $B/RH_ZeroSq.olean $B/RH_ZeroSq.lean" > $H/ZeroSq.out 2>&1
echo "== RH_ZeroSq olean: exit $?"
echo "#print axioms RH.ZeroSq.zsumR_recip_sq_le" > $B/ZeroSqAxioms.lean.tail
{ echo "import RH_ZeroSq"; cat $B/ZeroSqAxioms.lean.tail; } > $B/ZeroSqAxioms.lean
lake env sh -c "LEAN_PATH=$P lean $B/ZeroSqAxioms.lean" >> $H/ZeroSq.out 2>&1
{ cat $H/SmoothedPsi.lean; for n in psi0_intervalIntegrable window_formula integral_zsum norm_integrated_zsum_grh avgPsi_grh_bound avgPsi_littleO; do echo "#print axioms RH.SmoothedPsi.$n"; done; } > $B/SmoothedPsiAxioms.lean
lake env sh -c "LEAN_PATH=$P lean -DmaxHeartbeats=4000000 $B/SmoothedPsiAxioms.lean" > $H/SmoothedPsi.out 2>&1
echo "== SmoothedPsi: exit $?, $(( $(date +%s) - t0 )) s"
echo "--- ZeroSq.out"; cat $H/ZeroSq.out; echo "--- SmoothedPsi.out"; cat $H/SmoothedPsi.out
