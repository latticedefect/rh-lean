#!/bin/sh
# Builds the chain through EulerLog's dependencies (build_euler.sh), compiles EulerLog.lean to
# .lake/hecke_touch_scratch/RH_EulerLog.olean, then elaborates DeepEquiv.lean with `#print axioms` appended.
# Output: DeepEquiv.out. Usage (repository root): sh intake/raw/plans_2026-11-22/hecke_touch/build_deepequiv.sh
cd "$(dirname "$0")/../../../.."
H=intake/raw/plans_2026-11-22/hecke_touch
B=.lake/hecke_touch_scratch
P="$PWD/$B:$PWD/.lake/alpo_topshape_scratch:\$LEAN_PATH"
[ "$1" = "--skip-chain" ] || sh $H/build_euler.sh > /dev/null 2>&1
t0=$(date +%s)
cp $H/EulerLog.lean $B/RH_EulerLog.lean
lake env sh -c "LEAN_PATH=$P lean -DmaxHeartbeats=4000000 --root=$B -o $B/RH_EulerLog.olean $B/RH_EulerLog.lean" > /dev/null 2>&1
echo "== RH_EulerLog olean: exit $?"
{ cat $H/DeepEquiv.lean; for n in boundary_norm tendsto_boundary_iff sharpEuler_iff_psiLittleO exists_ne_zero_on_line sharpEuler_height_independent deepRH_iff deepRH_iff_of_vWin_hyps; do echo "#print axioms RH.DeepEquiv.$n"; done; } > $B/DeepEquivAxioms.lean
lake env sh -c "LEAN_PATH=$P lean -DmaxHeartbeats=4000000 $B/DeepEquivAxioms.lean" > $H/DeepEquiv.out 2>&1
echo "== DeepEquiv: exit $?, $(( $(date +%s) - t0 )) s"
cat $H/DeepEquiv.out
