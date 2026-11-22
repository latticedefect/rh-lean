#!/bin/sh
# Compiles StoppedHole.lean to the olean RH_StoppedHole in .lake/hecke_touch_scratch/, then elaborates SquashHeight.lean with
# `#print axioms` appended. Needs RH_DeepEquiv (build_deepequiv.sh). Output: SquashHeight.out.
# Usage (repository root): sh intake/raw/plans_2026-11-22/hecke_touch/build_squash.sh
cd "$(dirname "$0")/../../../.."
H=intake/raw/plans_2026-11-22/hecke_touch
B=.lake/hecke_touch_scratch
P="$PWD/$B:$PWD/.lake/alpo_topshape_scratch:\$LEAN_PATH"
[ -f $B/RH_DeepEquiv.olean ] || sh $H/build_deepequiv.sh > /dev/null 2>&1
t0=$(date +%s)
cp $H/StoppedHole.lean $B/RH_StoppedHole.lean
lake env sh -c "LEAN_PATH=$P lean -DmaxHeartbeats=4000000 --root=$B -o $B/RH_StoppedHole.olean $B/RH_StoppedHole.lean" > /dev/null 2>&1
echo "== RH_StoppedHole olean: exit $?"
{ cat $H/SquashHeight.lean; for n in squash_littleO flow_squash; do echo "#print axioms RH.SquashHeight.$n"; done; } > $B/SquashHeightAxioms.lean
lake env sh -c "LEAN_PATH=$P lean -DmaxHeartbeats=4000000 $B/SquashHeightAxioms.lean" > $H/SquashHeight.out 2>&1
echo "== SquashHeight: exit $?, $(( $(date +%s) - t0 )) s"
cat $H/SquashHeight.out
