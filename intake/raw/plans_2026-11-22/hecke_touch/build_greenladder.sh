#!/bin/sh
# Compiles the outside-tree door file TopKerr.lean (plans_2026-11-21/alpo_topshape/) and RungsTouch.lean (this folder) to
# oleans in .lake/hecke_touch_scratch/, then elaborates GreenLadder.lean with `#print axioms` appended. Needs RH_DeepEquiv
# (build_deepequiv.sh). Output: GreenLadder.out. Usage (repository root): sh intake/raw/plans_2026-11-22/hecke_touch/build_greenladder.sh
cd "$(dirname "$0")/../../../.."
H=intake/raw/plans_2026-11-22/hecke_touch
A=intake/raw/plans_2026-11-21/alpo_topshape
B=.lake/hecke_touch_scratch
P="$PWD/$B:$PWD/.lake/alpo_topshape_scratch:\$LEAN_PATH:$PWD/.lake/intake_build"
[ -f $B/RH_DeepEquiv.olean ] || sh $H/build_deepequiv.sh > /dev/null 2>&1
t0=$(date +%s)
lake env sh -c "LEAN_PATH=$P lean -DmaxHeartbeats=4000000 --root=$A -o $B/TopKerr.olean $A/TopKerr.lean" > /dev/null 2>&1
echo "== TopKerr olean: exit $?"
lake env sh -c "LEAN_PATH=$P lean -DmaxHeartbeats=4000000 --root=$H -o $B/RungsTouch.olean $H/RungsTouch.lean" > /dev/null 2>&1
echo "== RungsTouch olean: exit $?"
{ cat $H/GreenLadder.lean; for n in mass_shell energy_touch momentum_touch rung_of_touches green_degree_ladder green_top_rung gl_one_rest gl_one_deepRH flip_odd flip_even flip_ladder card_GL_ladder card_GL_green boostR mirror_rung down_to_zero; do echo "#print axioms RH.GreenLadder.$n"; done; } > $B/GreenLadderAxioms.lean
lake env sh -c "LEAN_PATH=$P lean -DmaxHeartbeats=4000000 $B/GreenLadderAxioms.lean" > $H/GreenLadder.out 2>&1
echo "== GreenLadder: exit $?, $(( $(date +%s) - t0 )) s"
cat $H/GreenLadder.out
