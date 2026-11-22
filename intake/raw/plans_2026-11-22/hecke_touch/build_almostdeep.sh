#!/bin/sh
# Elaborates AlmostDeep.lean with `#print axioms` appended, against the oleans in .lake/hecke_touch_scratch/ (RH_StoppedHole
# from build_squash.sh, RH_TwistedPsi from alpo_digest/build_digestlinks.sh) and the outside tree. Output: AlmostDeep.out.
# Usage (repository root): sh intake/raw/plans_2026-11-22/hecke_touch/build_almostdeep.sh
cd "$(dirname "$0")/../../../.."
H=intake/raw/plans_2026-11-22/hecke_touch
B=.lake/hecke_touch_scratch
P="$PWD/$B:$PWD/.lake/alpo_topshape_scratch:\$LEAN_PATH"
[ -f $B/RH_StoppedHole.olean ] || sh $H/build_squash.sh > /dev/null 2>&1
[ -f $B/RH_TwistedPsi.olean ] || sh intake/raw/plans_2026-11-22/alpo_digest/build_digestlinks.sh > /dev/null 2>&1
t0=$(date +%s)
{ cat $H/AlmostDeep.lean; for n in expSum_sq_le inner_le zsumR_log_recip_sq_le pair_le block_sq_le deepRH_almost_every deepRH_almost_every_of_everyCharacter; do echo "#print axioms RH.AlmostDeep.$n"; done; } > $B/AlmostDeepAxioms.lean
lake env sh -c "LEAN_PATH=$P lean -DmaxHeartbeats=4000000 $B/AlmostDeepAxioms.lean" > $H/AlmostDeep.out 2>&1
echo "== AlmostDeep: exit $?, $(( $(date +%s) - t0 )) s"
cat $H/AlmostDeep.out
