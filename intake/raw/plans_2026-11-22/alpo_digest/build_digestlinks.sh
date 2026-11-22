#!/bin/sh
# Compiles hecke_touch/TwistedPsi.lean and GreenLadder.lean to the oleans RH_TwistedPsi and RH_GreenLadder in .lake/hecke_touch_scratch/, then elaborates
# DigestLinks.lean (this folder) with `#print axioms` appended, against the outside tree (.lake/alpo_topshape_scratch) and
# RH_ExplicitPull. Needs the hecke_touch oleans (build_greenladder.sh). Output: DigestLinks.out.
# Usage (repository root): sh intake/raw/plans_2026-11-22/alpo_digest/build_digestlinks.sh
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-22/alpo_digest
H=intake/raw/plans_2026-11-22/hecke_touch
B=.lake/hecke_touch_scratch
P="$PWD/$B:$PWD/.lake/alpo_topshape_scratch:\$LEAN_PATH:$PWD/.lake/intake_build"
{ [ -f $B/TopKerr.olean ] && [ -f $B/RungsTouch.olean ] && [ -f $B/RH_DeepEquiv.olean ]; } || sh $H/build_greenladder.sh > /dev/null 2>&1
t0=$(date +%s)
cp $H/TwistedPsi.lean $B/RH_TwistedPsi.lean
lake env sh -c "LEAN_PATH=$P lean -DmaxHeartbeats=4000000 --root=$B -o $B/RH_TwistedPsi.olean $B/RH_TwistedPsi.lean" > /dev/null 2>&1
echo "== RH_TwistedPsi olean: exit $?"
cp $H/GreenLadder.lean $B/RH_GreenLadder.lean
lake env sh -c "LEAN_PATH=$P lean -DmaxHeartbeats=4000000 --root=$B -o $B/RH_GreenLadder.olean $B/RH_GreenLadder.lean" > /dev/null 2>&1
echo "== RH_GreenLadder olean: exit $?"
{ cat $D/DigestLinks.lean; for n in psi0_eq G_eq_tail norm_G_le tail_log tail_log2 G_littleO_of_deepRH G_bigO_of_grh G_rpow_of_grh G_sqrt_of_grh G_littleO_of_grh budget_blind tower_half tower_exponent_half momentum_card_units energy_card_rootsOfUnity energy_mul_momentum_card jet_capacity; do echo "#print axioms RH.DigestLinks.$n"; done; } > $B/DigestLinksAxioms.lean
lake env sh -c "LEAN_PATH=$P lean -DmaxHeartbeats=4000000 $B/DigestLinksAxioms.lean" > $D/DigestLinks.out 2>&1
echo "== DigestLinks: exit $?, $(( $(date +%s) - t0 )) s"
cat $D/DigestLinks.out
