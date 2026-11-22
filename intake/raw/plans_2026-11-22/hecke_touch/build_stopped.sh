#!/bin/sh
# Builds the chain (build_deepequiv.sh, unless --skip-chain), compiles DeepEquiv.lean to
# .lake/hecke_touch_scratch/RH_DeepEquiv.olean, then elaborates StoppedHole.lean with `#print axioms` appended.
# Output: StoppedHole.out. Usage (repository root): sh intake/raw/plans_2026-11-22/hecke_touch/build_stopped.sh
cd "$(dirname "$0")/../../../.."
H=intake/raw/plans_2026-11-22/hecke_touch
B=.lake/hecke_touch_scratch
P="$PWD/$B:$PWD/.lake/alpo_topshape_scratch:\$LEAN_PATH"
[ "$1" = "--skip-chain" ] || sh $H/build_deepequiv.sh > /dev/null 2>&1
t0=$(date +%s)
cp $H/DeepEquiv.lean $B/RH_DeepEquiv.lean
lake env sh -c "LEAN_PATH=$P lean -DmaxHeartbeats=4000000 --root=$B -o $B/RH_DeepEquiv.olean $B/RH_DeepEquiv.lean" > /dev/null 2>&1
echo "== RH_DeepEquiv olean: exit $?"
{ cat $H/StoppedHole.lean; for n in pix_norm flowPix_tendsto_pix psiLittleO_iff_uniformStop flowPix_bound flowPix_tendsto_fixed deepRH_iff_uniformStop deepRH_iff_uniformStop_of_vWin_hyps; do echo "#print axioms RH.StoppedHole.$n"; done; } > $B/StoppedHoleAxioms.lean
lake env sh -c "LEAN_PATH=$P lean -DmaxHeartbeats=4000000 $B/StoppedHoleAxioms.lean" > $H/StoppedHole.out 2>&1
echo "== StoppedHole: exit $?, $(( $(date +%s) - t0 )) s"
cat $H/StoppedHole.out
