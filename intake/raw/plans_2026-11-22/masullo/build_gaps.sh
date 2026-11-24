#!/bin/sh
# Elaborates MasulloGaps.lean with `#print axioms` appended, against RH_GRHWire in .lake/hecke_touch_scratch/ (from
# hecke_touch/build_squash.sh) and the outside tree (.lake/alpo_topshape_scratch/). Output: MasulloGaps.out.
# Usage (repository root): sh intake/raw/plans_2026-11-22/masullo/build_gaps.sh
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-22/masullo
B=.lake/hecke_touch_scratch
P="$PWD/$B:$PWD/.lake/alpo_topshape_scratch:\$LEAN_PATH:$PWD/.lake/intake_build"
[ -f $B/RH_GRHWire.olean ] || sh intake/raw/plans_2026-11-22/hecke_touch/build_squash.sh > /dev/null 2>&1
{ cat $D/MasulloGaps.lean; for n in multipleZeroLines_subset_half multipleZeroLines_finite multipleZeroLines_finite_of_vWin_hyps; do echo "#print axioms RH.MasulloGaps.$n"; done; } > $B/MasulloGapsAxioms.lean
lake env sh -c "LEAN_PATH=$P lean -DmaxHeartbeats=4000000 $B/MasulloGapsAxioms.lean" > $D/MasulloGaps.out 2>&1
echo "== MasulloGaps: exit $?"
cat $D/MasulloGaps.out
