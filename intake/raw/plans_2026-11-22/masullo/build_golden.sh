#!/bin/sh
# Elaborates GoldenDedekind.lean with `#print axioms` appended, against RH_StoppedHole in .lake/hecke_touch_scratch/ (from
# hecke_touch/build_squash.sh), the lake build (Vendor.Whole.Nov08.GoldenResidue) and the outside tree. Output: GoldenDedekind.out.
# Usage (repository root): sh intake/raw/plans_2026-11-22/masullo/build_golden.sh
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-22/masullo
B=.lake/hecke_touch_scratch
P="$PWD/$B:$PWD/.lake/alpo_topshape_scratch:\$LEAN_PATH:$PWD/.lake/intake_build"
[ -f $B/RH_StoppedHole.olean ] || sh intake/raw/plans_2026-11-22/hecke_touch/build_squash.sh > /dev/null 2>&1
{ cat $D/GoldenDedekind.lean; for n in chi5_isPrimitive analyticAt_zetaL golden_dedekindZeta_zeros_re golden_dedekindZeta_zeros_re_of_vWin_hyps; do echo "#print axioms RH.MasulloGolden.$n"; done; } > $B/GoldenDedekindAxioms.lean
lake env sh -c "LEAN_PATH=$P lean -DmaxHeartbeats=4000000 $B/GoldenDedekindAxioms.lean" > $D/GoldenDedekind.out 2>&1
echo "== GoldenDedekind: exit $?"
cat $D/GoldenDedekind.out
