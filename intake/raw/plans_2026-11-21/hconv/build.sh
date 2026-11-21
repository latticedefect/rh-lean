#!/bin/sh
# Elaborates HconvCore.lean with `#print axioms` appended (no seal), against FirstRung and LatchClose compiled in
# .lake/level_join_scratch/ (plans_2026-11-20/level_join). Output: HconvCore.out.
# Usage (repository root): sh intake/raw/plans_2026-11-21/hconv/build.sh
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-21/hconv
O=.lake/level_join_scratch
mkdir -p .lake/hconv_scratch
{ cat $D/HconvCore.lean; for n in hconv_iff_ramanujanAt hconv_iff_rh hconv_iff_coin_pays hconv_two_of_lt_five pointValue_not_hconv intertwining_hconv_rh; do echo "#print axioms RH.HconvCore.$n"; done; } > .lake/hconv_scratch/HconvCoreAxioms.lean
t0=$(date +%s)
lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/$O lean .lake/hconv_scratch/HconvCoreAxioms.lean" > $D/HconvCore.out 2>&1
echo "== HconvCore: exit $?, $(grep -c 'error' $D/HconvCore.out) error lines, $(( $(date +%s) - t0 )) s"
cat $D/HconvCore.out
