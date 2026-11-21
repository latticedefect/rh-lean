#!/bin/sh
# Elaborates ExponentLadder.lean against HeckeTwoTrace compiled in .lake/closed_polynomial_scratch/ (build.sh makes it),
# with `#print axioms` for its theorems appended to a scratch copy (no olean, no seal). Output: ExponentLadder.out.
# Usage (repository root): sh intake/raw/plans_2026-11-21/closed_polynomial/build_exponent.sh
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-21/closed_polynomial
O=.lake/closed_polynomial_scratch
{ cat $D/ExponentLadder.lean; for n in pw_double pw_two pw_three hk_two hk_three hk_sub_pw_two hk_sub_pw_three pw_double_norm pw_photon hk_photon photon_three traces_167 hecke_traces_167 power_sums_167 point_counts_167; do echo "#print axioms RH.ExponentLadder.$n"; done; } > $O/ExponentLadderAxioms.lean
t0=$(date +%s)
lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/$O lean $O/ExponentLadderAxioms.lean" > $D/ExponentLadder.out 2>&1
echo "== ExponentLadder: exit $?, $(grep -c 'error' $D/ExponentLadder.out) error lines, $(( $(date +%s) - t0 )) s"
cat $D/ExponentLadder.out
