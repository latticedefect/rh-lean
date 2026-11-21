#!/bin/sh
# Compiles ExponentLadder and ExponentLevels as modules into .lake/closed_polynomial_scratch/ (gitignored; build.sh makes
# HeckeTwoTrace there), then elaborates ExponentDeficit.lean with `#print axioms` appended (no seal). Output: ExponentDeficit.out.
# Usage (repository root): sh intake/raw/plans_2026-11-21/closed_polynomial/build_deficit.sh
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-21/closed_polynomial
O=.lake/closed_polynomial_scratch
for M in ExponentLadder ExponentLevels; do
  if [ ! -f $O/$M.olean ] || [ $D/$M.lean -nt $O/$M.olean ]; then
    lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/$O lean -R $D -o $O/$M.olean -i $O/$M.ilean $D/$M.lean" > $O/$M.dep.out 2>&1
    echo "== $M: exit $?"
  fi
done
{ cat $D/ExponentDeficit.lean; for n in deficit_eq sum_deficit_eq sum_deficit_eq_points deficitTrace_eq_points weil_lower_iff_deficit deficit_167; do echo "#print axioms RH.ExponentDeficit.$n"; done; } > $O/ExponentDeficitAxioms.lean
t0=$(date +%s)
lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/$O lean $O/ExponentDeficitAxioms.lean" > $D/ExponentDeficit.out 2>&1
echo "== ExponentDeficit: exit $?, $(grep -c 'error' $D/ExponentDeficit.out) error lines, $(( $(date +%s) - t0 )) s"
cat $D/ExponentDeficit.out
