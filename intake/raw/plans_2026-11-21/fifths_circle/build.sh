#!/bin/sh
# Elaborates FifthsCircle.lean with `#print axioms` appended, against CrossThread (compiled by scripts/intake_graph.py into
# .lake/intake_build/). Output: FifthsCircle.out. Usage (repository root): sh intake/raw/plans_2026-11-21/fifths_circle/build.sh
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-21/fifths_circle
mkdir -p .lake/fifths_circle_scratch
{ cat $D/FifthsCircle.lean; for n in log_three_div_log_two_irrational fifths_never_land fifths_return pythagorean_comma comma_log_bounds golden_returns golden_return_gap; do echo "#print axioms RH.FifthsCircle.$n"; done; } > .lake/fifths_circle_scratch/FifthsCircleAxioms.lean
t0=$(date +%s)
lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/.lake/intake_build lean .lake/fifths_circle_scratch/FifthsCircleAxioms.lean" > $D/FifthsCircle.out 2>&1
echo "== FifthsCircle: exit $?, $(grep -c 'error' $D/FifthsCircle.out) error lines, $(( $(date +%s) - t0 )) s"
cat $D/FifthsCircle.out
