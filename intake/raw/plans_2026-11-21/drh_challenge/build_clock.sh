#!/bin/sh
# Elaborates ClockSum.lean with `#print axioms` appended, against DRHDoors (compiled by scripts/intake_graph.py into
# .lake/intake_build/). Output: ClockSum.out. Usage (repository root): sh intake/raw/plans_2026-11-21/drh_challenge/build_clock.sh
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-21/drh_challenge
mkdir -p .lake/drh_challenge_scratch
{ cat $D/ClockSum.lean; for n in norm_rem_le summable_rem prod_eq_exp tendsto_prod_of_clockSum lFunction_ne_zero_of_clockSum clockSum_of_deepRHChar everyCharacter_of_clockSums prime_ahead primes_unbounded; do echo "#print axioms RH.ClockSum.$n"; done; } > .lake/drh_challenge_scratch/ClockSumAxioms.lean
t0=$(date +%s)
lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/.lake/intake_build lean .lake/drh_challenge_scratch/ClockSumAxioms.lean" > $D/ClockSum.out 2>&1
echo "== ClockSum: exit $?, $(grep -c 'error' $D/ClockSum.out) error lines, $(( $(date +%s) - t0 )) s"
cat $D/ClockSum.out
