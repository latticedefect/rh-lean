#!/bin/sh
# Elaborates DRHDoors.lean (imports only built modules) with `#print axioms` appended. Output: DRHDoors.out.
# Usage (repository root): sh intake/raw/plans_2026-11-21/drh_challenge/build.sh
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-21/drh_challenge
mkdir -p .lake/drh_scratch
{ cat $D/DRHDoors.lean; for n in exists_LFunction_ne_zero_on_line exists_ne_zero_limit riemannHypothesis_of_deepRHZeta primeSeriesRight_of_ne_zero_limit primeSeriesRight_of_deepRHChar lFunction_ne_zero_of_primeSeriesRight one_sub_prime_cpow_ne_zero trivChar_ne_zero_of_deepRHZeta everyCharacter_of_deepRH; do echo "#print axioms RH.DRHDoors.$n"; done; } > .lake/drh_scratch/DRHDoorsAxioms.lean
t0=$(date +%s)
lake env lean .lake/drh_scratch/DRHDoorsAxioms.lean > $D/DRHDoors.out 2>&1
echo "== DRHDoors: exit $?, $(grep -c 'error' $D/DRHDoors.out) error lines, $(( $(date +%s) - t0 )) s"
cat $D/DRHDoors.out
