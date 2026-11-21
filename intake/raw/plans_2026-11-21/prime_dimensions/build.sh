#!/bin/sh
# Elaborates PrimeDimensions.lean (Mathlib only) with `#print axioms` appended. Output: PrimeDimensions.out.
# Usage (repository root): sh intake/raw/plans_2026-11-21/prime_dimensions/build.sh
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-21/prime_dimensions
mkdir -p .lake/prime_dimensions_scratch
{ cat $D/PrimeDimensions.lean; for n in factorization_prod_prime_pow log_primes_independent angles_independent line_never_closes; do echo "#print axioms RH.PrimeDimensions.$n"; done; } > .lake/prime_dimensions_scratch/PrimeDimensionsAxioms.lean
t0=$(date +%s)
lake env lean .lake/prime_dimensions_scratch/PrimeDimensionsAxioms.lean > $D/PrimeDimensions.out 2>&1
echo "== PrimeDimensions: exit $?, $(grep -c 'error' $D/PrimeDimensions.out) error lines, $(( $(date +%s) - t0 )) s"
cat $D/PrimeDimensions.out
