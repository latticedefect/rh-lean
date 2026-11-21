#!/bin/sh
# Elaborates GeometricClock.lean (imports only Mathlib) with `#print axioms` appended. Output: GeometricClock.out.
# Usage (repository root): sh intake/raw/plans_2026-11-21/geometric_clock/build.sh
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-21/geometric_clock
mkdir -p .lake/geometric_clock_scratch
{ cat $D/GeometricClock.lean; for n in twist_sums_bounded twist_clockSum_converges satA_add_satB satA_mul_satB ramanujan_on_circle level_deepRH photon_clockSum_diverges level_photon_diverges no_single_frobenius; do echo "#print axioms RH.GeometricClock.$n"; done; } > .lake/geometric_clock_scratch/GeometricClockAxioms.lean
t0=$(date +%s)
lake env lean .lake/geometric_clock_scratch/GeometricClockAxioms.lean > $D/GeometricClock.out 2>&1
echo "== GeometricClock: exit $?, $(grep -c 'error' $D/GeometricClock.out) error lines, $(( $(date +%s) - t0 )) s"
cat $D/GeometricClock.out
