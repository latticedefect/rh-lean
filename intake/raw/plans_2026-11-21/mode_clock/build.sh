#!/bin/sh
# Elaborates ModeClock.lean (imports only built modules) with `#print axioms` appended. Output: ModeClock.out.
# Usage (repository root): sh intake/raw/plans_2026-11-21/mode_clock/build.sh
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-21/mode_clock
mkdir -p .lake/mode_clock_scratch
{ cat $D/ModeClock.lean; for n in flow_log flow_polar line_iff_unit line_periodic offLine_injective real_iff_ray photon_at_prime periodic_iff_line rh_iff_zeros_clocks flow_wick wick_line_iff wick_real_iff wick_photon flow_partner pair_flow pair_unit pair_periodic offLine_pair; do echo "#print axioms RH.ModeClock.$n"; done; } > .lake/mode_clock_scratch/ModeClockAxioms.lean
t0=$(date +%s)
lake env lean .lake/mode_clock_scratch/ModeClockAxioms.lean > $D/ModeClock.out 2>&1
echo "== ModeClock: exit $?, $(grep -c 'error' $D/ModeClock.out) error lines, $(( $(date +%s) - t0 )) s"
cat $D/ModeClock.out
