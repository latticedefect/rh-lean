#!/bin/sh
# Elaborates SpiralTime.lean (imports only built modules) with `#print axioms` appended. Output: SpiralTime.out.
# Usage (repository root): sh intake/raw/plans_2026-11-21/spiral_time/build.sh
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-21/spiral_time
mkdir -p .lake/spiral_time_scratch
{ cat $D/SpiralTime.lean; for n in turn_window turned_nonneg exists_turn riemannHypothesis_of_spiralTransport spiralTransport_iff_rh hstep_succ hlevel_succ halfStep_chain hstep_base riemannHypothesis_of_halfStepTransport halfStepTransport_iff_rh; do echo "#print axioms RH.SpiralTime.$n"; done; } > .lake/spiral_time_scratch/SpiralTimeAxioms.lean
t0=$(date +%s)
lake env lean .lake/spiral_time_scratch/SpiralTimeAxioms.lean > $D/SpiralTime.out 2>&1
echo "== SpiralTime: exit $?, $(grep -c 'error' $D/SpiralTime.out) error lines, $(( $(date +%s) - t0 )) s"
cat $D/SpiralTime.out
