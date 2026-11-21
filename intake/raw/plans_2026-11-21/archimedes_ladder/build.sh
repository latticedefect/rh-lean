#!/bin/sh
# Elaborates ArchimedesLadder.lean (Mathlib only) with `#print axioms` appended. Output: ArchimedesLadder.out.
# Usage (repository root): sh intake/raw/plans_2026-11-21/archimedes_ladder/build.sh
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-21/archimedes_ladder
mkdir -p .lake/archimedes_scratch
{ cat $D/ArchimedesLadder.lean; for n in two_cos_double ladder_of_halving two_cos_pi_div_two_pow triangles_tendsto_pi hexagon_start hexagon_ladder; do echo "#print axioms RH.ArchimedesLadder.$n"; done; } > .lake/archimedes_scratch/ArchimedesLadderAxioms.lean
t0=$(date +%s)
lake env lean .lake/archimedes_scratch/ArchimedesLadderAxioms.lean > $D/ArchimedesLadder.out 2>&1
echo "== ArchimedesLadder: exit $?, $(grep -c 'error' $D/ArchimedesLadder.out) error lines, $(( $(date +%s) - t0 )) s"
cat $D/ArchimedesLadder.out
