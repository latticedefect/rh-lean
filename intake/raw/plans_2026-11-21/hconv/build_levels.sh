#!/bin/sh
# Elaborates HconvLevels.lean with `#print axioms` appended, against TowerDoors and HconvCore (compiled by
# scripts/intake_graph.py into .lake/intake_build/). Output: HconvLevels.out.
# Usage (repository root): sh intake/raw/plans_2026-11-21/hconv/build_levels.sh
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-21/hconv
mkdir -p .lake/hconv_scratch
{ cat $D/HconvLevels.lean; for n in photon_factor photon_factor_cpow familyPencil_smul tower_hypotheses_of_ramanujanAt tower_door_says_nothing familyPencil_realisation deficitLimit_of_realisation riemannHypothesis_of_realisation riemannHypothesis_of_gram; do echo "#print axioms RH.HconvLevels.$n"; done; } > .lake/hconv_scratch/HconvLevelsAxioms.lean
t0=$(date +%s)
lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/.lake/intake_build lean .lake/hconv_scratch/HconvLevelsAxioms.lean" > $D/HconvLevels.out 2>&1
echo "== HconvLevels: exit $?, $(grep -c 'error' $D/HconvLevels.out) error lines, $(( $(date +%s) - t0 )) s"
cat $D/HconvLevels.out
