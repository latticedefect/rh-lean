#!/bin/sh
# Elaborates TowerDoors.lean with `#print axioms` appended, against the intake modules scripts/intake_graph.py compiles into
# .lake/intake_build/ (LatticeClasses, HconvCore, FirstRung, LatchClose). No seal. Output: TowerDoors.out.
# Usage (repository root): sh intake/raw/plans_2026-11-21/tower_doors/build.sh
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-21/tower_doors
mkdir -p .lake/tower_doors_scratch
{ cat $D/TowerDoors.lean; for n in familyPencil_nonneg riemannHypothesis_of_tower deficitLimit_of_tower tower_input_iff_rh IcosianIwasawa.totalMass_eq riemannHypothesis_of_icosian_tower; do echo "#print axioms RH.TowerDoors.$n"; done; } > .lake/tower_doors_scratch/TowerDoorsAxioms.lean
t0=$(date +%s)
lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/.lake/intake_build lean .lake/tower_doors_scratch/TowerDoorsAxioms.lean" > $D/TowerDoors.out 2>&1
echo "== TowerDoors: exit $?, $(grep -c 'error' $D/TowerDoors.out) error lines, $(( $(date +%s) - t0 )) s"
cat $D/TowerDoors.out
