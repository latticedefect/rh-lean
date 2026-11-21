#!/bin/sh
# Elaborates TowerCycle.lean with `#print axioms` appended, against CrossThread (compiled by scripts/intake_graph.py into
# .lake/intake_build/) and IcosianTower (compiled by plans_2026-11-21/icosian_tower/build.sh into .lake/icosian_tower_scratch/).
# Output: TowerCycle.out. Usage (repository root): sh intake/raw/plans_2026-11-21/cross_thread/build_tower.sh
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-21/cross_thread
mkdir -p .lake/cross_thread_scratch
{ cat $D/TowerCycle.lean; for n in tower_cycle tower_cycle_dvd; do echo "#print axioms RH.TowerCycle.$n"; done; } > .lake/cross_thread_scratch/TowerCycleAxioms.lean
t0=$(date +%s)
lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/.lake/intake_build:$PWD/.lake/icosian_tower_scratch lean .lake/cross_thread_scratch/TowerCycleAxioms.lean" > $D/TowerCycle.out 2>&1
echo "== TowerCycle: exit $?, $(grep -c 'error' $D/TowerCycle.out) error lines, $(( $(date +%s) - t0 )) s"
cat $D/TowerCycle.out
