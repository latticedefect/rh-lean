#!/bin/sh
# Elaborates LevelPencil.lean with `#print axioms` appended (no seal), against HeckeTwoTrace compiled in
# .lake/level_join_scratch/ (plans_2026-11-20/level_join/build.sh). Output: LevelPencil.out.
# Usage (repository root): sh intake/raw/plans_2026-11-21/level_pencil/build.sh
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-21/level_pencil
O=.lake/level_join_scratch
mkdir -p .lake/level_pencil_scratch
{ cat $D/LevelPencil.lean; for n in pencilRHSZ_ge pencilRHSZ_nonneg levelSum_pencil levelSum_one_eq_gz levelSum_pencil_gz levelSum_pencil_nonneg gz_le_of_pencils; do echo "#print axioms RH.LevelPencil.$n"; done; } > .lake/level_pencil_scratch/LevelPencilAxioms.lean
t0=$(date +%s)
lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/$O lean .lake/level_pencil_scratch/LevelPencilAxioms.lean" > $D/LevelPencil.out 2>&1
echo "== LevelPencil: exit $?, $(grep -c 'error' $D/LevelPencil.out) error lines, $(( $(date +%s) - t0 )) s"
cat $D/LevelPencil.out
