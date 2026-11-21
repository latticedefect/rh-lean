#!/bin/sh
# Compiles LevelZ against the alpo skeleton's compiled modules (.lake/alpo_skeleton_scratch/, built by
# intake/raw/plans_2026-11-20/alpo_skeleton/build.sh), with `lake env lean`. Output: LevelZ.out.
# Usage (repository root): sh intake/raw/plans_2026-11-21/level_z/build.sh
set -e
cd "$(dirname "$0")/../../../.."
B=.lake/alpo_skeleton_scratch
[ -f $B/Skeleton.olean ] || sh intake/raw/plans_2026-11-20/alpo_skeleton/build.sh
t0=$(date +%s)
lake env sh -c "LEAN_PATH=$PWD/$B:\$LEAN_PATH lean intake/raw/plans_2026-11-21/level_z/LevelZ.lean" > intake/raw/plans_2026-11-21/level_z/LevelZ.out 2>&1 || true
echo "== LevelZ: $(( $(date +%s) - t0 )) s"
cat intake/raw/plans_2026-11-21/level_z/LevelZ.out
t0=$(date +%s)
lake env sh -c "LEAN_PATH=$PWD/$B:\$LEAN_PATH lean intake/raw/plans_2026-11-21/level_z/ProfileZ.lean" > intake/raw/plans_2026-11-21/level_z/ProfileZ.out 2>&1 || true
echo "== ProfileZ: $(( $(date +%s) - t0 )) s"
cat intake/raw/plans_2026-11-21/level_z/ProfileZ.out
