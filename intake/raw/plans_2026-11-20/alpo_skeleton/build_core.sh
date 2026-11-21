#!/bin/sh
# Compiles Skeleton.lean into .lake/alpo_skeleton_scratch/Skeleton.olean (module `Skeleton`), then Core.lean, with
# `lake env lean` (no `lake build`, no seal). Core's output goes to Core.out.
# Usage (repository root): sh intake/raw/plans_2026-11-20/alpo_skeleton/build_core.sh [deps]
#   `deps` first runs `build.sh deps` (the seven modules Skeleton imports).
set -e
cd "$(dirname "$0")/../../../.."
B=.lake/alpo_skeleton_scratch
D=intake/raw/plans_2026-11-20
mkdir -p $B
if [ "$1" = deps ] || [ ! -f $B/FamilyJoin.olean ]; then
  sh $D/alpo_skeleton/build.sh deps > /dev/null
fi
if [ "$1" = deps ] || [ ! -f $B/Skeleton.olean ] || [ $D/alpo_skeleton/Skeleton.lean -nt $B/Skeleton.olean ]; then
  t0=$(date +%s)
  lake env sh -c "LEAN_PATH=$PWD/$B:\$LEAN_PATH lean --root=$D/alpo_skeleton -o $B/Skeleton.olean -i $B/Skeleton.ilean $D/alpo_skeleton/Skeleton.lean" > $D/alpo_skeleton/scratch/dep_Skeleton.out 2>&1 || { cat $D/alpo_skeleton/scratch/dep_Skeleton.out; exit 1; }
  echo "== Skeleton (olean): $(( $(date +%s) - t0 )) s"
fi
t0=$(date +%s)
lake env sh -c "LEAN_PATH=$PWD/$B:\$LEAN_PATH lean $D/alpo_skeleton/Core.lean" > $D/alpo_skeleton/Core.out 2>&1 || true
echo "== Core: $(( $(date +%s) - t0 )) s"
cat $D/alpo_skeleton/Core.out
