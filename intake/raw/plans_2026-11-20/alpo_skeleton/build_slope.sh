#!/bin/sh
# Compiles Slope.lean against the skeleton's compiled modules (.lake/alpo_skeleton_scratch/: Skeleton, Core) and the
# Kerr modules (.lake/intake_build/: Bootstrap, KerrFactor), with `lake env lean`. The skeleton's directory comes first on
# LEAN_PATH, so the module names both directories hold (FamilyDoor, FamilyUpper, HeckeTwoTrace, StepanovWindows,
# UpperLandau) resolve to the skeleton's copies; Bootstrap and KerrFactor import none of them. Output: Slope.out.
# Usage (repository root): sh intake/raw/plans_2026-11-20/alpo_skeleton/build_slope.sh
set -e
cd "$(dirname "$0")/../../../.."
B=.lake/alpo_skeleton_scratch
D=intake/raw/plans_2026-11-20/alpo_skeleton
if [ ! -f $B/Core.olean ] || [ $D/Core.lean -nt $B/Core.olean ] || [ $D/Skeleton.lean -nt $B/Core.olean ]; then
  sh $D/build_core.sh > /dev/null
  t0=$(date +%s)
  lake env sh -c "LEAN_PATH=$PWD/$B:\$LEAN_PATH lean --root=$D -o $B/Core.olean -i $B/Core.ilean $D/Core.lean" > $D/scratch/dep_Core.out 2>&1 || { cat $D/scratch/dep_Core.out; exit 1; }
  echo "== Core (olean): $(( $(date +%s) - t0 )) s"
fi
t0=$(date +%s)
lake env sh -c "LEAN_PATH=$PWD/$B:\$LEAN_PATH:$PWD/.lake/intake_build lean $D/Slope.lean" > $D/Slope.out 2>&1 || true
echo "== Slope: $(( $(date +%s) - t0 )) s"
cat $D/Slope.out
