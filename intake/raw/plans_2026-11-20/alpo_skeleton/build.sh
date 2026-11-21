#!/bin/sh
# Compiles the intake modules Skeleton imports, then Skeleton, with `lake env lean` (no `lake build`, no seal):
# UpperLandau (real_zeros), FamilyDoor (family_door), FamilyUpper (family_upper), StepanovWindows (stepanov_windows),
# HeckeTwoTrace and FamilyJoin (level_join; the Brandt side of the coin doors, fill pass 2), WindowedLandau
# (plans_2026-11-21/windowed_landau; the windowed Landau step N3)
# go into .lake/alpo_skeleton_scratch/ (gitignored) as modules of those names. Skeleton's output goes to Skeleton.out.
# Usage (repository root): sh intake/raw/plans_2026-11-20/alpo_skeleton/build.sh [deps]
#   `deps` (or missing .olean files) rebuilds the seven imported modules first.
set -e
cd "$(dirname "$0")/../../../.."
B=.lake/alpo_skeleton_scratch
D=intake/raw/plans_2026-11-20
mkdir -p $B
one() {
  t0=$(date +%s)
  lake env sh -c "LEAN_PATH=$PWD/$B:\$LEAN_PATH lean --root=$1 -o $B/$2.olean -i $B/$2.ilean $1/$2.lean" > "$3" 2>&1 || { cat "$3"; exit 1; }
  echo "== $2: $(( $(date +%s) - t0 )) s"
}
if [ "$1" = deps ] || [ ! -f $B/FamilyUpper.olean ] || [ ! -f $B/StepanovWindows.olean ] || [ ! -f $B/FamilyJoin.olean ] \
    || [ ! -f $B/WindowedLandau.olean ]; then
  one $D/real_zeros UpperLandau $D/alpo_skeleton/scratch/dep_UpperLandau.out
  one $D/family_door FamilyDoor $D/alpo_skeleton/scratch/dep_FamilyDoor.out
  one $D/family_upper FamilyUpper $D/alpo_skeleton/scratch/dep_FamilyUpper.out
  one $D/stepanov_windows StepanovWindows $D/alpo_skeleton/scratch/dep_StepanovWindows.out
  one $D/level_join HeckeTwoTrace $D/alpo_skeleton/scratch/dep_HeckeTwoTrace.out
  one $D/level_join FamilyJoin $D/alpo_skeleton/scratch/dep_FamilyJoin.out
  one intake/raw/plans_2026-11-21/windowed_landau WindowedLandau $D/alpo_skeleton/scratch/dep_WindowedLandau.out
fi
t0=$(date +%s)
lake env sh -c "LEAN_PATH=$PWD/$B:\$LEAN_PATH lean $D/alpo_skeleton/Skeleton.lean" > $D/alpo_skeleton/Skeleton.out 2>&1 || true
echo "== Skeleton: $(( $(date +%s) - t0 )) s"
cat $D/alpo_skeleton/Skeleton.out
