#!/bin/sh
# Compiles Slope.lean into .lake/alpo_skeleton_scratch/Slope.olean when it is missing or older than its sources, then
# Lift.lean, with `lake env lean` (skeleton modules first on LEAN_PATH, the Kerr modules of .lake/intake_build/ last, as in
# build_slope.sh). Output: Lift.out. Usage (repository root): sh intake/raw/plans_2026-11-20/alpo_skeleton/build_lift.sh
set -e
cd "$(dirname "$0")/../../../.."
B=.lake/alpo_skeleton_scratch
D=intake/raw/plans_2026-11-20/alpo_skeleton
P="$PWD/$B:\$LEAN_PATH:$PWD/.lake/intake_build"
if [ ! -f $B/Slope.olean ] || [ $D/Slope.lean -nt $B/Slope.olean ] || [ $D/Core.lean -nt $B/Slope.olean ]; then
  sh $D/build_slope.sh > /dev/null
  t0=$(date +%s)
  lake env sh -c "LEAN_PATH=$P lean --root=$D -o $B/Slope.olean -i $B/Slope.ilean $D/Slope.lean" > $D/scratch/dep_Slope.out 2>&1 || { cat $D/scratch/dep_Slope.out; exit 1; }
  echo "== Slope (olean): $(( $(date +%s) - t0 )) s"
fi
t0=$(date +%s)
lake env sh -c "LEAN_PATH=$P lean $D/Lift.lean" > $D/Lift.out 2>&1 || true
echo "== Lift: $(( $(date +%s) - t0 )) s"
cat $D/Lift.out
