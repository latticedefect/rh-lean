#!/bin/sh
# Compiles ThetaLifts.lean into .lake/theta_lifts_scratch/ThetaLifts.olean (module `ThetaLifts`) against LatticeClasses
# (.lake/intake_build_ymnewer/, from plans_2026-11-17/ym_gap_newer) and Vendor.Whole.Nov19.BoundGivesHeat, then
# ThetaEveryLevel.lean against it and FLTRamanujanLevels (.lake/intake_build_fltram/ with .lake/intake_build_bram/, from
# plans_2026-11-19/flt_ramanujan and plans_2026-11-16/brandt_ramanujan), all with `lake env lean`.
# Output: ThetaLifts.out, ThetaEveryLevel.out.
# Usage (repository root): sh intake/raw/plans_2026-11-21/theta_lifts/build.sh
set -e
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-21/theta_lifts
O=.lake/theta_lifts_scratch
mkdir -p $O
P="$PWD/$O:$PWD/.lake/intake_build_fltram:$PWD/.lake/intake_build_bram"
t0=$(date +%s)
lake env sh -c "LEAN_PATH=$P:\$LEAN_PATH:$PWD/.lake/intake_build_ymnewer lean -R $D -o $O/ThetaLifts.olean -i $O/ThetaLifts.ilean $D/ThetaLifts.lean" > $D/ThetaLifts.out 2>&1 || { cat $D/ThetaLifts.out; exit 1; }
echo "== ThetaLifts: $(( $(date +%s) - t0 )) s"
cat $D/ThetaLifts.out
t0=$(date +%s)
lake env sh -c "LEAN_PATH=$P:\$LEAN_PATH:$PWD/.lake/intake_build_ymnewer lean -M 30000 $D/ThetaEveryLevel.lean" > $D/ThetaEveryLevel.out 2>&1 || true
echo "== ThetaEveryLevel: $(( $(date +%s) - t0 )) s"
cat $D/ThetaEveryLevel.out
