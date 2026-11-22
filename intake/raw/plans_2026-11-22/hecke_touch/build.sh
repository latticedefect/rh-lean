#!/bin/sh
# Elaborates HeckeTouch.lean against LatticeClasses (.lake/intake_build_ymnewer/, from plans_2026-11-17/ym_gap_newer) and
# the lake build (Vendor.Whole.Nov16.TouchStep). Output: HeckeTouch.out.
# Usage (repository root): sh intake/raw/plans_2026-11-22/hecke_touch/build.sh
cd "$(dirname "$0")/../../../.."
H=intake/raw/plans_2026-11-22/hecke_touch
t0=$(date +%s)
lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/.lake/intake_build_ymnewer lean $H/HeckeTouch.lean" > $H/HeckeTouch.out 2>&1
echo "== HeckeTouch: exit $?, $(( $(date +%s) - t0 )) s"
cat $H/HeckeTouch.out
