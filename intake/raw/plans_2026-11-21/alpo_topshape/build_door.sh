#!/bin/sh
# Elaborates TopDoor.lean against .lake/alpo_topshape_scratch/ (built by build.py) and this repository's lake build
# (Vendor.Whole.Nov20.AlpoClose). Output: TopDoor.out. Usage (repository root):
#   sh intake/raw/plans_2026-11-21/alpo_topshape/build_door.sh
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-21/alpo_topshape
t0=$(date +%s)
lake env sh -c "LEAN_PATH=$PWD/.lake/alpo_topshape_scratch:\$LEAN_PATH lean -DmaxHeartbeats=4000000 $D/TopDoor.lean" > $D/TopDoor.out 2>&1
echo "== TopDoor: exit $?, $(( $(date +%s) - t0 )) s"
cat $D/TopDoor.out
