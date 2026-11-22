#!/bin/sh
# Compiles TopDoor.lean and the record's kerr_of_rh/KerrOfRH.lean into .lake/alpo_topshape_scratch/ (modules TopDoor,
# KerrOfRH), then elaborates TopKerr.lean. Output: TopKerr.out. Usage (repository root):
#   sh intake/raw/plans_2026-11-21/alpo_topshape/build_kerr.sh
set -e
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-21/alpo_topshape
K=intake/raw/plans_2026-11-20/kerr_of_rh
B=.lake/alpo_topshape_scratch
P="$PWD/$B:\$LEAN_PATH"
O="-DmaxHeartbeats=4000000"
[ $B/TopDoor.olean -nt $D/TopDoor.lean ] || lake env sh -c "LEAN_PATH=$P lean $O --root=$D -o $B/TopDoor.olean -i $B/TopDoor.ilean $D/TopDoor.lean" > /dev/null
[ $B/KerrOfRH.olean -nt $K/KerrOfRH.lean ] || lake env sh -c "LEAN_PATH=$P lean $O --root=$K -o $B/KerrOfRH.olean -i $B/KerrOfRH.ilean $K/KerrOfRH.lean" > /dev/null
t0=$(date +%s)
lake env sh -c "LEAN_PATH=$P lean $O $D/TopKerr.lean" > $D/TopKerr.out 2>&1 || true
echo "== TopKerr: $(( $(date +%s) - t0 )) s"
cat $D/TopKerr.out
