#!/bin/sh
# Compiles IcosianTower.lean into .lake/icosian_tower_scratch/IcosianTower.olean (module `IcosianTower`), then
# TowerDilation.lean against it and the sealed Vendor modules, with `lake env lean`. Output: IcosianTower.out, TowerDilation.out.
# Usage (repository root): sh intake/raw/plans_2026-11-21/icosian_tower/build.sh
set -e
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-21/icosian_tower
O=.lake/icosian_tower_scratch
mkdir -p $O
t0=$(date +%s)
lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/$O lean -R $D -o $O/IcosianTower.olean -i $O/IcosianTower.ilean $D/IcosianTower.lean" > $D/IcosianTower.out 2>&1 || { cat $D/IcosianTower.out; exit 1; }
echo "== IcosianTower: $(( $(date +%s) - t0 )) s"
t0=$(date +%s)
lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/$O lean $D/TowerDilation.lean" > $D/TowerDilation.out 2>&1 || true
echo "== TowerDilation: $(( $(date +%s) - t0 )) s"
cat $D/TowerDilation.out
