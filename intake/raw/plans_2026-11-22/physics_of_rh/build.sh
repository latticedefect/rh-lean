#!/bin/sh
# Elaborates PhysicsOfRH.lean against .lake/alpo_topshape_scratch/ (TopDoor, KerrOfRH and the compiled outside TopShape, from
# plans_2026-11-21/alpo_topshape/build.py and build_kerr.sh) and the lake build. Output: PhysicsOfRH.out.
# Usage (repository root): sh intake/raw/plans_2026-11-22/physics_of_rh/build.sh
cd "$(dirname "$0")/../../../.."
F=intake/raw/plans_2026-11-22/physics_of_rh
t0=$(date +%s)
lake env sh -c "LEAN_PATH=$PWD/.lake/alpo_topshape_scratch:\$LEAN_PATH lean -DmaxHeartbeats=4000000 $F/PhysicsOfRH.lean" > $F/PhysicsOfRH.out 2>&1
echo "== PhysicsOfRH: exit $?, $(( $(date +%s) - t0 )) s"
cat $F/PhysicsOfRH.out
