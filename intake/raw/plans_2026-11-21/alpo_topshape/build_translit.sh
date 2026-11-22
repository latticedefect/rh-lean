#!/bin/sh
# Elaborates Translit.lean against the skeleton's modules (.lake/alpo_skeleton_scratch/) and the compiled outside tree
# (.lake/alpo_topshape_scratch/). Output: Translit.out. Usage (repository root):
#   sh intake/raw/plans_2026-11-21/alpo_topshape/build_translit.sh
cd "$(dirname "$0")/../../../.."
T=intake/raw/plans_2026-11-21/alpo_topshape
t0=$(date +%s)
lake env sh -c "LEAN_PATH=$PWD/.lake/alpo_skeleton_scratch:$PWD/.lake/alpo_topshape_scratch:\$LEAN_PATH lean -DmaxHeartbeats=4000000 $T/Translit.lean" > $T/Translit.out 2>&1
echo "== Translit: exit $?, $(( $(date +%s) - t0 )) s"
cat $T/Translit.out
