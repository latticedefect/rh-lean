#!/bin/sh
# Compiles the alpo skeleton's Core.lean into .lake/alpo_skeleton_scratch/Core.olean (module `Core`), then IwasawaNode.lean,
# with `lake env lean` (no `lake build`). Needs Skeleton.olean (intake/raw/plans_2026-11-20/alpo_skeleton/build.sh).
# Usage (repository root): sh intake/raw/plans_2026-11-21/iwasawa_node/build.sh
set -e
cd "$(dirname "$0")/../../../.."
B=.lake/alpo_skeleton_scratch
A=intake/raw/plans_2026-11-20/alpo_skeleton
[ -f $B/Skeleton.olean ] || sh $A/build.sh
t0=$(date +%s)
lake env sh -c "LEAN_PATH=$PWD/$B:\$LEAN_PATH lean --root=$A -o $B/Core.olean -i $B/Core.ilean $A/Core.lean" > intake/raw/plans_2026-11-21/iwasawa_node/dep_Core.out 2>&1 || { cat intake/raw/plans_2026-11-21/iwasawa_node/dep_Core.out; exit 1; }
echo "== Core (olean): $(( $(date +%s) - t0 )) s"
t0=$(date +%s)
lake env sh -c "LEAN_PATH=$PWD/$B:\$LEAN_PATH lean intake/raw/plans_2026-11-21/iwasawa_node/IwasawaNode.lean" > intake/raw/plans_2026-11-21/iwasawa_node/IwasawaNode.out 2>&1 || true
echo "== IwasawaNode: $(( $(date +%s) - t0 )) s"
cat intake/raw/plans_2026-11-21/iwasawa_node/IwasawaNode.out
