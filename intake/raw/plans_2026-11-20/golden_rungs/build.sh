#!/bin/sh
# Compiles one file of this folder with `lake env lean` (no `lake build`, no seal), saving Lean's output beside it as
# <file>.out (scratch files: under scratch/) and the module into .lake/golden_rungs_scratch/ (gitignored).
# H4FoldClock and H4Fold are imported from .lake/intake_build_h4fold/ (plans_2026-11-18/h4_fold/test.sh), E8Block from
# .lake/intake_build_ymnewer/ (plans_2026-11-17/ym_gap_newer/test.sh).
# Usage (repository root): sh intake/raw/plans_2026-11-20/golden_rungs/build.sh [path/to/File.lean]
D=intake/raw/plans_2026-11-20/golden_rungs
O=.lake/golden_rungs_scratch
F=${1:-$D/GoldenRungs.lean}
N=$(basename "$F" .lean)
OUT=$(dirname "$F")/$N.out
mkdir -p $O
t0=$(date +%s)
lake env sh -c "LEAN_PATH=$PWD/.lake/intake_build_h4fold:\$LEAN_PATH:$PWD/.lake/intake_build_ymnewer lean -M 16000 -o $O/$N.olean -i $O/$N.ilean $F" > "$OUT" 2>&1
st=$?
echo "== $N: exit $st, $(grep -c 'error' "$OUT") error lines, $(grep -c 'warning' "$OUT") warning lines, $(( $(date +%s) - t0 )) s"
cat "$OUT"
