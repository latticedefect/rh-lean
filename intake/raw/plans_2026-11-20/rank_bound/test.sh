#!/bin/sh
# Compiles the intake module this folder imports, then RankBound, with `lake env lean` (no `lake build`, no seal):
# GzAuxiliary (plans_2026-11-20/gz_auxiliary) goes into .lake/intake_build_nov20/ (gitignored) as a module of that name, so
# RankBound can import it; then scratch/axioms.lean prints the axioms of the final theorems into axioms.out.
# Usage (repository root): sh intake/raw/plans_2026-11-20/rank_bound/test.sh [deps]
#   with `deps` it rebuilds the imported module first.
set -e
cd "$(dirname "$0")/../../../.."
B=.lake/intake_build_nov20
D=intake/raw/plans_2026-11-20
mkdir -p $B
one() { LEAN_NUM_THREADS=4 lake env sh -c "LEAN_PATH=$PWD/$B:\$LEAN_PATH lean --root=$D/$1 -o $B/$2.olean -i $B/$2.ilean $D/$1/$2.lean"; }
if [ "$1" = deps ] || [ ! -f $B/GzAuxiliary.olean ]; then
  one gz_auxiliary GzAuxiliary
fi
one rank_bound RankBound > $D/rank_bound/RankBound.out 2>&1 || { cat $D/rank_bound/RankBound.out; exit 1; }
cat $D/rank_bound/RankBound.out
LEAN_NUM_THREADS=4 lake env sh -c "LEAN_PATH=$PWD/$B:\$LEAN_PATH lean $D/rank_bound/scratch/axioms.lean" > $D/rank_bound/axioms.out 2>&1
cat $D/rank_bound/axioms.out
