#!/bin/sh
# Compiles CheckComp.lean as a module into .lake/intake_build/ (gitignored).
set -e
cd "$(dirname "$0")/../../../.."
SRC=intake/raw/plans_2026-11-11/qi_level_four
OUT=.lake/intake_build
mkdir -p "$OUT"
lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/$OUT lean --root=$SRC -o $OUT/CheckComp.olean -i $OUT/CheckComp.ilean $SRC/CheckComp.lean"
echo "built $OUT/CheckComp.olean"
