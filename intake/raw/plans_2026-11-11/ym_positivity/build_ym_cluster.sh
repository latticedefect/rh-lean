#!/bin/sh
# Compiles eight files of yang-mills-group/YM @ 55ba9fc36293 (the copy in intake/raw/yangmills_ym/), unmodified, at the
# pin (Lean 4.33.1, Mathlib 0df444a), in import order, into .lake/intake_ym/ (gitignored). Their imports are Mathlib's
# and each other's. Then `test.sh` compiles the wiring file against them.
set -e
cd "$(dirname "$0")/../../../.."
SRC=intake/raw/yangmills_ym/submissions/openai-20261028/submission
OUT=.lake/intake_ym
for m in YM/Analysis/Nonnegative YM/EveryPhase/Vitali YM/Distribution/Tests YM/Hilbert/Kolmogorov \
         YM/Compact/State YM/Paley/Line YM/Paley/Icon YM/Paley/Half; do
  mkdir -p "$OUT/$(dirname $m)"
  echo "== $m"
  lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/$OUT lean --root=$SRC -o $OUT/$m.olean -i $OUT/$m.ilean $SRC/$m.lean"
done
