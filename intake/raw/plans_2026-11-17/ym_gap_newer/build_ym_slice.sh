#!/bin/sh
# Compiles the thirteen modules of OpenAI's Yang–Mills submission that `YM.Slice.Hamilton` needs (imported by this
# folder's PlaquetteCell), from rh-lean's own copy intake/raw/yangmills_ym/ (byte-identical to ym_gap's YM/ at
# new-physics@af3335c56a2f), unmodified, at the pin, in import order, into .lake/intake_ym/ (gitignored), beside the eight
# modules of plans_2026-11-11/ym_positivity/build_ym_cluster.sh (the same method). Their imports are Mathlib's and each
# other's.
# Usage (repository root): sh intake/raw/plans_2026-11-17/ym_gap_newer/build_ym_slice.sh
set -e
cd "$(dirname "$0")/../../../.."
SRC=intake/raw/yangmills_ym/submissions/openai-20261028/submission
OUT=.lake/intake_ym
for m in YM/Space/Index YM/Lattice/Site YM/Lattice/Subdivision YM/Gauge/MatrixGroup YM/Lattice/Path YM/Lattice/Faces \
         YM/Wilson/Law YM/Wilson/Symmetry YM/Lattice/Box YM/Lattice/Support YM/Cells/Cut YM/Slice/Levels YM/Slice/Hamilton; do
  mkdir -p "$OUT/$(dirname $m)"
  echo "== $m"
  lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/$OUT lean --root=$SRC -o $OUT/$m.olean -i $OUT/$m.ilean $SRC/$m.lean"
done
