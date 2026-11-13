#!/bin/sh
# Compiles CertTower.lean (this folder) and ../../plans_2026-11-11/ym_dictionary/FiniteMassGap.lean (unmodified) at the
# pin as modules `CertTower` and `FiniteMassGap` into .lake/intake_build_btower/ (gitignored), one Lean process at a
# time, saving CertTower's output as CertTower.out. Then `test.sh CertTowerGap` compiles the wiring file against them.
# Usage (repository root): sh intake/raw/plans_2026-11-12/brandt_tower/build.sh
set -e
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-12/brandt_tower
Y=intake/raw/plans_2026-11-11/ym_dictionary
OUT=.lake/intake_build_btower
mkdir -p "$OUT"
lake env lean --root=$D -o $OUT/CertTower.olean -i $OUT/CertTower.ilean $D/CertTower.lean > $D/CertTower.out 2>&1 \
  || { cat $D/CertTower.out; exit 1; }
cat $D/CertTower.out
lake env lean --root=$Y -o $OUT/FiniteMassGap.olean -i $OUT/FiniteMassGap.ilean $Y/FiniteMassGap.lean > /dev/null
echo "built $OUT/CertTower.olean $OUT/FiniteMassGap.olean"
