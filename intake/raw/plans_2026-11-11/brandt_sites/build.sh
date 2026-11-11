#!/bin/sh
# Compiles ../vitali_leeyang/VitaliLeeYang.lean at the pin into .lake/intake_build/VitaliLeeYang.olean (gitignored), so
# that BrandtSites.lean can import it. Then `test.sh` compiles BrandtSites.lean against it.
set -e
cd "$(dirname "$0")/../../../.."
SRC=intake/raw/plans_2026-11-11/vitali_leeyang
OUT=.lake/intake_build
mkdir -p "$OUT"
lake env lean --root=$SRC -o $OUT/VitaliLeeYang.olean -i $OUT/VitaliLeeYang.ilean $SRC/VitaliLeeYang.lean > /dev/null
echo "built $OUT/VitaliLeeYang.olean"
