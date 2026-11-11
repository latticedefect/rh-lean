#!/bin/sh
# Compiles ../../plans_2026-11-08/dedekind_gaussian/DedekindGaussian.lean at the pin into
# .lake/intake_build/DedekindGaussian.olean (gitignored), so that QiChain.lean can import it. Then `test.sh`.
set -e
cd "$(dirname "$0")/../../../.."
SRC=intake/raw/plans_2026-11-08/dedekind_gaussian
OUT=.lake/intake_build
mkdir -p "$OUT"
lake env lean --root=$SRC -o $OUT/DedekindGaussian.olean -i $OUT/DedekindGaussian.ilean $SRC/DedekindGaussian.lean > /dev/null
echo "built $OUT/DedekindGaussian.olean"
