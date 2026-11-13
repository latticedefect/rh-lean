#!/bin/sh
# Compiles ChiZeroFamily.lean at the pin into .lake/intake_build_wck/ChiZeroFamily.olean (gitignored), against the
# intake module DedekindGaussian in .lake/intake_build/, so that WeilCriterionK.lean can import it. Then `test.sh`.
set -e
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-12/weil_criterion_k
OUT=.lake/intake_build_wck
mkdir -p "$OUT"
lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/.lake/intake_build lean --root=$D -o $OUT/ChiZeroFamily.olean -i $OUT/ChiZeroFamily.ilean $D/ChiZeroFamily.lean" > /dev/null
echo "built $OUT/ChiZeroFamily.olean"
