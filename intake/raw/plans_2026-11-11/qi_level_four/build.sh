#!/bin/sh
# Compiles LevelFour.lean as a module into .lake/intake_build/ (gitignored), against the DedekindGaussian module built by
# ../qi_chain/build.sh, so that Lift.lean can import it. Then `test_lift.sh`.
set -e
cd "$(dirname "$0")/../../../.."
SRC=intake/raw/plans_2026-11-11/qi_level_four
OUT=.lake/intake_build
lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/$OUT lean --root=$SRC -o $OUT/LevelFour.olean -i $OUT/LevelFour.ilean $SRC/LevelFour.lean" > /dev/null
echo "built $OUT/LevelFour.olean"
