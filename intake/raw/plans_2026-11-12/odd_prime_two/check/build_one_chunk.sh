#!/bin/sh
# One chunk: compile intake/raw/plans_2026-11-12/odd_prime_two/check/chunks/$1.lean into
# .lake/intake_build_oddcheck/$1.olean (gitignored), against OddCheckComp (built by build.sh).
cd "$(dirname "$0")/../../../../.."
D=intake/raw/plans_2026-11-12/odd_prime_two/check
SRC=$D/chunks
OUT=.lake/intake_build_oddcheck
s=$(date +%s)
if lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/$OUT lean --root=$SRC -o $OUT/$1.olean -i $OUT/$1.ilean $SRC/$1.lean" > $OUT/$1.out 2>&1; then r=ok; else r=FAIL; fi
echo "$1 $r $(( $(date +%s) - s )) s" >> $D/build_chunks.log
