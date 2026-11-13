#!/bin/sh
# Kernel-checks the chunks of the odd-sector certificate (chunks/chunk_names.txt) with at most 3 Lean processes, each
# into .lake/intake_build_oddcheck/<chunk>.olean (gitignored), against OddCheckComp (built by build.sh).
# Logs one line per chunk to build_chunks.log.
# Usage (repository root): sh intake/raw/plans_2026-11-12/odd_prime_two/check/build_chunks.sh
cd "$(dirname "$0")/../../../../.."
D=intake/raw/plans_2026-11-12/odd_prime_two/check
LOG=$D/build_chunks.log
: > $LOG
s=$(date +%s)
xargs -P 3 -n 1 sh $D/build_one_chunk.sh < $D/chunks/chunk_names.txt
echo "done: $(grep -c ' ok ' $LOG) ok, $(grep -c FAIL $LOG) failed, $(( $(date +%s) - s )) s wall" >> $LOG
