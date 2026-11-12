#!/bin/sh
# Kernel-checks the 31 chunks (496 pieces) of the PFLevelK 4 certificate in parallel (14 processes), each into
# .lake/intake_build/<chunk>.olean (gitignored), against CheckComp built by build_check.sh. Logs one time per chunk.
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-11/qi_level_four
LOG=$D/build_chunks.log
: > $LOG
xargs -P 14 -n 1 sh $D/build_one_chunk.sh < $D/chunks/chunk_names.txt
echo "done: $(grep -c ' ok ' $LOG) ok, $(grep -c FAIL $LOG) failed" >> $LOG
