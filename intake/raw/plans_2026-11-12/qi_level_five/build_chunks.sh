#!/bin/sh
# Kernel-checks the chunks of the PFLevelK 5 certificate (chunks/chunk_names.txt) in parallel (5 processes), each into
# .lake/intake_build/<chunk>.olean (gitignored), against CheckComp5 (built by scripts/intake_graph.py build).
# Logs one line per chunk to build_chunks.log. Usage (repository root): sh intake/raw/plans_2026-11-12/qi_level_five/build_chunks.sh
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-12/qi_level_five
LOG=$D/build_chunks.log
: > $LOG
xargs -P 5 -n 1 sh $D/build_one_chunk.sh < $D/chunks/chunk_names.txt
echo "done: $(grep -c ' ok ' $LOG) ok, $(grep -c FAIL $LOG) failed" >> $LOG
