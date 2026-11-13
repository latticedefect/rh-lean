#!/bin/sh
# The full build of this folder, in dependency order, into .lake/intake_build_oddcheck/ (gitignored): the definitions,
# the checker, the 81 chunks (build_chunks.sh, at most 3 Lean processes), the soundness files and the cover.
# Each module's Lean output is saved beside it as <Module>.out; build_all.log records the times.
# Usage (repository root): sh intake/raw/plans_2026-11-12/odd_prime_two/check/build_all.sh
set -e
cd "$(dirname "$0")/../../../../.."
D=intake/raw/plans_2026-11-12/odd_prime_two/check
LOG=$D/build_all.log
: > $LOG
t0=$(date +%s)
step() { s=$(date +%s); sh $D/build.sh $1 > /dev/null; echo "$1 ok $(( $(date +%s) - s )) s" >> $LOG; }
step OddCertDefs
step OddCheckComp
s=$(date +%s); sh $D/build_chunks.sh; tail -1 $D/build_chunks.log >> $LOG
grep -q ", 0 failed" $D/build_chunks.log
step OddK0
step OddCheckSound
step OddCoverCore
step OddCover
echo "all: $(( $(date +%s) - t0 )) s wall" >> $LOG
