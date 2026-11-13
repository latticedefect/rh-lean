#!/bin/sh
# Compiles this folder's 53 thesis modules (RiemannHypothesis.*, RHWindow.*) at the pin, in the order of order.txt, into
# .lake/intake_thesis/ (gitignored), with this folder as the root. A module whose .olean is newer than its source is skipped.
# The intake files that import these modules (scripts/intake_modules.tsv rows with search = `thesis`) find them there.
# Usage (repository root): sh intake/raw/plans_2026-11-12/thesis_unit11_layout/build.sh
set -e
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-12/thesis_unit11_layout
O=.lake/intake_thesis
mkdir -p $O/log
for m in $(cat $D/order.txt); do
  p=$(echo $m | tr . /)
  if [ -f $O/$p.olean ] && [ $O/$p.olean -nt $D/$p.lean ]; then echo "up to date  $m"; continue; fi
  mkdir -p $O/$(dirname $p)
  t0=$(date +%s)
  lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/$O lean --root=$D -o $O/$p.olean -i $O/$p.ilean $D/$p.lean" > $O/log/$m.txt 2>&1 \
    || { rm -f $O/$p.olean $O/$p.ilean; echo "FAILED      $m (log $O/log/$m.txt)"; exit 1; }
  echo "built       $m ($(( $(date +%s) - t0 )) s)"
done
echo "all $(wc -l < $D/order.txt | tr -d ' ') modules in $O"
