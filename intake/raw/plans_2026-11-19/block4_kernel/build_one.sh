#!/bin/sh
# Compile one level-4 kernel-block module into .lake/block4_scratch, logging to .lake/block4_scratch/logs/<Mod>.log (used by
# build_par.sh). Run from the repository root: sh intake/raw/plans_2026-11-19/block4_kernel/build_one.sh Mod
R=intake/raw/plans_2026-11-19/block4_kernel
O=.lake/block4_scratch
m=$1
# guard: start only while at least 30% of memory is free (ten 10-row checks at once ran the machine out of memory)
while [ "$(memory_pressure | awk '/free percentage/ {print $5+0}')" -lt 30 ]; do sleep 15; done
t0=$(date +%s)
lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/$O lean -R $R -o $O/KernelBlock4/$m.olean $R/KernelBlock4/$m.lean" > $O/logs/$m.log 2>&1
echo "exit $?" >> $O/logs/$m.log
errs=$(grep -c "error" $O/logs/$m.log)
echo "== $m: $errs error lines, $(( $(date +%s) - t0 )) s"
