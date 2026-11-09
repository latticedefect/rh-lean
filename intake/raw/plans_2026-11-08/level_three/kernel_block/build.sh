#!/bin/sh
# Compile the kernel-block modules (KernelBlock/*.lean) in the order given, into .lake/kernel_block_scratch (gitignored), on top of
# the band port's .lake/band_port_scratch (sh intake/raw/plans_2026-11-08/level_three/band_port/build.sh first). Stops at the first
# failure. Run from the repository root: sh intake/raw/plans_2026-11-08/level_three/kernel_block/build.sh Mod1 Mod2 ...
R=intake/raw/plans_2026-11-08/level_three/kernel_block
O=.lake/kernel_block_scratch
P=.lake/band_port_scratch
mkdir -p $O/KernelBlock
for m in "$@"; do
  t0=$(date +%s)
  out=$(lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/$P:$PWD/$O lean -R $R -o $O/KernelBlock/$m.olean $R/KernelBlock/$m.lean" 2>&1)
  errs=$(printf '%s\n' "$out" | grep -c "error")
  echo "== $m: $errs error lines, $(( $(date +%s) - t0 )) s"
  if [ "$errs" != "0" ]; then printf '%s\n' "$out" | grep -A6 "error" | head -60; exit 1; fi
done
echo "ALL OK"
