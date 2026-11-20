#!/bin/sh
# Compile the level-4 kernel-block modules (KernelBlock4/*.lean) in the order given, into .lake/block4_scratch (gitignored), on
# top of the built Vendor modules. Stops at the first failure. Run from the repository root:
#   sh intake/raw/plans_2026-11-19/block4_kernel/build.sh Mod1 Mod2 ...
R=intake/raw/plans_2026-11-19/block4_kernel
O=.lake/block4_scratch
mkdir -p $O/KernelBlock4
for m in "$@"; do
  t0=$(date +%s)
  out=$(lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/$O lean -R $R -o $O/KernelBlock4/$m.olean $R/KernelBlock4/$m.lean" 2>&1)
  errs=$(printf '%s\n' "$out" | grep -c "error")
  echo "== $m: $errs error lines, $(( $(date +%s) - t0 )) s"
  if [ "$errs" != "0" ]; then printf '%s\n' "$out" | grep -A8 "error" | head -60; exit 1; fi
  printf '%s\n' "$out" | grep -i "warning" | head -5
done
echo "ALL OK"
