#!/bin/sh
# Rebuild the kernel check of level 3 from scratch, in dependency order, from the repository root. Outputs go to the gitignored
# .lake/band_port_scratch and .lake/kernel_block_scratch. Stops at the first failure. About 10 minutes, most of it the kernel checks
# (CertTest about 4 min, CertData about 1.5 min).
set -e
R=intake/raw/plans_2026-11-08/level_three
sh $R/band_port/build.sh
out=$(lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/.lake/band_port_scratch lean -R $R/band_port -o .lake/band_port_scratch/Scalars.olean $R/band_port/Scalars.lean" 2>&1)
if printf '%s\n' "$out" | grep -q "error"; then printf '%s\n' "$out" | grep -A6 error | head -40; exit 1; fi
echo "== Scalars ok"
sh $R/kernel_block/build.sh Poly Series Defs Glue FarFloor Expand HalfWidth XExpand Ball LevelSmall MinorantData Minorant Moments Cert CertData
for m in CertTest CertReal; do
  t0=$(date +%s)
  out=$(lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/.lake/band_port_scratch:$PWD/.lake/kernel_block_scratch lean -R $R/kernel_block -o .lake/kernel_block_scratch/$m.olean $R/kernel_block/$m.lean" 2>&1)
  if printf '%s\n' "$out" | grep -q "error"; then printf '%s\n' "$out" | grep -A6 error | head -40; exit 1; fi
  echo "== $m ok, $(( $(date +%s) - t0 )) s"
done
sh $R/kernel_block/build.sh LevelThree
