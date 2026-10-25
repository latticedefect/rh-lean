#!/bin/zsh
# (under lockrun.sh, cwd = lean/) the energy copy at betaLine + the ½ chain's terminal certificate through it.
SP=/private/tmp/claude-501/-Users-tomblackburn-Developer-new-physics-openai-math-lean/dd43365a-ee0c-4157-9d40-87b0e14e2d9e/scratchpad
cp $SP/hl/patches_try.py $SP/hl/patches_snap.py
cp $SP/hl/patches_snap.py scripts/half_lines_patches.py
rm -rf OAI/Bridge/HalfLinesEnergy
BOUNDARY_CFG=half_lines_patches python3 scripts/gen_half.py $SP/half_lines_energy_listing.txt > $SP/hl/gen_energy.log 2>&1
BOUNDARY_CFG=half_patches python3 scripts/gen_half.py $SP/half_listing_half.txt > $SP/hl/gen.log 2>&1
tail -2 $SP/hl/gen_energy.log $SP/hl/gen.log
lake build "$@" > $SP/hl/build.log 2>&1
rc=$?
if [ $rc -ne 0 ]; then
  echo BUILD FAILED rc=$rc
  cp $SP/hl/patches_good.py scripts/half_lines_patches.py
  BOUNDARY_CFG=half_patches python3 scripts/gen_half.py $SP/half_listing_half.txt > /dev/null 2>&1
  rm -rf $SP/hl/energy_failed; mv OAI/Bridge/HalfLinesEnergy $SP/hl/energy_failed
else
  echo BUILD OK
  cp $SP/hl/patches_snap.py $SP/hl/patches_good.py
fi
grep -E "error:" $SP/hl/build.log | head -40
