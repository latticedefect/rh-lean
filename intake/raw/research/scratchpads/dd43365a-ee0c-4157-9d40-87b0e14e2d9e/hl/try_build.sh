#!/bin/zsh
# (run under lockrun.sh: cwd = lean/) generate the ½ chain with my draft patches, build the given targets;
# on failure restore the last good patches and regenerate, so the tree is left consistent.
SP=/private/tmp/claude-501/-Users-tomblackburn-Developer-new-physics-openai-math-lean/dd43365a-ee0c-4157-9d40-87b0e14e2d9e/scratchpad
cp $SP/hl/patches_try.py $SP/hl/patches_snap.py; cp $SP/hl/patches_snap.py scripts/half_lines_patches.py
BOUNDARY_CFG=half_patches python3 scripts/gen_half.py $SP/half_listing_half.txt > $SP/hl/gen.log 2>&1
cat $SP/hl/gen.log | tail -3
lake build "$@" > $SP/hl/build.log 2>&1
rc=$?
if [ $rc -ne 0 ]; then
  echo BUILD FAILED rc=$rc
  cp $SP/hl/patches_good.py scripts/half_lines_patches.py
  BOUNDARY_CFG=half_patches python3 scripts/gen_half.py $SP/half_listing_half.txt > /dev/null 2>&1
else
  echo BUILD OK
  cp $SP/hl/patches_snap.py $SP/hl/patches_good.py
fi
grep -E "^error|error:" $SP/hl/build.log | head -40
