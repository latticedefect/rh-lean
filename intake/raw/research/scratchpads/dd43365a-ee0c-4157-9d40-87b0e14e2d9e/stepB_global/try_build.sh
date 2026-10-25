#!/bin/zsh
# Run under lockrun.sh (cwd = lean/). Regenerate step B with the current descB_patches.py, build step B and DescentBMotive.
# On failure: restore the previous step-B tree (backup) and rebuild it, so the tree builds when the lock is released.
SP=/private/tmp/claude-501/-Users-tomblackburn-Developer-new-physics-openai-math-lean/dd43365a-ee0c-4157-9d40-87b0e14e2d9e/scratchpad
OUT=$SP/stepB_global/build_$(date +%H%M%S).txt
BK=$SP/stepB_global/backup_last
rm -rf $BK && mkdir -p $BK && rsync -a OAI/Bridge/DescentB/ $BK/DescentB/
BOUNDARY_CFG=descB_patches python3 scripts/gen_half.py $SP/half_listing.txt > $OUT.gen 2>&1 || { echo GENFAIL; cat $OUT.gen; exit 1; }
mods=(); for f in $(find OAI/Bridge/DescentB -name '*.lean'); do m=${f%.lean}; mods+=(${m//\//.}); done
lake build $mods OAI.Bridge.DescentBMotive > $OUT 2>&1
st=$?
echo "build status $st; log $OUT"
grep -E "^error: OAI" $OUT | sed -E 's/^error: OAI\/Bridge\/DescentB\/([^:]+):([0-9]+):[0-9]+: (.{0,160}).*/\1:\2 \3/' | head -${1:-40}
if [ $st -ne 0 ]; then
  echo "RESTORING previous step-B tree"
  rsync -a --delete $BK/DescentB/ OAI/Bridge/DescentB/
  lake build $mods OAI.Bridge.DescentBMotive > $OUT.restore 2>&1
  echo "restore build status $?"
fi
