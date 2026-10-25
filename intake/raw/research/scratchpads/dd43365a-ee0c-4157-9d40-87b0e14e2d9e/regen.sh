#!/bin/zsh
# regenerate the photon copies and build them; summary of failures
cd /Users/tomblackburn/Developer/new-physics/openai-math/lean
S=/private/tmp/claude-501/-Users-tomblackburn-Developer-new-physics-openai-math-lean/dd43365a-ee0c-4157-9d40-87b0e14e2d9e/scratchpad
rm -rf OAI/Bridge/PhotonHigh
python3 scripts/gen_photon_high.py $S/dirty_ranges.txt || exit 1
mods=(); for f in $(find OAI/Bridge/PhotonHigh -name '*.lean'); do m=${f%.lean}; mods+=(${m//\//.}); done
lake build $mods > $S/build1.txt 2>&1
echo "built ok: $(grep -cE '^✔.*PhotonHigh' $S/build1.txt)  failed: $(grep -E '^✖' $S/build1.txt | sed 's/.*Building //; s/ (.*//' | tr '\n' ' ')"
grep -E "^error: OAI" $S/build1.txt | sed -E 's/^error: OAI\/Bridge\/PhotonHigh\/([^:]+):([0-9]+):[0-9]+: (.{0,90}).*/\1:\2 \3/' | head -${1:-30}
