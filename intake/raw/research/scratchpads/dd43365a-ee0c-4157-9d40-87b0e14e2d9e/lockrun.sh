#!/bin/zsh
# Run a command while holding the shared build lock (one generator run / lake build at a time across agents).
LOCK=/private/tmp/claude-501/-Users-tomblackburn-Developer-new-physics-openai-math-lean/dd43365a-ee0c-4157-9d40-87b0e14e2d9e/scratchpad/build.lock
until mkdir $LOCK 2>/dev/null; do sleep 10; done
echo "$$ $(date) $*" > $LOCK/owner
trap 'rm -rf $LOCK' EXIT INT TERM
cd /Users/tomblackburn/Developer/new-physics/openai-math/lean
"$@"
