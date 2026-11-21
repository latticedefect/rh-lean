#!/bin/sh
# Compiles WidenRicci.lean with `lake env lean` against the built Theorems/Definitions modules
# (Theorems.Thm_RH_Hammer_WidenHammer_weilForm_step_eq, Definitions.Def_RH_Widen_WidenHammer). Output: WidenRicci.out.
# Usage (repository root): sh intake/raw/plans_2026-11-21/widen_ricci/build.sh
set -e
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-21/widen_ricci
t0=$(date +%s)
lake env lean $D/WidenRicci.lean > $D/WidenRicci.out 2>&1 || true
echo "== WidenRicci: $(( $(date +%s) - t0 )) s"
cat $D/WidenRicci.out
