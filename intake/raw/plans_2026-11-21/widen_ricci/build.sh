#!/bin/sh
# Compiles WidenRicci.lean into .lake/widen_ricci_scratch/WidenRicci.olean (module `WidenRicci`) against the built
# Theorems/Definitions modules (Theorems.Thm_RH_Hammer_WidenHammer_weilForm_step_eq, Definitions.Def_RH_Widen_WidenHammer),
# then FlowedPrimes.lean against it and Theorems.Thm_RH_Thesis_BanachWiden_* (the Ricci-scaling door), and ZeroScaling.lean
# against it and Vendor.Whole.Nov05.EFBridge (the explicit formula on windows), with `lake env lean`.
# Output: WidenRicci.out, FlowedPrimes.out, ZeroScaling.out.
# Usage (repository root): sh intake/raw/plans_2026-11-21/widen_ricci/build.sh
set -e
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-21/widen_ricci
O=.lake/widen_ricci_scratch
mkdir -p $O
t0=$(date +%s)
lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/$O lean -R $D -o $O/WidenRicci.olean -i $O/WidenRicci.ilean $D/WidenRicci.lean" > $D/WidenRicci.out 2>&1 || { cat $D/WidenRicci.out; exit 1; }
echo "== WidenRicci: $(( $(date +%s) - t0 )) s"
cat $D/WidenRicci.out
t0=$(date +%s)
lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/$O lean $D/FlowedPrimes.lean" > $D/FlowedPrimes.out 2>&1 || true
echo "== FlowedPrimes: $(( $(date +%s) - t0 )) s"
cat $D/FlowedPrimes.out
t0=$(date +%s)
lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/$O lean $D/ZeroScaling.lean" > $D/ZeroScaling.out 2>&1 || true
echo "== ZeroScaling: $(( $(date +%s) - t0 )) s"
cat $D/ZeroScaling.out
