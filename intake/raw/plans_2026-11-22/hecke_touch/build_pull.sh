#!/bin/sh
# Elaborates ExplicitPull.lean against the outside tree's oleans in .lake/alpo_topshape_scratch/ (built by
# plans_2026-11-21/alpo_topshape/build.py), with `#print axioms` appended. Output: ExplicitPull.out.
# Usage (repository root): sh intake/raw/plans_2026-11-22/hecke_touch/build_pull.sh
cd "$(dirname "$0")/../../../.."
H=intake/raw/plans_2026-11-22/hecke_touch
B=.lake/hecke_touch_scratch
mkdir -p $B
{ cat $H/ExplicitPull.lean; for n in norm_zsum_le norm_zsum_grh psi_grh_bound; do echo "#print axioms RH.ExplicitPull.$n"; done; } > $B/ExplicitPullAxioms.lean
t0=$(date +%s)
lake env sh -c "LEAN_PATH=$PWD/.lake/alpo_topshape_scratch:\$LEAN_PATH lean -DmaxHeartbeats=4000000 $B/ExplicitPullAxioms.lean" > $H/ExplicitPull.out 2>&1
echo "== ExplicitPull: exit $?, $(( $(date +%s) - t0 )) s"
cat $H/ExplicitPull.out
