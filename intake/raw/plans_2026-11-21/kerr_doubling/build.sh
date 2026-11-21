#!/bin/sh
# Elaborates KerrDoubling.lean with `#print axioms` appended, against KerrComplexTime, Bootstrap and ExponentLadder as
# scripts/intake_graph.py compiles them into .lake/intake_build/. Output: KerrDoubling.out.
# Usage (repository root): sh intake/raw/plans_2026-11-21/kerr_doubling/build.sh
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-21/kerr_doubling
mkdir -p .lake/kerr_doubling_scratch
{ cat $D/KerrDoubling.lean; for n in horizon_pw_double horizon_pw_double_norm horizon_pw_rec horizon_pw_one horizon_pw_two rung_horizon_ratio rung_horizons_norm rung_pw_norm; do echo "#print axioms RH.KerrDoubling.$n"; done; } > .lake/kerr_doubling_scratch/KerrDoublingAxioms.lean
t0=$(date +%s)
lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/.lake/intake_build lean .lake/kerr_doubling_scratch/KerrDoublingAxioms.lean" > $D/KerrDoubling.out 2>&1
echo "== KerrDoubling: exit $?, $(grep -c 'error' $D/KerrDoubling.out) error lines, $(( $(date +%s) - t0 )) s"
cat $D/KerrDoubling.out
