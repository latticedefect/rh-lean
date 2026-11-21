#!/bin/sh
# Elaborates CrossThread.lean with `#print axioms` appended, against the built tree and the intake module PrimeDimensions that
# scripts/intake_graph.py compiles into .lake/intake_build/. Output: CrossThread.out.
# Usage (repository root): sh intake/raw/plans_2026-11-21/cross_thread/build.sh
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-21/cross_thread
mkdir -p .lake/cross_thread_scratch
{ cat $D/CrossThread.lean; for n in photon_deficit boost_never_returns twist_returns aligned_iff_dvd never_aligned cycle_iff_dvd cycle_iff_aligned lam_real_iff two_threads_iff twisting_pinned screw_cross_threaded two_threads_iff_casimir rh_iff_two_threads; do echo "#print axioms RH.CrossThread.$n"; done; } > .lake/cross_thread_scratch/CrossThreadAxioms.lean
t0=$(date +%s)
lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/.lake/intake_build lean .lake/cross_thread_scratch/CrossThreadAxioms.lean" > $D/CrossThread.out 2>&1
echo "== CrossThread: exit $?, $(grep -c 'error' $D/CrossThread.out) error lines, $(( $(date +%s) - t0 )) s"
cat $D/CrossThread.out
