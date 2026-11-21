#!/bin/sh
# Elaborates HconvIwasawa.lean with `#print axioms` appended, against TowerDoors and HconvCore (compiled by
# scripts/intake_graph.py into .lake/intake_build/). Output: HconvIwasawa.out.
# Usage (repository root): sh intake/raw/plans_2026-11-21/hconv/build_iwasawa.sh
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-21/hconv
mkdir -p .lake/hconv_scratch
{ cat $D/HconvIwasawa.lean; for n in gram_avg_le ngram_mono ngram_converges avg_pullback ngram_pullback tendsto_weilForm riemannHypothesis_of_iwasawa riemannHypothesis_of_below zero_meets_all_but_reach heckeApply_massZero heckePow_massZero localized_moment_nonneg; do echo "#print axioms RH.IwasawaHconv.$n"; done; } > .lake/hconv_scratch/HconvIwasawaAxioms.lean
t0=$(date +%s)
lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/.lake/intake_build lean .lake/hconv_scratch/HconvIwasawaAxioms.lean" > $D/HconvIwasawa.out 2>&1
echo "== HconvIwasawa: exit $?, $(grep -c 'error' $D/HconvIwasawa.out) error lines, $(( $(date +%s) - t0 )) s"
cat $D/HconvIwasawa.out
