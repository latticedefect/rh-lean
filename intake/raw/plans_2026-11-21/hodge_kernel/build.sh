#!/bin/sh
# Elaborates HodgeKernel.lean against the sealed modules in .lake/build (no olean written, no seal) with `#print axioms`
# for its theorems appended to a scratch copy under .lake/hodge_kernel_scratch/ (gitignored). Output: HodgeKernel.out.
# Usage (repository root): sh intake/raw/plans_2026-11-21/hodge_kernel/build.sh
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-21/hodge_kernel
O=.lake/hodge_kernel_scratch
mkdir -p $O
{ cat $D/HodgeKernel.lean; for n in H0_comm poleMoment_xiKernel poleMoment_eq_neg_H0 photonFree_iff_orth weilBInf_eq_H0_add weilForm_eq_weilBInf weilForm_eq_H0 H0_kernel_self hodgeIndex_iff_stability riemannHypothesis_of_stability riemannHypothesis_of_hodgeIndex bottom_mul_overlap bottom_mul_cut_overlap rel_null crossAutocorr_rel relArch_nonneg weilBInf_split_rel weilForm_eq_rel relPositive_iff_stability riemannHypothesis_of_relPositive; do echo "#print axioms RH.HodgeKernel.$n"; done; } > $O/HodgeKernelAxioms.lean
t0=$(date +%s)
lake env lean $O/HodgeKernelAxioms.lean > $D/HodgeKernel.out 2>&1
echo "== HodgeKernel: exit $?, $(grep -c 'error' $D/HodgeKernel.out) error lines, $(grep -c 'declaration uses' $D/HodgeKernel.out) sorry nodes, $(( $(date +%s) - t0 )) s"
cat $D/HodgeKernel.out
