#!/bin/sh
# Elaborates CyclicCode.lean with #print axioms for every theorem appended (a scratch copy; no olean outside .lake/cyclic_code_scratch).
set -e
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-20/cyclic_code
mkdir -p .lake/cyclic_code_scratch
{ sed '/^end RH.CyclicCode/d' $D/CyclicCode.lean; for n in coin_ne_one coin_isQuadratic gaussSum_coin_sq norm_coin_neg_one norm_sq_gaussSum_coin norm_gaussSum_coin_std ev_add QR_add ev_conv ev_mult isSquare_mul_of_not mult_mem_NR conv_ev_zero natCast_odd_prime const_of_ev ev_zero ZMod2_eq_one_of_ne_zero sum_eq_wt conv_mult_eq_one wt_mult le_wt_mul_wt sqrt_bound sqrt_bound_sharp ones_mem_QR wt_ones exists_odd_word dOdd_spec sq_dOdd wt_succ golay_min_ext golay_min golay_seven golay_sqrt_bound qr7_min_ext qr7_min qr7_three qr7_sqrt_bound window_of_codeMultiplicity dOdd_window ; do echo "#print axioms RH.CyclicCode.$n"; done; echo "end RH.CyclicCode"; } > .lake/cyclic_code_scratch/CyclicCodeAxioms.lean
lake env lean .lake/cyclic_code_scratch/CyclicCodeAxioms.lean > $D/CyclicCode.out 2>&1
