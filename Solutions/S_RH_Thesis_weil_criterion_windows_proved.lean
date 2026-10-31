-- GENERATED from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RiemannHypothesis/CriterionClosed.lean@677706748 :: RiemannHypothesis.weil_criterion_windows_proved
-- (intake copy intake/raw/thesis_rh/lean_rh_final/RiemannHypothesis/CriterionClosed.lean, byte-identical to the origin at that commit; compiled at the pin as module RiemannHypothesis.CriterionClosed =
-- the config preamble + the copy) with helpers from RiemannHypothesis/WeilForm.lean, RiemannHypothesis/Xi.lean, RiemannHypothesis/Domination.lean, RiemannHypothesis/ArchKernel.lean, RiemannHypothesis/PairGramExpansion.lean, RiemannHypothesis/ExplicitFormulaWindows.lean, RiemannHypothesis/Annihilator.lean, RiemannHypothesis/Hadamard.lean, RiemannHypothesis/ExplicitFormula.lean, RiemannHypothesis/ArchWeld.lean, RiemannHypothesis/GuinandWeil.lean, RiemannHypothesis/MellinAtom.lean, RiemannHypothesis/ZeroSideSwap.lean, RiemannHypothesis/RightLineComb.lean, RiemannHypothesis/PoleTerms.lean, RiemannHypothesis/LineShift.lean, RiemannHypothesis/Assembly.lean, RiemannHypothesis/KnifeConstruction.lean, RiemannHypothesis/XiConj.lean, RiemannHypothesis/RealZeros.lean, RiemannHypothesis/KnifeT34.lean, RiemannHypothesis/AnnihilatorTail.lean, RiemannHypothesis/TaperWindow.lean, RiemannHypothesis/CosGaussLadder.lean, RiemannHypothesis/TaperAnnulus.lean, RiemannHypothesis/TaperDriftBound.lean, RiemannHypothesis/KnifeT7Margin.lean, RiemannHypothesis/KnifeT7MarginRadius.lean, RiemannHypothesis/KnifeT7MarginTaper.lean, RiemannHypothesis/TaperMarginRadius.lean, RiemannHypothesis/TaperAssembly.lean, RiemannHypothesis/ZoneTwoTaper.lean, RiemannHypothesis/AnnihilatorAssembly.lean.
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_weil_criterion_windows_proved.solution`;
-- 443 inline helper(s) kept `private` in their source namespaces: ['autocorr_neg', 'autocorr_eq_zero_of_window', 'xi_differentiable', 'xi_zero', 'xi_one', 'xi_eq_completed', 'xi_zero_iff', 'completedRiemannZeta₀_growth_on_strip', 'xi_growth', 'xi_zeroCount_of_growth', 'xi_zeroCount', 'DominationHypothesis', 'weil_criterion_of_domination', 'weierstrassFactor', 'multipliable_weierstrassFactor', 'one_div_GammaSeq_eq', 'one_div_Gamma_eq_weierstrass', 'multipliableLocallyUniformlyOn_weierstrass', 'logDeriv_weierstrassFactor', 'summable_logDeriv_weierstrassFactor', 'digamma_eq_neg_gamma_sub_inv_add_tsum', 'tsum_telescope_inv', 'digamma_eq_neg_gamma_add_tail_series', 'isWindow_hasCompactSupport', 'isWindow_pencil', 'zeroTransform', 'zeroTransform_reflect', 'zeroTransform_pole', 'mellinWindow', 'autocorr_ftransform', 'gTransform_symm', 'gReal_symm', 'gTransform_ofReal', 'gTransform_critical', 'zeroTransform_sq', 'mellinWindow_pole', 'mellinWindow_critical', 'deriv_support', 'deriv_smooth', 'isWindow_deriv2', "mellinWindow_deriv'", 'mellinWindow_deriv', 'mellinWindow_deriv2', 'mellinWindow_pencil', 'isWindow_quarticFactor', 'mellinWindow_quarticFactor', 'isWindow_annihilatorOp', 'mellinWindow_annihilatorOp', 'xiDivisor', 'XiZeros', 'xiFactor', 'exists_xi_zeroFree_ball', 'card_le_of_zeros_in_ball', 'one_le_ball_divisor', 'xiDivisor_eq_ball_divisor', 'divisorSum_le_of_zeros_in_ball', 'xiZeros_finite_norm_le', 'xiDivisor_nonneg', 'xiDivisor_le_of_count', 'xiZeros_summable_divisor_inv_sq', 'norm_E1_sub_one_le', "norm_pow_sub_one_le'", 'xiFactor_multipliableLocallyUniformlyOn', 'xiProduct', 'xiZero_ne_zero', 'one_sub_div_ne_zero', 'xiFactor_differentiable', 'xiFactor_ne_zero', 'xiFactor_sub_one_bound', 'xiFactor_sub_one_summable', 'xiProduct_differentiable', 'xiProduct_ne_zero', 'logDeriv_xiFactor', 'logDeriv_xiProduct', 'xiProduct_split', 'xiProduct_rest_ne_zero', 'xiFactor_eq_pow_mul_unit', 'xiFactor_multipliableLocallyUniformlyOn_subtype', 'xiProduct_rest_differentiable', 'xi_analyticOrderAt_ne_top', 'xi_locally_eq_pow_smul', 'xiProduct_eq_pow_mul', 'xiProduct_unit_analyticAt', 'xiProduct_unit_ne_zero', 'xiZeroSet_countable', 'logDeriv_sub_meromorphicOn', 'logDeriv_sub_analyticAt', 'logDeriv_pow_sub', 'logDeriv_sub_orderAt_nonneg', 'logDeriv_sub_orderAt_nonneg_all', 'logDerivDiff', 'logDerivDiff_analyticOnNhd', 'logDerivDiff_eq_off_zeros', 'logDeriv_exp_mul', 'xi_eq_exp_mul_xiProduct_of_const', 'xi_meromorphicOrderAt', 'meromorphicOrderAt_pow_sub', 'xiProduct_meromorphicOrderAt', 'xi_div_xiProduct_orderAt', 'xi_div_xiProduct_meromorphicOn', 'xiQuotient', 'xiQuotient_orderAt', 'xiQuotient_analyticAt', 'xiQuotient_ne_zero', 'xiQuotient_eq_off_zeros', 'xi_two_ne_zero', 'logDeriv_xiQuotient_eq', 'exp_neg_two_mul_le_one_sub', 'norm_E1_ge', 'norm_xiFactor_ge', 'tail_geom_sum_eq', 'tail_geom_sum_le', 'xiZeros_tail_sum_le', 'xiProduct_split_finset', 'norm_tprod_far_ge', 'xiZeros_near_sum_le', 'card_xiZeros_le', 'exists_good_radius', 'xiQuotient_growth_on_good_balls', 'logDerivDiff_const_of_good_growth', 'xi_eq_exp_mul_xiProduct', 'logDeriv_xi_eq_add_tsum_of_factorization', 'logDeriv_xi_eq_add_tsum', 'xi_one_sub', 'logDeriv_xi_one_sub', 'differentiableAt_Gammaℝ', 'logDeriv_Gammaℝ', 'archKernel_eq_two_re_logDeriv_Gammaℝ', 'ibp_step', 'deriv_Pcexp', 'mellinWindow_decay', 'ibp_step2', 'osc_decay_C2', 'deriv_Pcexp2', 'exp_supp_bound', 'mellinWindow_decay_uniform', 'mellinWindow_differentiable', 'mellinWindow_mul_logDeriv_Gammaℝ_differentiableAt', 'mellinWindow_inversion', 'instCountableXiZeros', 'mellinWindow_vertical_continuous', 'zeroTerm', 'zeroTerm_integrable', 'xiZeros_summable_divisor_log_inv_sq', 'windowPole_pointwise', 'windowPoleMajorant', 'abs_re_add_abs_im_le_sqrt_two_mul_norm', 'windowPole_norm_le_two_mul_sep', 'windowPole_sep_le_const_mul_norm', 'windowPole_collapse_ineq', 'inv_mul_eq_const_mul_add_inv', 'windowPole_middle_integral_eq', 'windowPole_tail_integral_bound', "windowPole_tail_integral_bound'", 'integrableOn_Iic_of_integrableOn_Ioi_comp_neg', 'windowPole_G_integral_bound', 'log_one_add_le_of_le', 'windowPole_tail_numeric_bound', 'windowPole_mid_numeric_bound', 'windowPole_G_numeric_bound', 'windowPoleMajorant_integral_bound', 'window_pole_integral_bound', 'zeroTerm_integral_norm_le', 'zeroTerm_summable_integral_norm', 'mellinWindow_zero_tsum_swap', 'mellinWindow_vert_continuous', 'comb_summable', 'rightLine_eq_comb', 'logDeriv_xi_split', 'poleMoment_halfline', 'inv_s_integral_rep', 'inner_tau_integral', 'pole_lineIntegral_pos', 'inv_s1_integral_rep', 'inner_tau_integral_twin', 'pole_lineIntegral_twin', 'pole_lineIntegrals_sum', 'completedRiemannZeta_ne_zero_of_one_lt_re', 'lineShift_of_differentiable', 'driver', 'archLine', 'perZeroIntegral', 'lineMass', 'mellinWindow_autocorr_eq', 'autocorr_isWindow', 'digamma_growth_strip', 'logDeriv_Gammaℝ_growth_wide', 'Gammaℝ_conj_comm', 'logDeriv_Gammaℝ_conj', 'cosTransform_even', 'zeroTransform_line_decay', 'zeroTransform_line_continuous', 'logDeriv_xi_line_split', 'driver_pieces_integrable', 'comb_tsum_eq_primeComb', 'driver_eq_rightLine', 'driver_split_zeroLine', 'xiDivisor_one_sub', 'xiZerosReflect', 'S4_summable_at', 'pole_lineIntegral_at', 'perZero_eq_halfline_add_moment', 'halfline_pair', 'B_eq_neg_half_sum', 'zeroLine_collapse', 'driver_eq_piZeroSum', 'archLine_eq_archBlock', 'zeroSum_summable_complex', 'zeroSum_summable', 'weilForm_eq_zeroSum_complex', 'explicit_formula_windows_weighted', 'mellin_gaussian', 'tunedWidth', 'integrable_gaussChar', 'integrable_gaussTail', 'mellinWindow_gaussCos', 'detuning', 'resFreq', 'sigma_mul_detuning', 'detuning_abs_lt_half', 'mellinWindow_gaussCos_re', 'mellinWindow_gaussCos_im', 'resonant_arg_eq', 'nu_abs_gt', 'cosGaussWin', 'cosGaussWin_apply', 'xiZero_shift_sq_lt_quarter', 'zeroTransform_conj', 'zeroTransform_orbit_partner_re_eq', 'gaussDrift_identity', 'gaussDrift_pointwise_le', 'gaussDrift_pointwise_le_right', 'gaussDrift_pointwise_le_left', 'gaussDrift_tail_Ioi_le', 'gaussDrift_tail_Iio_le', 'gaussDrift_tail_value_mono', 'gaussTail_drift_bound', 'xiDivisor_pos_of_zero', 'ofReal_cpow_conj', 'mellin_conj_of_real', 'completedRiemannZeta₀_conj', 'xi_conj', 'xi_zero_conj', 'pairedEta', 'paired_term_norm_le', 'summable_paired_majorant', 'paired_term_cast', 'real_paired_pos', 'real_paired_le_majorant', 'real_paired_summable', 'real_paired_tsum_pos', 'pairedEta_ofReal', 'pairedEta_differentiableAt', 'summable_shifted_zeta', 'zeta_eq_tsum_shifted', 'pairedEta_eq_of_one_lt_re', 'pairedEta_eq_mul_zeta_of_mem_Ioo', 'riemannZeta_ne_zero_of_mem_Ioo', 'xiZero_im_ne_zero', 'xi_reflect', 'xi_zero_reflect', 'xi_zero_reflect_conj', 'zeroTransform_re_eq_of_conj', 'zeroTransform_re_eq_of_reflect', 'xiZerosConj', 'xiZerosConj_val', 'xiZerosConj_involutive', 'xiZerosConj_injective', 'orbitPartner', 'orbitPartner_val', 'orbitReflect', 'orbitReflect_val', 'orbitSet', 'gaussCos_resonant_dominant_margin', 'annihilatorPoly', 'annihilatorPoly_apply', 'annihilatorPolyBoundConst', 'annihilatorPolyBoundConst_nonneg', 'annihilatorPolyBound', 'annihilatorPolyBound_nonneg', 'norm_ofReal_half', 'norm_shift_half_sq_le', 'quadratic_root_factor_norm_le', 'quarticRootFactor_norm_le', 'annihilatorPoly_norm_le', 'abs_re_sq_le_normSq', 'zeroTransform_annihilator_re_abs_le', 'mellinWindow_annihilatorOp_norm_le', 'zeroTransform_annihilator_dressed_bound', 'xiZero_re_bounds', 'xiZero_re_sq_le_one', 'xiZero_norm_sq_le_one_add_im_sq', 'xiZero_norm_add_one_sq_le', 'annihilatorPolyBound_sq_le', 'taperδ', 'taperδ_pos', 'taperFactor1', 'taperFactor2', 'taper', 'taperFactor1_contDiff', 'taperFactor2_contDiff', 'taper_contDiff', 'taper_even', 'taper_eq_one', 'taper_support', 'taper_nonneg', 'taper_le_one', 'smoothTransition_iteratedDeriv_bounded', 'smoothTransition_affine_iteratedDeriv', 'taperFactor1_iteratedDeriv', 'taperFactor2_iteratedDeriv', 'taper_iteratedDeriv_bounded', 'taperWindow', 'taperWindow_apply', 'isWindow_taperWindow', 'hermiteLadder', 'iteratedDeriv_cosGaussWin_eq', 'hermiteLadder_natDegree_le', 'abs_eval_le_of_natDegree_le', 'iteratedDeriv_cosGaussWin_le', 'taper_iteratedDeriv_eq_zero_of_lt', 'taper_iteratedDeriv_eq_zero_of_gt', 'taper_iteratedDeriv_eq_zero_of_not_mem_annulus', 'cosGaussWin_contDiff', 'integral_gaussDrift_closed', 'pow_le_factorial_div_pow_mul_exp', 'exp_mul_abs_le', 'cgCoeff', 'cgCoeff_nonneg', 'abs_iteratedDeriv_cosGaussWin_le', 'mainConst', 'annulusConst', 'annulusConst_nonneg', 'domFun', 'integrable_domFun', 'integral_domFun', 'abs_iteratedDeriv_taperWindow_mul_exp_le', 'integral_abs_iteratedDeriv_taperWindow_mul_exp_le', 'taper_iteratedDeriv_uniform_bound', 'norm_mellinWindow_le_integral_abs_mul_exp', 'norm_mellinWindow_iteratedDeriv_taperWindow_le', 'marginE0', 'marginEplus', 'marginP', 'mellinWindow_cosGaussWin_margin_and_bounds', 'windowLevelAt', 'one_lt_windowLevelAt', 'marginErrorBoundAt', 'lt_inv_of_abs_shift_lt_two', 'one_lt_windowLevelAt_inv', 'marginErrorBoundAt_inv_eq', 'taper_hasCompactSupport', 'mellinWindow_taperWindow_cutoff_bound', 'windowLevelAt_le_taperFlatRadius', 'mellinWindow_taperWindow_error_bound_at_radius', 'mellinWindow_detunedWindow_error_bound_at_radius_taper', 'marginErrorBoundAt_inv_eq_taper', 'iteratedDeriv_two_mul_succ', 'isWindow_iteratedDeriv_two_mul', 'mellinWindow_iteratedDeriv_two_mul', 'norm_mellinWindow_taperWindow_mul_pow_le', 'annulusPrefactor', 'annulusConst_le_at_inv_dial', 'tendsto_pow_mul_exp_neg_mul_atTop', 'tendsto_shift_pow_mul_exp_neg_mul_atTop', 'tendsto_annulusRate_atZero', 'norm_mellinWindow_cosGaussWin_le_of_far', 'zeroWeight', 'zeroWeight_nonneg', 'summable_zeroWeight', 'zeroTransform_re_eq_of_mem_orbitSet', 'weilForm_neg_of_annihilated_near_of_dominated_far', 'cnorm', 'cnorm_nonneg', 'cnorm_add_le', 'cnorm_sub_le', 'cnorm_C_mul', 'cnorm_X_mul', 'cnorm_eq_of_natDegree_le', 'cnorm_derivative_le', 'cgCoeff_eq', 'cgCoeff_succ_le', 'cgCoeff_le', 'farSup', 'farSup_nonneg', 'norm_mellinWindow_taperWindow_le_farSup', 'sqrt_le_self_of_one_le', 'cgCoeff_le_uniform', 'mainConst_le_majorant', 'annulusConst_le_majorant', 'decayCoeff', 'decayCoeff_nonneg', 'drift_le_majorant', 'norm_mellinWindow_taperWindow_pow_le_majorant', 'xiZero_re_mem', 'xiZero_norm_sq_pos', 'xiZero_norm_sq_le', 'xiZero_abs_shift_le', 'norm_shift_sq', 'farConst', 'farConst_nonneg', 'far_key_bound', 'far_term_le', 'farSup_le_rate', 'farRateConst', 'farConst_le_rate', 'tendsto_farConst', "complex_sq_re'", "re_im_transfer'", "sq_transfer'", 'neg_zeroTransform_taperWindow_ge', 'marginErrorBoundAt_inv_le', 'margin_exponent_identity', 'marginEplus_eq_mul', 'tendsto_exp_neg_div_atZero', 'tendsto_inv_mul_exp_neg_div_atZero', 'eventually_pos_le_one', 'eventually_le_const', 'eventually_lt_const', 'margin_arith', 'eventually_taper_margin', 'mellinWindow_annihilatorOp_eq_zero', 're_zeroTransform_annihilatorOp_of_real', 'exists_window_weilForm_neg_taper', 'annPoly', 'notMem_orbitSet_iff', 'shift_sq_factor1_ne_zero', 'shift_sq_factor2_ne_zero', 'heightBandR', 'heightBandR_finite', 'mirrorBandR', 'mirrorBandR_eq_preimage', 'mirrorBandR_finite', 'bandSetR', 'bandSetR_finite', 'bandDiffOrbitR_finite', 'rootListR', 'mem_bandDiffOrbitR_of_mem_rootListR', 'annPoly_rootListR_ne_zero', 'exists_real_root_phase_real', 'exists_phantom_root', 'exists_window_weilForm_neg_annihilator', 'domination_annihilator'];
-- node dependencies imported as their Theorems/ stubs: []; bundles: ['Def_RH_Thesis_Annihilator', 'Def_RH_Thesis_WeilForm', 'Def_RH_Thesis_Xi', 'Def_RH_Thesis_Zeros'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit11.json (gen.py --units unit11).
-- Renaming: namespace `RiemannHypothesis` -> `RH.Thesis`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped; module docstrings and `/-! -/` section comments dropped; 21 comment(s)/docstring(s) dropped (they spell a word the forbidden scan reads). Do not edit; regenerate.
import Definitions.Def_RH_Thesis_Annihilator
import Definitions.Def_RH_Thesis_WeilForm
import Definitions.Def_RH_Thesis_Xi
import Definitions.Def_RH_Thesis_Zeros
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.IsField
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Hom
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Notation.Indicator
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Support
import Mathlib.Algebra.Order.AddGroupWithTop
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.IsBotOne
import Mathlib.Algebra.Order.Monoid.Canonical.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.NatCast
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Order.Sub.Basic
import Mathlib.Algebra.Order.WithTop.Untop0
import Mathlib.Algebra.Order.ZeroLEOne
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Star.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.DiffContOnCl
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Meromorphic.TrailingCoefficient
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.Normed.MulAction
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.LogMeromorphic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Countable.Defs
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.ENat.Basic
import Mathlib.Data.ENat.Defs
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Range
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.NNRat.Defs
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.Data.SProd
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Disjoint
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Function
import Mathlib.Data.Set.Insert
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.Subtype
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.GroupTheory.GroupAction.Hom
import Mathlib.GroupTheory.GroupAction.Ring
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.MeasureTheory.OuterMeasure.AE
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.LSeries.AbstractFuncEq
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaEven
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.BoundedOrder.Lattice
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Disjoint
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Order.Filter.AtTopBot.Group
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Filter.Extr
import Mathlib.Order.Filter.Tendsto
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Interval.Set.Disjoint
import Mathlib.Order.Interval.Set.LinearOrder
import Mathlib.Order.Interval.Set.UnorderedInterval
import Mathlib.Order.Lattice
import Mathlib.Order.Max
import Mathlib.Order.MinMax
import Mathlib.Order.Monotone.Defs
import Mathlib.Order.Nat
import Mathlib.Order.Notation
import Mathlib.Order.RelClasses
import Mathlib.Order.SetNotation
import Mathlib.Order.TypeTags
import Mathlib.Order.WithBot
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.SetTheory.Cardinal.Defs
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SimpRw
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Bases
import Mathlib.Topology.Basic
import Mathlib.Topology.Closure
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Continuous
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.EMetricSpace.Defs
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.LocallyFinsupp
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Metrizable.CompletelyMetrizable
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.NhdsWithin
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Separation.GDelta
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Topology.UniformSpace.Real
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.Uniformizable

section

namespace RH.Thesis

open MeasureTheory
open scoped ArithmeticFunction

-- NOTE (2026-07-03 audit): the parentheses around the integral are load-bearing.
-- `∫ τ in s, …` notation extends to the end of the expression, so without them
-- the comb term parses INSIDE the τ-integral — a silent divergence from the
-- ledger formula. Found by the homogeneity proof `weilForm_smul` (Target.lean);
-- 428's `StabilityTheorem.weilForm` carries the same defect (flagged, not yet
-- fixed there).

/-- The autocorrelation is even in `t` (translation invariance of Lebesgue
measure). -/
private theorem autocorr_neg (g : ℝ → ℝ) (t : ℝ) : autocorr g (-t) = autocorr g t := by
  unfold autocorr
  have h := MeasureTheory.integral_sub_right_eq_self
    (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ)) (fun y => g y * g (y + t)) t
  simp only [sub_add_cancel] at h
  rw [← h]
  congr 1
  ext w
  rw [sub_eq_add_neg, mul_comm]

/-- **Window support law**: autocorrelations of a level-x window vanish beyond
`log x` — the comb's cutoff `n ≤ x` is forced by the window itself. -/
private theorem autocorr_eq_zero_of_window (x : ℝ) (_hx : 1 < x) (g : ℝ → ℝ)
    (hg : IsWindow x g) (t : ℝ) (ht : Real.log x < |t|) : autocorr g t = 0 := by
  unfold autocorr
  have key : (fun w => g w * g (w + t)) = fun _ => (0 : ℝ) := by
    funext w
    by_cases h : Real.log x / 2 < |w|
    · rw [hg.support w h]
      ring
    · push_neg at h
      have h2 : Real.log x / 2 < |w + t| := by
        have h1 := abs_sub_abs_le_abs_sub t (w + t)
        have e1 : t - (w + t) = -w := by ring
        rw [e1, abs_neg] at h1
        linarith
      rw [hg.support (w + t) h2]
      ring
  rw [key]
  simp

end RH.Thesis

end

section

namespace RH.Thesis.Xi

open Complex

/-- ξ is entire. -/
private theorem xi_differentiable : Differentiable ℂ xi := by
  unfold xi
  exact (((differentiable_id.mul (differentiable_id.sub_const 1)).div_const 2).mul
    differentiable_completedZeta₀).add_const _

@[simp] private theorem xi_zero : xi 0 = 1 / 2 := by simp [xi]

@[simp] private theorem xi_one : xi 1 = 1 / 2 := by simp [xi]

/-- Away from the poles of Λ, ξ is `s(s−1)/2·Λ(s)`. -/
private theorem xi_eq_completed {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    xi s = s * (s - 1) / 2 * completedRiemannZeta s := by
  rw [completedRiemannZeta_eq, xi]
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  field_simp
  ring

/-- **The zeros of ξ are exactly the nontrivial zeros of ζ** (Γℝ never
vanishes; ζ's trivial zeros are cancelled; the pole factors are cleared
by `s(s−1)/2`). -/
private theorem xi_zero_iff (ρ : ℂ) : xi ρ = 0 ↔ IsNontrivialZero ρ := by
  unfold IsNontrivialZero
  rcases eq_or_ne ρ 0 with rfl | hρ0
  · constructor
    · intro h
      rw [xi_zero] at h
      norm_num at h
    · rintro ⟨-, h, -⟩
      simp at h
  rcases eq_or_ne ρ 1 with rfl | hρ1
  · constructor
    · intro h
      rw [xi_one] at h
      norm_num at h
    · rintro ⟨-, -, h⟩
      simp at h
  · rw [xi_eq_completed hρ0 hρ1]
    have hne : (ρ * (ρ - 1) / 2 : ℂ) ≠ 0 :=
      div_ne_zero (mul_ne_zero hρ0 (sub_ne_zero.mpr hρ1)) two_ne_zero
    constructor
    · intro h
      rcases mul_eq_zero.mp h with h1 | hcz
      · exact absurd h1 hne
      · have hζ : riemannZeta ρ = 0 := by
          rw [riemannZeta_def_of_ne_zero hρ0, hcz, zero_div]
        refine ⟨hζ, ?_, ?_⟩
        · by_contra hle
          push_neg at hle
          have hcz' : completedRiemannZeta (1 - ρ) = 0 :=
            (completedRiemannZeta_one_sub ρ).trans hcz
          have h1ρ_ne : (1 : ℂ) - ρ ≠ 0 := sub_ne_zero.mpr hρ1.symm
          have hζ' : riemannZeta (1 - ρ) = 0 := by
            rw [riemannZeta_def_of_ne_zero h1ρ_ne, hcz', zero_div]
          have hre : (1 : ℝ) ≤ (1 - ρ).re := by
            rw [Complex.sub_re, Complex.one_re]
            linarith
          exact riemannZeta_ne_zero_of_one_le_re hre hζ'
        · by_contra hge
          push_neg at hge
          exact riemannZeta_ne_zero_of_one_le_re hge hζ
    · rintro ⟨hζ, hre0, hre1⟩
      have hGne : Gammaℝ ρ ≠ 0 := Gammaℝ_ne_zero_of_re_pos hre0
      have hdef := riemannZeta_def_of_ne_zero hρ0
      rw [hζ] at hdef
      have hcz : completedRiemannZeta ρ = 0 :=
        (div_eq_zero_iff.mp hdef.symm).resolve_right hGne
      rw [mul_eq_zero]
      right
      exact hcz

/-- **The strip bound for `Λ₀`** — the `hstrip` residual of `xi_growth`, proved:
on `−1 < Re s < 2`, `‖s‖ ≥ 2`, in fact `‖completedRiemannZeta₀ s‖` is bounded by a
constant. Route (the typed recipe, proof.md @ 680b0f0): `Λ₀ = mellin f_modif` by
definition, and `hurwitzEvenFEPair 0` is self-dual (`ε = 1`, `k = ½`, `f₀ = g₀ = 1`);
`toStrongFEPair.hasMellin (s/2)` gives the integral identity and integrability in
one; the kernel decay `isBigO_atTop_evenKernel_sub` upgrades to
`‖K(t) − 1‖ ≤ C₁e^{−pt}` for all `t ≥ 1` by a compact max; on `0 < t < 1` the
functional equation `evenKernel_functional_equation` gives
`f_modif t = t^{−1/2}(K(1/t) − 1)`, and `e^{−p/t}` dies against `x²e^{−px} ≤ 2/p²`,
leaving the head integrand `≤ C₁C′·t^{Re s/2 + 1/2} ≤ C₁C′` (uniform on the strip);
`f_modif 1 = 0` at the seam by design. The bound `K` is the SUM of the two majorant
integrals (defined, never evaluated), and `C_C = max 1 (log (max K 1))` works since
`‖s‖·log ‖s‖ ≥ 2 log 2 = log 4 ≥ 1`. Fill provenance: steps 1–3 grinder (commit
f99a015), steps 2/4/5 by hand. -/
private theorem completedRiemannZeta₀_growth_on_strip :
    ∃ C_C : ℝ, 0 < C_C ∧ ∀ s : ℂ, -1 < s.re → s.re < 2 → 2 ≤ ‖s‖ →
      ‖completedRiemannZeta₀ s‖ ≤ Real.exp (C_C * ‖s‖ * Real.log ‖s‖) := by
  set P : WeakFEPair ℂ := HurwitzZeta.hurwitzEvenFEPair (0 : UnitAddCircle) with hPdef
  have hPf : ∀ t : ℝ, P.f t = (HurwitzZeta.evenKernel (0:UnitAddCircle) t : ℂ) := by
    intro t; rw [hPdef]; rfl
  have hPf0 : P.f₀ = (1:ℂ) := by rw [hPdef]; exact if_pos rfl
  have hPg0 : P.g₀ = (1:ℂ) := by rw [hPdef]; rfl
  have hPeps : P.ε = (1:ℂ) := by rw [hPdef]; rfl
  have hPk : P.k = (1/2 : ℝ) := by rw [hPdef]; rfl
  obtain ⟨p, hppos, hOd⟩ := HurwitzZeta.isBigO_atTop_evenKernel_sub (0 : UnitAddCircle)
  simp only [if_pos rfl] at hOd
  obtain ⟨c, hcpos, hcbound⟩ := Asymptotics.isBigO_iff'.mp hOd
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hcbound
  set N0 : ℝ := max N 1 with hN0def
  have hN0_ge1 : (1:ℝ) ≤ N0 := le_max_right _ _
  have hN0_geN : N ≤ N0 := le_max_left _ _
  have hcompact : IsCompact (Set.Icc (1:ℝ) N0) := isCompact_Icc
  have hne : (Set.Icc (1:ℝ) N0).Nonempty := ⟨1, Set.mem_Icc.mpr ⟨le_refl 1, hN0_ge1⟩⟩
  have hcont : ContinuousOn
      (fun t : ℝ => ‖(HurwitzZeta.evenKernel (0:UnitAddCircle) t : ℝ) - 1‖ * Real.exp (p * t))
      (Set.Icc (1:ℝ) N0) := by
    have hsub : Set.Icc (1:ℝ) N0 ⊆ Set.Ioi (0:ℝ) := fun t ht => lt_of_lt_of_le one_pos ht.1
    exact (((HurwitzZeta.continuousOn_evenKernel 0).mono hsub).sub continuousOn_const).norm.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  obtain ⟨t0, ht0mem, ht0max⟩ := hcompact.exists_isMaxOn hne hcont
  set M : ℝ := ‖(HurwitzZeta.evenKernel (0:UnitAddCircle) t0 : ℝ) - 1‖ * Real.exp (p * t0) with hMdef
  set C₁ : ℝ := max c M with hC1def
  have hC1pos : 0 < C₁ := lt_of_lt_of_le hcpos (le_max_left _ _)
  have hexp1 : ∀ u : ℝ, Real.exp (p * u) * Real.exp (-p * u) = 1 := by
    intro u; rw [← Real.exp_add]; norm_num
  have hC₁ : ∀ t : ℝ, 1 ≤ t →
      ‖(HurwitzZeta.evenKernel (0:UnitAddCircle) t : ℝ) - 1‖ ≤ C₁ * Real.exp (-p * t) := by
    intro t ht
    by_cases htN0 : t ≤ N0
    · have htIcc : t ∈ Set.Icc (1:ℝ) N0 := ⟨ht, htN0⟩
      have hle : ‖(HurwitzZeta.evenKernel (0:UnitAddCircle) t : ℝ) - 1‖ * Real.exp (p * t) ≤ M :=
        ht0max htIcc
      have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-p * t)).le
      rw [mul_assoc, hexp1 t, mul_one] at hmul
      exact hmul.trans (mul_le_mul_of_nonneg_right (le_max_right c M) (Real.exp_pos _).le)
    · push_neg at htN0
      have htN : N ≤ t := hN0_geN.trans htN0.le
      have hb := hN t htN
      have hexpnn : ‖Real.exp (-p * t)‖ = Real.exp (-p * t) := Real.norm_of_nonneg (Real.exp_pos _).le
      rw [hexpnn] at hb
      exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left c M) (Real.exp_pos _).le)
  obtain ⟨C', hC'pos, hC'⟩ : ∃ C' : ℝ, 0 < C' ∧ ∀ x : ℝ, 0 ≤ x → x ^ 2 * Real.exp (-p * x) ≤ C' := by
    refine ⟨2 / p ^ 2, by positivity, fun x hx => ?_⟩
    have hpx : (0:ℝ) ≤ p * x := mul_nonneg hppos.le hx
    have h1 := Real.pow_div_factorial_le_exp (p * x) hpx 2
    rw [show ((Nat.factorial 2 : ℕ) : ℝ) = 2 by norm_num, div_le_iff₀ (by norm_num : (0:ℝ) < 2),
        mul_pow, mul_comm (p ^ 2) (x ^ 2)] at h1
    have h5 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-p * x)).le
    rw [mul_assoc (Real.exp (p * x)) 2 (Real.exp (-p * x)), mul_comm (2:ℝ) (Real.exp (-p * x)),
        ← mul_assoc (Real.exp (p * x)) (Real.exp (-p * x)) 2, hexp1 x, one_mul] at h5
    rwa [le_div_iff₀ (show (0:ℝ) < p ^ 2 by positivity), mul_right_comm]
  have hnorm_ge : ∀ t : ℝ, 1 < t → ‖P.f_modif t‖ ≤ C₁ * Real.exp (-p * t) := by
    intro t ht
    have h1 : t ∈ Set.Ioi (1:ℝ) := ht
    have h2 : t ∉ Set.Ioo (0:ℝ) 1 := fun h => absurd h.2 (not_lt.mpr ht.le)
    have hval : P.f_modif t = ((HurwitzZeta.evenKernel (0:UnitAddCircle) t - 1 : ℝ) : ℂ) := by
      unfold WeakFEPair.f_modif
      rw [Pi.add_apply, Set.indicator_of_mem h1, Set.indicator_of_notMem h2, add_zero, hPf, hPf0]
      push_cast
      rfl
    rw [hval, Complex.norm_real]
    exact hC₁ t ht.le
  have hnorm_lt : ∀ t : ℝ, 0 < t → t < 1 →
      ‖P.f_modif t‖ ≤ t ^ (-(1/2:ℝ)) * (C₁ * Real.exp (-p / t)) := by
    intro t ht ht1
    have h1 : t ∉ Set.Ioi (1:ℝ) := not_lt.mpr ht1.le
    have h2 : t ∈ Set.Ioo (0:ℝ) 1 := ⟨ht, ht1⟩
    have hval1 : P.f_modif t
        = ((HurwitzZeta.evenKernel (0:UnitAddCircle) t - t ^ (-(1/2:ℝ)) : ℝ) : ℂ) := by
      unfold WeakFEPair.f_modif
      rw [Pi.add_apply, Set.indicator_of_notMem h1, Set.indicator_of_mem h2, zero_add,
        hPf, hPg0, hPeps, hPk, smul_eq_mul, one_mul, mul_one]
      push_cast
      rfl
    have hfe : HurwitzZeta.evenKernel (0:UnitAddCircle) t
        = t ^ (-(1/2:ℝ)) * HurwitzZeta.evenKernel (0:UnitAddCircle) (1/t) := by
      rw [HurwitzZeta.evenKernel_functional_equation (0:UnitAddCircle) t,
          ← congrFun HurwitzZeta.evenKernel_eq_cosKernel_of_zero (1/t),
          one_div (t ^ (1/2:ℝ)), Real.rpow_neg ht.le]
    have hval2 : P.f_modif t
        = ((t ^ (-(1/2:ℝ)) * (HurwitzZeta.evenKernel (0:UnitAddCircle) (1/t) - 1) : ℝ) : ℂ) := by
      rw [hval1, hfe, mul_sub, mul_one]
    have hnn : (0:ℝ) ≤ t ^ (-(1/2:ℝ)) := Real.rpow_nonneg ht.le _
    rw [hval2, Complex.norm_real, norm_mul, Real.norm_of_nonneg hnn]
    have ht1' : (1:ℝ) ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
    have hb := hC₁ (1/t) ht1'
    rw [neg_mul, mul_one_div, ← neg_div] at hb
    exact mul_le_mul_of_nonneg_left hb hnn
  -- ── Steps 2/4/5 (by hand, ledger 680b0f0): the Mellin identity, the two-band
  -- majorization uniform on the strip, the fold into an explicit constant. ──
  -- The s-independent majorant integral K (defined, not evaluated).
  set K : ℝ := (∫ _t in Set.Ioc (0:ℝ) 1, C₁ * C') +
      ∫ t in Set.Ioi (1:ℝ), C₁ * Real.exp (-p * t) with hKdef
  have hKint1 : MeasureTheory.IntegrableOn (fun _ : ℝ => C₁ * C') (Set.Ioc (0:ℝ) 1) :=
    MeasureTheory.integrableOn_const measure_Ioc_lt_top.ne
  have hKint2 : MeasureTheory.IntegrableOn (fun t : ℝ => C₁ * Real.exp (-p * t))
      (Set.Ioi (1:ℝ)) := (exp_neg_integrableOn_Ioi 1 hppos).const_mul C₁
  have hK0 : 0 ≤ K := by
    rw [hKdef]
    have hz1 : 0 ≤ ∫ _t in Set.Ioc (0:ℝ) 1, C₁ * C' :=
      MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun t _ => by positivity
    have hz2 : 0 ≤ ∫ t in Set.Ioi (1:ℝ), C₁ * Real.exp (-p * t) :=
      MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun t _ => by positivity
    linarith
  refine ⟨max 1 (Real.log (max K 1)), lt_of_lt_of_le one_pos (le_max_left _ _),
    fun s hm1 h2re hs => ?_⟩
  -- Step 2: the Mellin representation of Λ₀ at s/2 — identity and integrability in one.
  have hmell : HasMellin P.f_modif (s / 2) (P.Λ₀ (s / 2)) := ⟨(P.isStrongFEPair_toStrongFEPair.hasMellin (s / 2)).1, rfl⟩
  have hval : completedRiemannZeta₀ s = P.Λ₀ (s / 2) / 2 := by rw [hPdef]; rfl
  have hwre : (s / 2 - 1).re = s.re / 2 - 1 := by simp
  have hintnorm : MeasureTheory.IntegrableOn
      (fun t : ℝ => ‖(t : ℂ) ^ (s / 2 - 1) • P.f_modif t‖) (Set.Ioi (0:ℝ)) := hmell.1.norm
  have hnorm_int : ‖P.Λ₀ (s / 2)‖
      ≤ ∫ t in Set.Ioi (0:ℝ), ‖(t : ℂ) ^ (s / 2 - 1) • P.f_modif t‖ :=
    calc ‖P.Λ₀ (s / 2)‖ = ‖mellin P.f_modif (s / 2)‖ := by rw [hmell.2]
      _ ≤ _ := MeasureTheory.norm_integral_le_integral_norm _
  -- Step 4: split at t = 1 (`f_modif 1 = 0` by design) and majorize each band.
  have hsplit : (∫ t in Set.Ioi (0:ℝ), ‖(t : ℂ) ^ (s / 2 - 1) • P.f_modif t‖)
      = (∫ t in Set.Ioc (0:ℝ) 1, ‖(t : ℂ) ^ (s / 2 - 1) • P.f_modif t‖)
        + ∫ t in Set.Ioi (1:ℝ), ‖(t : ℂ) ^ (s / 2 - 1) • P.f_modif t‖ := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1),
      MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hintnorm.mono_set Set.Ioc_subset_Ioi_self)
        (hintnorm.mono_set (Set.Ioi_subset_Ioi zero_le_one))]
  have hhead : (∫ t in Set.Ioc (0:ℝ) 1, ‖(t : ℂ) ^ (s / 2 - 1) • P.f_modif t‖)
      ≤ ∫ _t in Set.Ioc (0:ℝ) 1, C₁ * C' := by
    refine MeasureTheory.setIntegral_mono_on (hintnorm.mono_set Set.Ioc_subset_Ioi_self) hKint1
      measurableSet_Ioc fun t ht => ?_
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · -- the seam t = 1: `f_modif 1 = 0` (the intervals deliberately don't join up)
      have hfm1 : P.f_modif 1 = 0 := by
        unfold WeakFEPair.f_modif
        rw [Pi.add_apply,
          Set.indicator_of_notMem (by simp : (1:ℝ) ∉ Set.Ioi (1:ℝ)),
          Set.indicator_of_notMem (by simp : (1:ℝ) ∉ Set.Ioo (0:ℝ) 1), add_zero]
      rw [← h1] at hfm1
      rw [hfm1, smul_zero, norm_zero]
      positivity
    · have h0 : (0:ℝ) < t := ht.1
      rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos h0, hwre]
      have hexpb : Real.exp (-p / t) ≤ C' * t ^ 2 := by
        have h := hC' (1/t) (by positivity)
        rw [mul_one_div, div_pow, one_pow, div_mul_eq_mul_div, one_mul,
          div_le_iff₀ (by positivity : (0:ℝ) < t ^ 2)] at h
        exact h
      have hb := hnorm_lt t h0 h1
      calc t ^ (s.re / 2 - 1) * ‖P.f_modif t‖
          ≤ t ^ (s.re / 2 - 1) * (t ^ (-(1/2:ℝ)) * (C₁ * Real.exp (-p / t))) :=
            mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg h0.le _)
        _ ≤ t ^ (s.re / 2 - 1) * (t ^ (-(1/2:ℝ)) * (C₁ * (C' * t ^ 2))) := by
            have hx1 := mul_le_mul_of_nonneg_left hexpb hC1pos.le
            have hx2 := mul_le_mul_of_nonneg_left hx1 (Real.rpow_nonneg h0.le (-(1/2:ℝ)))
            exact mul_le_mul_of_nonneg_left hx2 (Real.rpow_nonneg h0.le _)
        _ = (C₁ * C') * (t ^ (s.re / 2 - 1) * t ^ (-(1/2:ℝ)) * t ^ (2:ℕ)) := by ring
        _ ≤ C₁ * C' := by
            have hcollect : t ^ (s.re / 2 - 1) * t ^ (-(1/2:ℝ)) * t ^ (2:ℕ)
                = t ^ (s.re / 2 - 1 + -(1/2:ℝ) + 2) := by
              rw [← Real.rpow_natCast t 2, ← Real.rpow_add h0, ← Real.rpow_add h0]
              norm_num
            rw [hcollect]
            have hle1 : t ^ (s.re / 2 - 1 + -(1/2:ℝ) + 2) ≤ 1 :=
              Real.rpow_le_one h0.le h1.le (by linarith)
            calc (C₁ * C') * t ^ (s.re / 2 - 1 + -(1/2:ℝ) + 2) ≤ (C₁ * C') * 1 :=
                  mul_le_mul_of_nonneg_left hle1 (by positivity)
              _ = C₁ * C' := mul_one _
  have htail : (∫ t in Set.Ioi (1:ℝ), ‖(t : ℂ) ^ (s / 2 - 1) • P.f_modif t‖)
      ≤ ∫ t in Set.Ioi (1:ℝ), C₁ * Real.exp (-p * t) := by
    refine MeasureTheory.setIntegral_mono_on
      (hintnorm.mono_set (Set.Ioi_subset_Ioi zero_le_one)) hKint2
      measurableSet_Ioi fun t ht => ?_
    have h0 : (0:ℝ) < t := lt_trans one_pos ht
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos h0, hwre]
    have hle1 : t ^ (s.re / 2 - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (le_of_lt ht) (by linarith)
    calc t ^ (s.re / 2 - 1) * ‖P.f_modif t‖ ≤ 1 * (C₁ * Real.exp (-p * t)) :=
          mul_le_mul hle1 (hnorm_ge t ht) (norm_nonneg _) one_pos.le
      _ = C₁ * Real.exp (-p * t) := one_mul _
  -- Step 5: fold into the constant.
  have hΛK : ‖P.Λ₀ (s / 2)‖ ≤ K := by
    calc ‖P.Λ₀ (s / 2)‖ ≤ _ := hnorm_int
      _ = _ := hsplit
      _ ≤ (∫ _t in Set.Ioc (0:ℝ) 1, C₁ * C') + ∫ t in Set.Ioi (1:ℝ), C₁ * Real.exp (-p * t) :=
          add_le_add hhead htail
      _ = K := hKdef.symm
  have hK1pos : (0:ℝ) < max K 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hfin : ‖completedRiemannZeta₀ s‖ ≤ max K 1 := by
    rw [hval, norm_div]
    have h2n : ‖(2:ℂ)‖ = 2 := by norm_num
    rw [h2n]
    calc ‖P.Λ₀ (s / 2)‖ / 2 ≤ K / 2 := by linarith
      _ ≤ K := half_le_self hK0
      _ ≤ max K 1 := le_max_left _ _
  -- 1 ≤ ‖s‖·log ‖s‖ from ‖s‖ ≥ 2: 2·log 2 = log 4 ≥ 1 since e < 4.
  have hlog4 : (1:ℝ) ≤ 2 * Real.log 2 := by
    have h4 : (1:ℝ) ≤ Real.log 4 := by
      rw [Real.le_log_iff_exp_le (by norm_num : (0:ℝ) < 4)]
      calc Real.exp 1 ≤ 2.7182818286 := Real.exp_one_lt_d9.le
        _ ≤ 4 := by norm_num
    have h42 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      ring
    linarith
  have hxlx : (1:ℝ) ≤ ‖s‖ * Real.log ‖s‖ := by
    have hl2 : Real.log 2 ≤ Real.log ‖s‖ := Real.log_le_log two_pos hs
    have hl2nn : (0:ℝ) ≤ Real.log 2 := by linarith
    have hmul : 2 * Real.log 2 ≤ ‖s‖ * Real.log ‖s‖ :=
      mul_le_mul hs hl2 hl2nn (norm_nonneg s)
    linarith
  calc ‖completedRiemannZeta₀ s‖ ≤ max K 1 := hfin
    _ = Real.exp (Real.log (max K 1)) := (Real.exp_log hK1pos).symm
    _ ≤ Real.exp (max 1 (Real.log (max K 1)) * ‖s‖ * Real.log ‖s‖) := by
        apply Real.exp_le_exp.mpr
        have hCC0 : (0:ℝ) ≤ max 1 (Real.log (max K 1)) :=
          le_trans zero_le_one (le_max_left _ _)
        calc Real.log (max K 1) ≤ max 1 (Real.log (max K 1)) := le_max_right _ _
          _ = max 1 (Real.log (max K 1)) * 1 := (mul_one _).symm
          _ ≤ max 1 (Real.log (max K 1)) * (‖s‖ * Real.log ‖s‖) :=
              mul_le_mul_of_nonneg_left hxlx hCC0
          _ = max 1 (Real.log (max K 1)) * ‖s‖ * Real.log ‖s‖ := (mul_assoc _ _ _).symm

/-- **Step 1 — order-one growth**: `‖ξ(s)‖ ≤ exp(C·‖s‖·log ‖s‖)` for
`‖s‖ ≥ 2`. Assembly: Stirling for Γ (Mathlib), `‖ζ‖` bounded on
`Re ≥ 2`, the functional equation `completedRiemannZeta₀_one_sub` to
reflect, and the maximum principle (Phragmén–Lindelöf not required at
this exponent). -/
private theorem xi_growth :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 2 ≤ ‖s‖ →
      ‖xi s‖ ≤ Real.exp (C * ‖s‖ * Real.log ‖s‖) :=
  by
  -- n! ≤ n^n
  have hfact : ∀ n : ℕ, (Nat.factorial n : ℝ) ≤ (n : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      push_cast
      rw [Nat.factorial_succ]
      push_cast
      calc ((k:ℝ)+1) * (Nat.factorial k : ℝ) ≤ ((k:ℝ)+1) * (k:ℝ)^k := by
              apply mul_le_mul_of_nonneg_left ih (by positivity)
        _ ≤ ((k:ℝ)+1) * ((k:ℝ)+1)^k := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply pow_le_pow_left₀ (by positivity) (by linarith)
        _ = ((k:ℝ)+1)^(k+1) := by ring
  -- Gamma ≤ 1 on [1,2], via convexity and Gamma(1) = Gamma(2) = 1
  have hgamma12 : ∀ x : ℝ, 1 ≤ x → x ≤ 2 → Real.Gamma x ≤ 1 := by
    intro x hx1 hx2
    have hconv := Real.convexOn_Gamma
    have h1 : (1:ℝ) ∈ Set.Ioi (0:ℝ) := by norm_num
    have h2 : (2:ℝ) ∈ Set.Ioi (0:ℝ) := by norm_num
    have ha : (0:ℝ) ≤ 2 - x := by linarith
    have hb : (0:ℝ) ≤ x - 1 := by linarith
    have hab : (2 - x) + (x - 1) = 1 := by ring
    have hthis := hconv.2 h1 h2 ha hb hab
    simp only [smul_eq_mul] at hthis
    have hxeq : (2 - x) * 1 + (x - 1) * 2 = x := by ring
    rw [hxeq] at hthis
    rw [Real.Gamma_one, Real.Gamma_two] at hthis
    linarith [hthis]
  -- Real Gamma order-1 bound: Gamma(x) ≤ exp(4 x log x) for x ≥ 1. [1,2] is tight via
  -- convexity (needed since log x → 0 there); [2,∞) via ceiling + factorial ≤ n^n.
  have hgammareal : ∀ x : ℝ, 1 ≤ x → Real.Gamma x ≤ Real.exp (4 * x * Real.log x) := by
    intro x hx1
    by_cases hx2 : x ≤ 2
    · have hg1 : Real.Gamma x ≤ 1 := hgamma12 x hx1 hx2
      have hlognn : 0 ≤ Real.log x := Real.log_nonneg hx1
      calc Real.Gamma x ≤ 1 := hg1
        _ ≤ Real.exp (4 * x * Real.log x) := by
            rw [show (1:ℝ) = Real.exp 0 from Real.exp_zero.symm]
            apply Real.exp_le_exp.mpr
            positivity
    · push_neg at hx2
      have hx2' := hx2.le
      have hxn : x ≤ (⌈x⌉₊:ℝ) := Nat.le_ceil x
      have hn2 : (2:ℝ) ≤ (⌈x⌉₊:ℝ) := le_trans hx2' hxn
      have hmono : Real.Gamma x ≤ Real.Gamma (⌈x⌉₊:ℝ) :=
        Real.Gamma_strictMonoOn_Ici.monotoneOn (Set.mem_Ici.mpr hx2') (Set.mem_Ici.mpr hn2) hxn
      have hn2' : 2 ≤ ⌈x⌉₊ := by exact_mod_cast hn2
      obtain ⟨m, hm⟩ : ∃ m:ℕ, ⌈x⌉₊ = m+1 := ⟨⌈x⌉₊-1, by omega⟩
      have hgam_eq : Real.Gamma (⌈x⌉₊:ℝ) = (Nat.factorial m : ℝ) := by
        rw [hm]; push_cast; exact Real.Gamma_nat_eq_factorial m
      have hfact_m : (Nat.factorial m : ℝ) ≤ (m:ℝ)^m := hfact m
      have hnx : (⌈x⌉₊:ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
      have hm_le_2x : (m:ℝ) ≤ 2*x := by
        have hm_le_ceil : (m:ℝ) ≤ (⌈x⌉₊:ℝ) := by rw [hm]; push_cast; linarith
        linarith
      have hm_nonneg : (0:ℝ) ≤ (m:ℝ) := Nat.cast_nonneg m
      have h2x_pos : (0:ℝ) < 2*x := by linarith
      have step1 : (m:ℝ)^m ≤ (2*x)^m := pow_le_pow_left₀ hm_nonneg hm_le_2x m
      have step2 : (2*x:ℝ)^m ≤ (2*x)^(2*x) := by
        rw [← Real.rpow_natCast (2*x) m]
        apply Real.rpow_le_rpow_of_exponent_le (by linarith) hm_le_2x
      have hchain : Real.Gamma x ≤ (2*x)^(2*x) := by
        calc Real.Gamma x ≤ Real.Gamma (⌈x⌉₊:ℝ) := hmono
          _ = (Nat.factorial m :ℝ) := hgam_eq
          _ ≤ (m:ℝ)^m := hfact_m
          _ ≤ (2*x)^m := step1
          _ ≤ (2*x)^(2*x) := step2
      rw [Real.rpow_def_of_pos h2x_pos] at hchain
      have hlog2x : Real.log (2*x) = Real.log 2 + Real.log x :=
        Real.log_mul (by norm_num) (by linarith)
      have hlog2_le_logx : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
      calc Real.Gamma x ≤ Real.exp (Real.log (2*x) * (2*x)) := hchain
        _ ≤ Real.exp (4 * x * Real.log x) := by
            apply Real.exp_le_exp.mpr
            rw [hlog2x]
            nlinarith [hlog2_le_logx]
  -- Complex Gamma norm ≤ real Gamma of the real part, via Euler's integral (drops the phase).
  have hgammacplx : ∀ z : ℂ, 0 < z.re → ‖Complex.Gamma z‖ ≤ Real.Gamma z.re := by
    intro z hz
    rw [Complex.Gamma_eq_integral hz]
    simp only [Complex.GammaIntegral]
    have hcong : ∀ x ∈ Set.Ioi (0:ℝ), ‖(↑(Real.exp (-x)):ℂ) * (↑x:ℂ)^(z-1)‖
        = Real.exp (-x) * x ^ (z.re - 1) := by
      intro x hx
      rw [norm_mul, Complex.norm_real, Complex.norm_cpow_eq_rpow_re_of_pos hx]
      congr 1
      exact abs_of_pos (Real.exp_pos _)
    calc ‖∫ x in Set.Ioi (0:ℝ), (↑(Real.exp (-x)):ℂ) * (↑x:ℂ)^(z-1)‖
        ≤ ∫ x in Set.Ioi (0:ℝ), ‖(↑(Real.exp (-x)):ℂ) * (↑x:ℂ)^(z-1)‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ = ∫ x in Set.Ioi (0:ℝ), Real.exp (-x) * x ^ (z.re - 1) :=
          MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcong
      _ = Real.Gamma z.re := (Real.Gamma_eq_integral hz).symm
  -- π^(-s/2) has norm ≤ 1 when Re s ≥ 0 (also drops the phase, depends only on Re s).
  have hpibound : ∀ s : ℂ, 0 ≤ s.re → ‖(Real.pi:ℂ)^(-s/2)‖ ≤ 1 := by
    intro s hs
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    apply Real.rpow_le_one_of_one_le_of_nonpos (le_trans (by norm_num) Real.two_le_pi)
    simp
    linarith
  -- generic helpers for folding constants/sums into a single exponential
  have hK_le_exp : ∀ K : ℝ, K ≤ Real.exp K := fun K => by linarith [Real.add_one_le_exp K]
  have hexp_add : ∀ f K : ℝ, 0 ≤ f → 0 ≤ K → Real.exp f + Real.exp K ≤ Real.exp (f + K + 1) := by
    intro f K hf hK
    have h2e : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    have h1 : Real.exp f ≤ Real.exp (f+K) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp K ≤ Real.exp (f+K) := Real.exp_le_exp.mpr (by linarith)
    calc Real.exp f + Real.exp K ≤ Real.exp (f+K) + Real.exp (f+K) := by linarith
      _ = 2 * Real.exp (f+K) := by ring
      _ ≤ Real.exp 1 * Real.exp (f+K) := by
            apply mul_le_mul_of_nonneg_right h2e (Real.exp_pos _).le
      _ = Real.exp (f+K+1) := by rw [← Real.exp_add]; ring_nf
  -- riemannZeta bounded on Re s ≥ 2 by the (fixed) tail of the p = 2 Dirichlet series
  obtain ⟨Z, hZpos, hzetabound⟩ :
      ∃ Z : ℝ, 0 < Z ∧ ∀ s : ℂ, 2 ≤ s.re → ‖riemannZeta s‖ ≤ Z := by
    refine ⟨1 + ∑' n : ℕ, (1:ℝ)/(n:ℝ)^(2:ℝ), by positivity, fun s hs => ?_⟩
    have hs1 : (1:ℝ) < s.re := by linarith
    have hsne : s ≠ 0 := by
      intro h; rw [h] at hs1; norm_num at hs1
    rw [zeta_eq_tsum_one_div_nat_cpow hs1]
    have hsummable_bound : Summable (fun n : ℕ => (1:ℝ)/(n:ℝ)^(2:ℝ)) :=
      Real.summable_one_div_nat_rpow.mpr (by norm_num)
    have hsummable_target : Summable (fun n : ℕ => ‖(1:ℂ)/(n:ℂ)^s‖) := by
      have hb : Summable (fun n : ℕ => (1:ℂ)/(n:ℂ)^s) := Complex.summable_one_div_nat_cpow.mpr hs1
      exact hb.norm
    have hnormtsum := norm_tsum_le_tsum_norm hsummable_target
    have hcompare : (∑' n : ℕ, ‖(1:ℂ)/(n:ℂ)^s‖) ≤ ∑' n : ℕ, (1:ℝ)/(n:ℝ)^(2:ℝ) := by
      apply Summable.tsum_le_tsum _ hsummable_target hsummable_bound
      intro n
      rcases eq_or_ne n 0 with hn0 | hn0
      · simp [hn0, hsne]
      · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
        rw [norm_div, norm_one, Complex.norm_natCast_cpow_of_pos hnpos]
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        apply Real.rpow_le_rpow_of_exponent_le (by
          have : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hnpos
          linarith) hs
    linarith [hnormtsum, hcompare]
  -- Region A: Re s ≥ 2, via Λ = π^(-s/2) Γ(s/2) ζ(s) and the bounds above
  obtain ⟨C_A, hC_Apos, hregionA⟩ :
      ∃ C_A : ℝ, 0 < C_A ∧ ∀ s : ℂ, 2 ≤ s.re →
        ‖completedRiemannZeta₀ s‖ ≤ Real.exp (C_A * s.re * Real.log s.re) := by
    refine ⟨2+(Z+5/2)/(2*Real.log 2), by positivity, fun s hs => ?_⟩
    have hs1 : (1:ℝ) < s.re := by linarith
    have hzeta_id : completedRiemannZeta s
        = (Real.pi:ℂ)^(-s/2) * Complex.Gamma (s/2) * riemannZeta s := by
      rw [completedZeta_eq_tsum_of_one_lt_re hs1, zeta_eq_tsum_one_div_nat_cpow hs1]
    have hpi_le : ‖(Real.pi:ℂ)^(-s/2)‖ ≤ 1 := hpibound s (by linarith)
    have hre_eq : (s/2).re = s.re/2 := by simp
    have hgam_le : ‖Complex.Gamma (s/2)‖ ≤ Real.Gamma (s.re/2) := by
      have h := hgammacplx (s/2) (by rw [hre_eq]; linarith)
      rwa [hre_eq] at h
    have hgam_le2 : Real.Gamma (s.re/2) ≤ Real.exp (4*(s.re/2)*Real.log (s.re/2)) :=
      hgammareal (s.re/2) (by linarith)
    have hzeta_le : ‖riemannZeta s‖ ≤ Z := hzetabound s hs
    have hcz_bound : ‖completedRiemannZeta s‖ ≤ 1 * Real.exp (4*(s.re/2)*Real.log (s.re/2)) * Z := by
      rw [hzeta_id, norm_mul, norm_mul]
      gcongr
      exact hgam_le.trans hgam_le2
    have hlog_mono : Real.log (s.re/2) ≤ Real.log s.re :=
      Real.log_le_log (by linarith) (by linarith)
    have hcz_bound2 : ‖completedRiemannZeta s‖ ≤ Z * Real.exp (2*s.re*Real.log s.re) := by
      calc ‖completedRiemannZeta s‖ ≤ 1 * Real.exp (4*(s.re/2)*Real.log (s.re/2)) * Z := hcz_bound
        _ = Z * Real.exp (2*s.re*Real.log (s.re/2)) := by rw [one_mul]; ring_nf
        _ ≤ Z * Real.exp (2*s.re*Real.log s.re) := by
            gcongr
    have hlam0' : completedRiemannZeta₀ s = completedRiemannZeta s + 1/s + 1/(1-s) := by
      have heq := completedRiemannZeta_eq s
      rw [heq]; ring
    have hs_norm_ge : (2:ℝ) ≤ ‖s‖ := le_trans hs (Complex.re_le_norm s)
    have h1s_norm_ge : (1:ℝ) ≤ ‖(1:ℂ) - s‖ := by
      have h := norm_sub_norm_le s (1:ℂ)
      rw [norm_one] at h
      rw [show (1:ℂ)-s = -(s-1) by ring, norm_neg]
      linarith
    have h1 : ‖(1:ℂ)/s‖ = 1/‖s‖ := by rw [norm_div, norm_one]
    have h2 : ‖(1:ℂ)/(1-s)‖ = 1/‖(1:ℂ)-s‖ := by rw [norm_div, norm_one]
    have hlam0_bound : ‖completedRiemannZeta₀ s‖
        ≤ ‖completedRiemannZeta s‖ + 1/‖s‖ + 1/‖(1:ℂ)-s‖ := by
      rw [hlam0', ← h1, ← h2]
      exact norm_add₃_le
    have hsmall1 : 1/‖s‖ ≤ (1:ℝ)/2 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by linarith) hs_norm_ge
    have hsmall2 : 1/‖(1:ℂ)-s‖ ≤ (1:ℝ) := by
      rw [div_le_one (by linarith)]; exact h1s_norm_ge
    have hfinal1 : ‖completedRiemannZeta₀ s‖ ≤ Z * Real.exp (2*s.re*Real.log s.re) + 3/2 := by
      calc ‖completedRiemannZeta₀ s‖
          ≤ ‖completedRiemannZeta s‖ + 1/‖s‖ + 1/‖(1:ℂ)-s‖ := hlam0_bound
        _ ≤ Z * Real.exp (2*s.re*Real.log s.re) + 1/2 + 1 := by
            gcongr
        _ = Z * Real.exp (2*s.re*Real.log s.re) + 3/2 := by ring
    have hZexp : Z * Real.exp (2*s.re*Real.log s.re) ≤ Real.exp (Z + 2*s.re*Real.log s.re) := by
      calc Z * Real.exp (2*s.re*Real.log s.re)
          ≤ Real.exp Z * Real.exp (2*s.re*Real.log s.re) := by
            gcongr
            exact hK_le_exp Z
        _ = Real.exp (Z + 2*s.re*Real.log s.re) := (Real.exp_add _ _).symm
    have hfinal2 : ‖completedRiemannZeta₀ s‖
        ≤ Real.exp (Z + 2*s.re*Real.log s.re) + Real.exp (3/2) := by
      calc ‖completedRiemannZeta₀ s‖ ≤ Z * Real.exp (2*s.re*Real.log s.re) + 3/2 := hfinal1
        _ ≤ Real.exp (Z + 2*s.re*Real.log s.re) + Real.exp (3/2) := by
            gcongr
            exact hK_le_exp (3/2)
    have hlogsre_nonneg : (0:ℝ) ≤ Real.log s.re := Real.log_nonneg (by linarith)
    have hfinal3 : ‖completedRiemannZeta₀ s‖
        ≤ Real.exp ((Z + 2*s.re*Real.log s.re) + (3/2) + 1) := by
      apply hfinal2.trans
      apply hexp_add
      · nlinarith [hZpos.le]
      · norm_num
    have hlog2pos : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hsre_log_ge : 2 * Real.log 2 ≤ s.re * Real.log s.re := by
      have h1' : (2:ℝ) ≤ s.re := hs
      have h2' : Real.log 2 ≤ Real.log s.re := Real.log_le_log (by norm_num) hs
      have h3' : (0:ℝ) ≤ Real.log 2 := hlog2pos.le
      nlinarith
    have hZ52_bound : Z + 5/2 ≤ (Z+5/2)/(2*Real.log 2) * (s.re * Real.log s.re) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith [hsre_log_ge, hZpos]
    calc ‖completedRiemannZeta₀ s‖
        ≤ Real.exp ((Z + 2*s.re*Real.log s.re) + (3/2) + 1) := hfinal3
      _ = Real.exp (2*s.re*Real.log s.re + (Z + 5/2)) := by ring_nf
      _ ≤ Real.exp ((2+(Z+5/2)/(2*Real.log 2)) * s.re * Real.log s.re) := by
          apply Real.exp_le_exp.mpr
          nlinarith [hZ52_bound]
  -- Drop the machinery used only to build region A: keeps later `linarith`/`nlinarith`/`simp`
  -- calls from choking on an ever-growing local context (this is a large flat proof).
  clear hfact hgamma12 hgammareal hgammacplx hpibound hzetabound hZpos Z
  -- Region B: Re s ≤ -1, via the functional equation Λ₀(s) = Λ₀(1-s) reducing to region A
  have hregionB : ∀ s : ℂ, s.re ≤ -1 → 2 ≤ ‖s‖ →
      ‖completedRiemannZeta₀ s‖ ≤ Real.exp ((4*C_A) * ‖s‖ * Real.log ‖s‖) := by
    intro s hsre hsnorm
    have hrefl : completedRiemannZeta₀ s = completedRiemannZeta₀ (1 - s) := by
      have h := completedRiemannZeta₀_one_sub (1 - s)
      simpa using h
    have hre1s : (2:ℝ) ≤ (1-s).re := by simp; linarith
    have hbound1 : ‖completedRiemannZeta₀ (1-s)‖
        ≤ Real.exp (C_A * (1-s).re * Real.log (1-s).re) := hregionA (1-s) hre1s
    rw [hrefl]
    have hX_le : (1-s).re ≤ 2 * ‖s‖ := by
      have h1 : (1-s).re ≤ ‖(1:ℂ)-s‖ := Complex.re_le_norm _
      have h2 : ‖(1:ℂ)-s‖ ≤ 1 + ‖s‖ := by
        calc ‖(1:ℂ)-s‖ ≤ ‖(1:ℂ)‖ + ‖s‖ := norm_sub_le _ _
          _ = 1 + ‖s‖ := by rw [norm_one]
      linarith
    have hXpos : (2:ℝ) ≤ (1-s).re := hre1s
    have hYpos : (2:ℝ) ≤ ‖s‖ := hsnorm
    have hlogX_le : Real.log (1-s).re ≤ Real.log (2 * ‖s‖) :=
      Real.log_le_log (by linarith) hX_le
    have hlog2Y : Real.log (2*‖s‖) = Real.log 2 + Real.log ‖s‖ :=
      Real.log_mul (by norm_num) (by linarith)
    have hlog2_le : Real.log 2 ≤ Real.log ‖s‖ := Real.log_le_log (by norm_num) hYpos
    have hlogY_nonneg : (0:ℝ) ≤ Real.log ‖s‖ := Real.log_nonneg (by linarith)
    have hXlogX_le : (1-s).re * Real.log (1-s).re ≤ 4 * ‖s‖ * Real.log ‖s‖ := by
      have step1 : (1-s).re * Real.log (1-s).re ≤ (2*‖s‖) * Real.log (2*‖s‖) := by
        apply mul_le_mul hX_le hlogX_le (Real.log_nonneg (by linarith)) (by linarith)
      have step2 : (2*‖s‖) * Real.log (2*‖s‖) ≤ 4 * ‖s‖ * Real.log ‖s‖ := by
        rw [hlog2Y]
        nlinarith
      linarith
    calc ‖completedRiemannZeta₀ (1-s)‖ ≤ Real.exp (C_A * (1-s).re * Real.log (1-s).re) := hbound1
      _ ≤ Real.exp (C_A * (4 * ‖s‖ * Real.log ‖s‖)) := by
          apply Real.exp_le_exp.mpr
          have hmm := mul_le_mul_of_nonneg_left hXlogX_le hC_Apos.le
          nlinarith [hmm]
      _ = Real.exp (4*C_A * ‖s‖ * Real.log ‖s‖) := by ring_nf
  -- Region C — the bounded strip −1 < Re s < 2 (‖s‖ ≥ 2, so |Im s| is what's large here).
  -- Neither tool above reaches it: the Dirichlet series for ζ needs Re s > 1, and the
  -- reflection in region B only ever lands back at Re ≥ 2, never closing this middle band.
  -- What's needed is a genuine vertical-growth bound for Λ (or ζ) on a fixed strip — the
  -- classical route is a convexity/Phragmén–Lindelöf bound, or unfolding
  -- `WeakFEPair.Λ₀ = mellin f_modif` (`Mathlib/NumberTheory/LSeries/AbstractFuncEq.lean`)
  -- directly against the kernel decay (`isBigO_atTop_evenKernel_sub` /
  -- `isBigO_atTop_cosKernel_sub` in `HurwitzZetaEven.lean`); Mathlib has no packaged lemma
  -- for either — so it is proved above as `completedRiemannZeta₀_growth_on_strip`
  -- (Λ₀ = mellin f_modif against the kernel decay, two-band majorization; agent
  -- steps 1–3 at f99a015, steps 2/4/5 by hand from the ledger recipe @ 680b0f0).
  have hstrip : ∃ C_C : ℝ, 0 < C_C ∧ ∀ s : ℂ, -1 < s.re → s.re < 2 → 2 ≤ ‖s‖ →
      ‖completedRiemannZeta₀ s‖ ≤ Real.exp (C_C * ‖s‖ * Real.log ‖s‖) :=
    completedRiemannZeta₀_growth_on_strip
  obtain ⟨C_C, hC_Cpos, hstripbound⟩ := hstrip
  -- Combine regions A, B, C into one bound for Λ₀ valid for every s with ‖s‖ ≥ 2
  obtain ⟨C_L, hC_Lpos, hLam0bound⟩ :
      ∃ C_L : ℝ, 0 < C_L ∧ ∀ s : ℂ, 2 ≤ ‖s‖ →
        ‖completedRiemannZeta₀ s‖ ≤ Real.exp (C_L * ‖s‖ * Real.log ‖s‖) := by
    refine ⟨max C_A (max (4*C_A) C_C), by positivity, fun s hs => ?_⟩
    by_cases h2 : 2 ≤ s.re
    · have hb1 := hregionA s h2
      have hsre_le : s.re ≤ ‖s‖ := Complex.re_le_norm s
      have hlogmono : Real.log s.re ≤ Real.log ‖s‖ := Real.log_le_log (by linarith) hsre_le
      have hlognn : (0:ℝ) ≤ Real.log s.re := Real.log_nonneg (by linarith)
      have hstep : s.re * Real.log s.re ≤ ‖s‖ * Real.log ‖s‖ :=
        mul_le_mul hsre_le hlogmono hlognn (by linarith)
      calc ‖completedRiemannZeta₀ s‖ ≤ Real.exp (C_A * s.re * Real.log s.re) := hb1
        _ ≤ Real.exp (max C_A (max (4*C_A) C_C) * ‖s‖ * Real.log ‖s‖) := by
            apply Real.exp_le_exp.mpr
            have h1 : C_A ≤ max C_A (max (4*C_A) C_C) := le_max_left _ _
            have h2' : (0:ℝ) ≤ s.re * Real.log s.re := by positivity
            nlinarith [mul_le_mul h1 hstep h2' (le_trans hC_Apos.le h1)]
    · push_neg at h2
      by_cases hm1 : s.re ≤ -1
      · have hb2 := hregionB s hm1 hs
        calc ‖completedRiemannZeta₀ s‖ ≤ Real.exp ((4*C_A) * ‖s‖ * Real.log ‖s‖) := hb2
          _ ≤ Real.exp (max C_A (max (4*C_A) C_C) * ‖s‖ * Real.log ‖s‖) := by
              apply Real.exp_le_exp.mpr
              have h1 : (4*C_A) ≤ max C_A (max (4*C_A) C_C) :=
                le_trans (le_max_left _ _) (le_max_right _ _)
              have hlogY_nonneg : (0:ℝ) ≤ Real.log ‖s‖ := Real.log_nonneg (by linarith)
              nlinarith [mul_le_mul_of_nonneg_right h1
                (mul_nonneg (by linarith : (0:ℝ) ≤ ‖s‖) hlogY_nonneg)]
      · push_neg at hm1
        have hb3 := hstripbound s hm1 h2 hs
        calc ‖completedRiemannZeta₀ s‖ ≤ Real.exp (C_C * ‖s‖ * Real.log ‖s‖) := hb3
          _ ≤ Real.exp (max C_A (max (4*C_A) C_C) * ‖s‖ * Real.log ‖s‖) := by
              apply Real.exp_le_exp.mpr
              have h1 : C_C ≤ max C_A (max (4*C_A) C_C) :=
                le_trans (le_max_right _ _) (le_max_right _ _)
              have hlogY_nonneg : (0:ℝ) ≤ Real.log ‖s‖ := Real.log_nonneg (by linarith)
              nlinarith [mul_le_mul_of_nonneg_right h1
                (mul_nonneg (by linarith : (0:ℝ) ≤ ‖s‖) hlogY_nonneg)]
  -- Drop the region A/B/C machinery now that it is baked into `hLam0bound`; same reason
  -- as the earlier `clear` — keep the local context small for the automation below.
  clear hregionA hregionB hstripbound hC_Apos hC_Cpos C_A C_C
  -- Final step: unwind xi = s(s-1)/2 · Λ₀ + 1/2 into the claimed bound
  have hlog2pos : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(1 + C_L) + (5/2)/(2*Real.log 2), by positivity, fun s hs => ?_⟩
  have hxpos : (0:ℝ) < ‖s‖ := by linarith only [hs]
  have hlogY_nonneg : (0:ℝ) ≤ Real.log ‖s‖ := Real.log_nonneg (by linarith only [hs])
  have hYlogY_nonneg : (0:ℝ) ≤ ‖s‖ * Real.log ‖s‖ := mul_nonneg hxpos.le hlogY_nonneg
  have hs1_le : ‖s - 1‖ ≤ 2 * ‖s‖ := by
    calc ‖s-1‖ ≤ ‖s‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
      _ = ‖s‖ + 1 := by rw [norm_one]
      _ ≤ 2 * ‖s‖ := by linarith only [hs]
  have hpoly : ‖s‖ * ‖s-1‖ / 2 ≤ Real.exp (‖s‖ * Real.log ‖s‖) := by
    calc ‖s‖ * ‖s-1‖ / 2 ≤ ‖s‖ * (2*‖s‖) / 2 := by gcongr
      _ = Real.exp (2 * Real.log ‖s‖) := by
          rw [show (2:ℝ) * Real.log ‖s‖ = Real.log ‖s‖ + Real.log ‖s‖ by ring,
              Real.exp_add, Real.exp_log hxpos]
          ring
      _ ≤ Real.exp (‖s‖ * Real.log ‖s‖) := by
          apply Real.exp_le_exp.mpr
          exact mul_le_mul_of_nonneg_right hs hlogY_nonneg
  have hxi_le : ‖xi s‖ ≤ ‖s‖ * ‖s-1‖ / 2 * ‖completedRiemannZeta₀ s‖ + 1/2 := by
    unfold xi
    calc ‖s * (s-1)/2 * completedRiemannZeta₀ s + 1/2‖
        ≤ ‖s*(s-1)/2 * completedRiemannZeta₀ s‖ + ‖(1:ℂ)/2‖ := norm_add_le _ _
      _ = ‖s‖ * ‖s-1‖ / 2 * ‖completedRiemannZeta₀ s‖ + 1/2 := by
          rw [norm_mul, norm_div, norm_mul, norm_div, norm_one]
          norm_num
  have hLam0s := hLam0bound s hs
  have hcomb1 : ‖s‖ * ‖s-1‖ / 2 * ‖completedRiemannZeta₀ s‖
      ≤ Real.exp (‖s‖ * Real.log ‖s‖) * Real.exp (C_L * ‖s‖ * Real.log ‖s‖) := by
    apply mul_le_mul hpoly hLam0s (norm_nonneg _) (Real.exp_pos _).le
  have hcomb2 : Real.exp (‖s‖ * Real.log ‖s‖) * Real.exp (C_L * ‖s‖ * Real.log ‖s‖)
      = Real.exp ((1+C_L) * ‖s‖ * Real.log ‖s‖) := by
    rw [← Real.exp_add]; ring_nf
  have hfinal1 : ‖xi s‖ ≤ Real.exp ((1+C_L) * ‖s‖ * Real.log ‖s‖) + 1/2 := by
    calc ‖xi s‖ ≤ ‖s‖ * ‖s-1‖ / 2 * ‖completedRiemannZeta₀ s‖ + 1/2 := hxi_le
      _ ≤ Real.exp (‖s‖ * Real.log ‖s‖) * Real.exp (C_L * ‖s‖ * Real.log ‖s‖) + 1/2 := by
          linarith only [hcomb1]
      _ = Real.exp ((1+C_L) * ‖s‖ * Real.log ‖s‖) + 1/2 := by rw [hcomb2]
  clear hxi_le hcomb1 hcomb2 hLam0s hpoly hs1_le
  have hfinal2 : ‖xi s‖ ≤ Real.exp ((1+C_L) * ‖s‖ * Real.log ‖s‖) + Real.exp (3/2) := by
    have h32 : (1:ℝ)/2 ≤ Real.exp (3/2) := by
      linarith only [hK_le_exp (3/2 : ℝ)]
    linarith only [hfinal1, h32]
  have hfinal3 : ‖xi s‖ ≤ Real.exp (((1+C_L) * ‖s‖ * Real.log ‖s‖) + (3/2) + 1) := by
    apply hfinal2.trans
    apply hexp_add
    · positivity
    · norm_num
  clear hfinal1 hfinal2
  have hsre_log_ge : 2 * Real.log 2 ≤ ‖s‖ * Real.log ‖s‖ := by
    have h2' : Real.log 2 ≤ Real.log ‖s‖ := Real.log_le_log (by norm_num) hs
    exact mul_le_mul hs h2' hlog2pos.le hxpos.le
  have hscale : (5/2 : ℝ) ≤ (5/2)/(2*Real.log 2) * (‖s‖ * Real.log ‖s‖) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left hsre_log_ge (by norm_num)
  calc ‖xi s‖ ≤ Real.exp (((1+C_L) * ‖s‖ * Real.log ‖s‖) + (3/2) + 1) := hfinal3
    _ = Real.exp ((1+C_L) * ‖s‖ * Real.log ‖s‖ + 5/2) := by ring_nf
    _ ≤ Real.exp (((1+C_L) + (5/2)/(2*Real.log 2)) * ‖s‖ * Real.log ‖s‖) := by
        apply Real.exp_le_exp.mpr
        nlinarith only [hscale]

/-- **Step 2 — the zero count from Jensen**: given the growth bound,
the divisor of ξ on the ball of radius R sums to `O(R log R)`.
Stated hypothesis-form so it composes with `xi_growth` and is provable
now from `MeromorphicOn.circleAverage_log_norm` alone: Jensen turns the
circle average of `log ‖ξ‖` (≤ C·2R·log(2R) by growth at radius 2R)
against `ξ(0) = ½` into the divisor sum weighted by `log(2R/‖u‖) ≥ log 2`
on `‖u‖ ≤ R`. -/
private theorem xi_zeroCount_of_growth
    (hgrowth : ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 2 ≤ ‖s‖ →
      ‖xi s‖ ≤ Real.exp (C * ‖s‖ * Real.log ‖s‖)) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 2 ≤ R →
      (∑ᶠ u, ((MeromorphicOn.divisor xi (Metric.closedBall 0 R)) u : ℝ))
        ≤ C * R * Real.log R := by
  obtain ⟨C₀, hC₀pos, hC₀⟩ := hgrowth
  have hlog2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(4 * C₀ + 1/2) / Real.log 2, div_pos (by linarith) hlog2, fun R hR => ?_⟩
  have hRpos : (0:ℝ) < R := by linarith
  have hR2pos : (0:ℝ) < 2 * R := by linarith
  have hR2ne : (2 * R : ℝ) ≠ 0 := ne_of_gt hR2pos
  have habs2R : |(2 * R : ℝ)| = 2 * R := abs_of_pos hR2pos
  -- `xi` is entire, hence analytic (and meromorphic) on every set whatsoever.
  have hxiAnalyticAll : ∀ s : Set ℂ, AnalyticOnNhd ℂ xi s :=
    fun s z _ => xi_differentiable.analyticAt z
  -- Jensen's formula at center `0`, radius `2R`.
  have hJensen := MeromorphicOn.circleAverage_log_norm hR2ne
    (hxiAnalyticAll (Metric.closedBall (0:ℂ) |2 * R|)).meromorphicOn
  rw [habs2R] at hJensen
  -- The trailing coefficient of `xi` at `0` is `xi 0 = 1/2`.
  have hxi0ne : xi 0 ≠ 0 := by rw [xi_zero]; norm_num
  have htrailing : meromorphicTrailingCoeffAt xi 0 = xi 0 :=
    (xi_differentiable.analyticAt 0).meromorphicTrailingCoeffAt_of_ne_zero hxi0ne
  rw [htrailing, xi_zero] at hJensen
  have hlog_half : Real.log ‖(1/2 : ℂ)‖ = -Real.log 2 := by
    have hxi0norm : ‖(1/2 : ℂ)‖ = (1/2 : ℝ) := by norm_num
    rw [hxi0norm, one_div, Real.log_inv]
  rw [hlog_half] at hJensen
  -- Fold the two "removed point" terms of Jensen's formula into one finsum, matching
  -- `countingFunction_finsum_eq_finsum_add` run backwards.
  set D : ℂ → ℤ := ⇑(MeromorphicOn.divisor xi (Metric.closedBall (0:ℂ) (2 * R))) with hDdef
  have hDfin : (Function.support D).Finite :=
    (MeromorphicOn.divisor xi (Metric.closedBall (0:ℂ) (2 * R))).finiteSupport
      (isCompact_closedBall 0 (2 * R))
  have hCount := countingFunction_finsum_eq_finsum_add (c := (0:ℂ)) (R := 2 * R) (D := D)
    hR2ne hDfin
  simp only [zero_sub, norm_neg] at hJensen hCount
  rw [← hCount] at hJensen
  -- hJensen : Real.circleAverage (fun x => Real.log ‖xi x‖) 0 (2 * R)
  --   = (∑ᶠ u, (D u : ℝ) * (Real.log (2 * R) - Real.log ‖u‖)) + (-Real.log 2)
  -- The growth bound, transported to the circle of radius `2R`.
  have hgrowthCircle : Real.circleAverage (fun x => Real.log ‖xi x‖) 0 (2 * R)
      ≤ C₀ * (2 * R) * Real.log (2 * R) := by
    apply Real.circleAverage_mono_on_of_le_circle
    · exact circleIntegrable_log_norm_meromorphicOn
        (hxiAnalyticAll (Metric.sphere (0:ℂ) |2 * R|)).meromorphicOn
    · intro x hx
      simp only [Metric.mem_sphere, Complex.dist_eq, sub_zero, habs2R] at hx
      have hxnorm : (2:ℝ) ≤ ‖x‖ := by rw [hx]; linarith
      have hbound := hC₀ x hxnorm
      rw [hx] at hbound
      rcases eq_or_lt_of_le (norm_nonneg (xi x)) with heq | hpos
      · rw [← heq, Real.log_zero]
        have hlog2Rnn : (0:ℝ) ≤ Real.log (2 * R) := Real.log_nonneg (by linarith)
        exact mul_nonneg (mul_nonneg hC₀pos.le hR2pos.le) hlog2Rnn
      · calc Real.log ‖xi x‖
            ≤ Real.log (Real.exp (C₀ * (2 * R) * Real.log (2 * R))) :=
              Real.log_le_log hpos hbound
          _ = C₀ * (2 * R) * Real.log (2 * R) := Real.log_exp _
  have hSumBound : (∑ᶠ u, (D u : ℝ) * (Real.log (2 * R) - Real.log ‖u‖))
      ≤ C₀ * (2 * R) * Real.log (2 * R) + Real.log 2 := by
    linarith [hJensen, hgrowthCircle]
  -- `D` is nonnegative: `xi` is entire, so its divisor never dips negative.
  have hDnonneg : ∀ u : ℂ, (0:ℤ) ≤ D u :=
    fun u => MeromorphicOn.AnalyticOnNhd.divisor_nonneg
      (hxiAnalyticAll (Metric.closedBall (0:ℂ) (2 * R))) u
  -- The divisor on the small ball is the restriction of the divisor on the big ball.
  have hrestrict : (MeromorphicOn.divisor xi (Metric.closedBall (0:ℂ) (2 * R))).restrict
      (Metric.closedBall_subset_closedBall (show R ≤ 2 * R by linarith))
        = MeromorphicOn.divisor xi (Metric.closedBall (0:ℂ) R) :=
    MeromorphicOn.divisor_restrict (hxiAnalyticAll (Metric.closedBall (0:ℂ) (2 * R))).meromorphicOn
      (Metric.closedBall_subset_closedBall (show R ≤ 2 * R by linarith))
  -- Pointwise domination: each zero at `‖u‖ ≤ R` contributes at least `log 2` per unit of
  -- multiplicity to the Jensen sum on the `2R`-ball; zeros further out contribute `≥ 0`.
  have hpointwise : ∀ u : ℂ,
      Real.log 2 * ((MeromorphicOn.divisor xi (Metric.closedBall (0:ℂ) R)) u : ℝ)
        ≤ (D u : ℝ) * (Real.log (2 * R) - Real.log ‖u‖) := by
    intro u
    have hDu_nonneg : (0:ℝ) ≤ (D u : ℝ) := by exact_mod_cast hDnonneg u
    by_cases hu : ‖u‖ ≤ R
    · have huR : u ∈ Metric.closedBall (0:ℂ) R := by simpa using hu
      have heqD : ((MeromorphicOn.divisor xi (Metric.closedBall (0:ℂ) R)) u : ℝ) = (D u : ℝ) := by
        rw [← hrestrict, Function.locallyFinsuppWithin.restrict_apply]
        simp [huR, hDdef]
      rw [heqD]
      have hloguleR : Real.log ‖u‖ ≤ Real.log R := by
        rcases eq_or_lt_of_le (norm_nonneg u) with h0 | h0
        · rw [← h0, Real.log_zero]
          linarith [Real.log_nonneg (show (1:ℝ) ≤ R by linarith)]
        · exact Real.log_le_log h0 hu
      have hsplit : Real.log (2 * R) = Real.log 2 + Real.log R :=
        Real.log_mul (by norm_num) (by linarith)
      have hge : Real.log 2 ≤ Real.log (2 * R) - Real.log ‖u‖ := by
        rw [hsplit]; linarith [hloguleR]
      calc Real.log 2 * (D u : ℝ)
          ≤ (Real.log (2 * R) - Real.log ‖u‖) * (D u : ℝ) :=
            mul_le_mul_of_nonneg_right hge hDu_nonneg
        _ = (D u : ℝ) * (Real.log (2 * R) - Real.log ‖u‖) := mul_comm _ _
    · push_neg at hu
      have huR : u ∉ Metric.closedBall (0:ℂ) R := by simpa using hu
      have heq0 : ((MeromorphicOn.divisor xi (Metric.closedBall (0:ℂ) R)) u : ℝ) = 0 := by
        rw [(MeromorphicOn.divisor xi (Metric.closedBall (0:ℂ) R)).apply_eq_zero_of_notMem huR]
        norm_num
      rw [heq0, mul_zero]
      by_cases hu2 : u ∈ Metric.closedBall (0:ℂ) (2 * R)
      · have hnorm2R : ‖u‖ ≤ 2 * R := by simpa using hu2
        have hloguleR2 : Real.log ‖u‖ ≤ Real.log (2 * R) := by
          rcases eq_or_lt_of_le (norm_nonneg u) with h0 | h0
          · rw [← h0, Real.log_zero]
            linarith [Real.log_nonneg (show (1:ℝ) ≤ 2 * R by linarith)]
          · exact Real.log_le_log h0 hnorm2R
        exact mul_nonneg hDu_nonneg (by linarith)
      · have hD0 : D u = 0 :=
          (MeromorphicOn.divisor xi (Metric.closedBall (0:ℂ) (2 * R))).apply_eq_zero_of_notMem hu2
        have hD0' : (D u : ℝ) = 0 := by exact_mod_cast hD0
        simp [hD0']
  -- Finiteness of the relevant supports, for `finsum_le_finsum'`.
  have hsupp2 : (Function.support
      (fun u => (D u : ℝ) * (Real.log (2 * R) - Real.log ‖u‖))).Finite := by
    apply hDfin.subset
    intro u hu
    simp only [Function.mem_support, ne_eq] at hu ⊢
    intro hcon
    apply hu
    rw [hcon]
    simp
  have hsupp1 : (Function.support (fun u => Real.log 2 *
      ((MeromorphicOn.divisor xi (Metric.closedBall (0:ℂ) R)) u : ℝ))).Finite := by
    apply hsupp2.subset
    intro u hu
    simp only [Function.mem_support, ne_eq] at hu ⊢
    intro hcon
    apply hu
    have hfnonneg : (0:ℝ) ≤ Real.log 2 *
        ((MeromorphicOn.divisor xi (Metric.closedBall (0:ℂ) R)) u : ℝ) :=
      mul_nonneg hlog2.le (by exact_mod_cast
        (MeromorphicOn.AnalyticOnNhd.divisor_nonneg (hxiAnalyticAll _) u))
    have hle := hpointwise u
    rw [hcon] at hle
    exact le_antisymm hle hfnonneg
  -- Assemble: `log 2 * T ≤ ∑ᶠ (Jensen terms) ≤ growth bound`.
  have hlog2T_le0 : Real.log 2 *
      (∑ᶠ u, ((MeromorphicOn.divisor xi (Metric.closedBall (0:ℂ) R)) u : ℝ))
      ≤ C₀ * (2 * R) * Real.log (2 * R) + Real.log 2 := by
    calc Real.log 2 * (∑ᶠ u, ((MeromorphicOn.divisor xi (Metric.closedBall (0:ℂ) R)) u : ℝ))
        = ∑ᶠ u, Real.log 2 * ((MeromorphicOn.divisor xi (Metric.closedBall (0:ℂ) R)) u : ℝ) :=
          mul_finsum _ _
      _ ≤ ∑ᶠ u, (D u : ℝ) * (Real.log (2 * R) - Real.log ‖u‖) :=
          finsum_le_finsum' hsupp1 hsupp2 hpointwise
      _ ≤ C₀ * (2 * R) * Real.log (2 * R) + Real.log 2 := hSumBound
  have hab : Real.log 2 ≤ Real.log R := Real.log_le_log (by norm_num) hR
  have hstep1 : 2 * C₀ * R * Real.log 2 ≤ 2 * C₀ * R * Real.log R :=
    mul_le_mul_of_nonneg_left hab (by positivity)
  have hRlogRge : 2 * Real.log 2 ≤ R * Real.log R :=
    mul_le_mul hR hab hlog2.le hRpos.le
  have hsplit2R : Real.log (2 * R) = Real.log 2 + Real.log R :=
    Real.log_mul (by norm_num) (by linarith)
  rw [hsplit2R] at hlog2T_le0
  have hfin : Real.log 2 * (∑ᶠ u, ((MeromorphicOn.divisor xi (Metric.closedBall (0:ℂ) R)) u : ℝ))
      ≤ (4 * C₀ + 1/2) * (R * Real.log R) := by
    nlinarith [hlog2T_le0, hstep1, hRlogRge]
  have hringeq : (4 * C₀ + 1/2) / Real.log 2 * R * Real.log R
      = (4 * C₀ + 1/2) * (R * Real.log R) / Real.log 2 := by ring
  rw [hringeq]
  exact (le_div_iff₀ hlog2).mpr (by nlinarith [hfin])

/-- Step 2, closed form (fires once `xi_growth` lands). -/
private theorem xi_zeroCount :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 2 ≤ R →
      (∑ᶠ u, ((MeromorphicOn.divisor xi (Metric.closedBall 0 R)) u : ℝ))
        ≤ C * R * Real.log R :=
  xi_zeroCount_of_growth xi_growth

end RH.Thesis.Xi

end

section

namespace RH.Thesis

open Xi

private def DominationHypothesis : Prop :=
  ∀ ρ₀ : ℂ, xi ρ₀ = 0 → ρ₀.re ≠ 1 / 2 →
    ∃ x : ℝ, 1 < x ∧ ∃ g : ℝ → ℝ, IsWindow x g ∧ weilForm x g < 0

private theorem weil_criterion_of_domination (hdom : DominationHypothesis) :
    StabilityHypothesis → ∀ s : ℂ, IsNontrivialZero s → s.re = 1 / 2 := by
  intro hstab s hs
  by_contra hne
  have hxi : xi s = 0 := (xi_zero_iff s).mpr hs
  obtain ⟨x, hx, g, hg, hneg⟩ := hdom s hxi hne
  have hpos : 0 ≤ weilForm x g := hstab x hx g hg
  linarith

end RH.Thesis

end

section

namespace RH.Thesis.ArchKernel

open Complex

/-- Step 1: the Weierstrass factor at the archimedean place —
`(1 + w/(n+1))·e^{−w/(n+1)}`, the `n`-th local factor of `1/Γ`. -/
private noncomputable def weierstrassFactor (n : ℕ) (w : ℂ) : ℂ :=
  (1 + w / ((n : ℂ) + 1)) * Complex.exp (-w / ((n : ℂ) + 1))

/-- Step 2: pointwise multipliability of the factors. -/
private lemma multipliable_weierstrassFactor (w : ℂ) :
    Multipliable fun n : ℕ => weierstrassFactor n w := by
  have hsum : Summable (fun n : ℕ => weierstrassFactor n w - 1) := by
    -- eventually ‖w/(n+1)‖ ≤ 1; compare with 3‖w‖²/(n+1)² there
    have hbase : Summable (fun n : ℕ => 3 * ‖w‖ ^ 2 * (1 / ((n : ℝ) + 1) ^ 2)) := by
      apply Summable.mul_left
      have h : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
        (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
      have h2 := (summable_nat_add_iff 1).mpr h
      push_cast at h2; exact h2
    refine hbase.of_norm_bounded_eventually ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [Filter.eventually_ge_atTop ⌈‖w‖⌉₊] with n hn
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hwn : ‖w‖ ≤ (n : ℝ) + 1 := by
      calc ‖w‖ ≤ (⌈‖w‖⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ (n : ℝ) := by exact_mod_cast hn
        _ ≤ (n : ℝ) + 1 := by linarith
    set u : ℂ := w / ((n : ℂ) + 1) with hu
    have hnc : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    have hnu : ‖u‖ = ‖w‖ / ((n : ℝ) + 1) := by
      rw [hu, hnc, norm_div, Complex.norm_real, Real.norm_of_nonneg hn1.le]
    have hu1 : ‖u‖ ≤ 1 := by
      rw [hnu, div_le_one hn1]; exact hwn
    have hfac : weierstrassFactor n w - 1
        = (Complex.exp (-u) - 1 - (-u)) + u * (Complex.exp (-u) - 1) := by
      rw [weierstrassFactor, hu]; ring
    have h1 : ‖Complex.exp (-u) - 1 - (-u)‖ ≤ ‖(-u)‖ ^ 2 :=
      Complex.norm_exp_sub_one_sub_id_le (by simpa using hu1)
    have h2 : ‖Complex.exp (-u) - 1‖ ≤ 2 * ‖(-u)‖ :=
      Complex.norm_exp_sub_one_le (by simpa using hu1)
    have hb : ‖weierstrassFactor n w - 1‖ ≤ 3 * ‖u‖ ^ 2 := by
      rw [hfac]
      calc ‖(Complex.exp (-u) - 1 - (-u)) + u * (Complex.exp (-u) - 1)‖
          ≤ ‖Complex.exp (-u) - 1 - (-u)‖ + ‖u‖ * ‖Complex.exp (-u) - 1‖ := by
            rw [← norm_mul]; exact norm_add_le _ _
        _ ≤ ‖u‖ ^ 2 + ‖u‖ * (2 * ‖u‖) := by
            gcongr
            · simpa using h1
            · simpa using h2
        _ = 3 * ‖u‖ ^ 2 := by ring
    calc ‖weierstrassFactor n w - 1‖ ≤ 3 * ‖u‖ ^ 2 := hb
      _ = 3 * (‖w‖ / ((n : ℝ) + 1)) ^ 2 := by rw [hnu]
      _ = 3 * ‖w‖ ^ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by field_simp
  have := Complex.multipliable_one_add_of_summable hsum
  refine this.congr fun n => by ring

/-- Step 3: the finite identity — `1/GammaSeq` IS the partial product
(`1/GammaSeq_n = w·e^{w(H_n − log n)}·∏_{k<n} factor_k`). -/
private lemma one_div_GammaSeq_eq (w : ℂ) (n : ℕ) (hn : 0 < n) :
    (Complex.GammaSeq w n)⁻¹ =
      w * Complex.exp (w * (((harmonic n : ℝ) : ℂ) - (Real.log n : ℂ))) *
        ∏ k ∈ Finset.range n, weierstrassFactor k w := by
  have hn0 : ((n : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hkne : ∀ k : ℕ, ((k : ℂ) + 1) ≠ 0 := by
    intro k h
    have h0 := congrArg Complex.re h
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re,
      Complex.zero_re] at h0
    have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hF : ((n.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  set P : ℂ := ∏ k ∈ Finset.range n, (1 + w / ((k : ℂ) + 1)) with hP
  set Hc : ℂ := ((harmonic n : ℝ) : ℂ) with hHc
  set Lc : ℂ := ((Real.log n : ℝ) : ℂ) with hLc
  -- the harmonic number as the finite sum of inverses, over ℂ
  have hharmgen : ∀ m : ℕ, ((harmonic m : ℝ) : ℂ)
      = ∑ k ∈ Finset.range m, ((k : ℂ) + 1)⁻¹ := by
    intro m
    induction m with
    | zero => simp [harmonic]
    | succ m ih =>
        rw [harmonic_succ, Finset.sum_range_succ, ← ih]
        push_cast
        ring
  have hharm : Hc = ∑ k ∈ Finset.range n, ((k : ℂ) + 1)⁻¹ := by
    rw [hHc]
    exact hharmgen n
  -- the factor product splits as P · exp(−w·H_n)
  have hsplit : ∏ k ∈ Finset.range n, weierstrassFactor k w
      = P * Complex.exp (-(w * Hc)) := by
    have hterm : ∀ k : ℕ, weierstrassFactor k w
        = (1 + w / ((k : ℂ) + 1)) * Complex.exp (-(w * ((k : ℂ) + 1)⁻¹)) := by
      intro k
      rw [weierstrassFactor]
      congr 2
      rw [div_eq_mul_inv]
      ring
    rw [Finset.prod_congr rfl fun k _ => hterm k, Finset.prod_mul_distrib,
      ← Complex.exp_sum, hP]
    congr 1
    congr 1
    rw [hharm, Finset.mul_sum, Finset.sum_neg_distrib]
  -- peel j = 0 from the GammaSeq denominator
  have hpeel : ∏ j ∈ Finset.range (n + 1), (w + (j : ℂ))
      = (∏ k ∈ Finset.range n, (w + ((k : ℂ) + 1))) * w := by
    rw [Finset.prod_range_succ']
    congr 1
    · refine Finset.prod_congr rfl fun k _ => ?_
      push_cast
      ring
    · simp
  -- the factorial as the product of (k+1)
  have hfact : ((n.factorial : ℕ) : ℂ) = ∏ k ∈ Finset.range n, ((k : ℂ) + 1) := by
    rw [← Finset.prod_range_add_one_eq_factorial]
    push_cast
    rfl
  -- regroup: ∏(w + (k+1)) = P · n!
  have hfacprod : ∏ k ∈ Finset.range n, (w + ((k : ℂ) + 1))
      = P * ((n.factorial : ℕ) : ℂ) := by
    rw [hP, hfact, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    field_simp
    ring
  -- the power as an exponential
  have hcpow : (n : ℂ) ^ w = Complex.exp (Lc * w) := by
    rw [Complex.cpow_def_of_ne_zero hn0]
    congr 1
    rw [hLc, Complex.ofReal_log (by positivity : (0 : ℝ) ≤ (n : ℝ))]
    norm_num
  -- assemble
  rw [Complex.GammaSeq, inv_div, hsplit, hpeel, hfacprod, hcpow]
  have hexp : Complex.exp (w * (Hc - Lc)) * Complex.exp (-(w * Hc))
      = Complex.exp (-(Lc * w)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [show w * Complex.exp (w * (Hc - Lc)) * (P * Complex.exp (-(w * Hc)))
      = w * P * (Complex.exp (w * (Hc - Lc)) * Complex.exp (-(w * Hc))) from by ring,
    hexp, Complex.exp_neg]
  field_simp [Complex.exp_ne_zero]

/-- Step 4: the Weierstrass product for `1/Γ`, POINTWISE on the right
half-plane — limits of step 3 (`GammaSeq_tendsto_Gamma` ×
`tendsto_harmonic_sub_log` × step 2). No uniformity needed. -/
private lemma one_div_Gamma_eq_weierstrass {w : ℂ} (hw : 0 < w.re) :
    (Complex.Gamma w)⁻¹ =
      w * Complex.exp (w * (Real.eulerMascheroniConstant : ℂ)) *
        ∏' n : ℕ, weierstrassFactor n w := by
  have hΓne : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hw
  have h1 : Filter.Tendsto (fun n : ℕ => (Complex.GammaSeq w n)⁻¹)
      Filter.atTop (nhds (Complex.Gamma w)⁻¹) :=
    (Complex.GammaSeq_tendsto_Gamma w).inv₀ hΓne
  have hexp : Filter.Tendsto
      (fun n : ℕ =>
        Complex.exp (w * (((harmonic n : ℝ) : ℂ) - (Real.log n : ℂ))))
      Filter.atTop
      (nhds (Complex.exp (w * (Real.eulerMascheroniConstant : ℂ)))) := by
    have hreal : Filter.Tendsto (fun n : ℕ => (harmonic n : ℝ) - Real.log n)
        Filter.atTop (nhds Real.eulerMascheroniConstant) :=
      Real.tendsto_harmonic_sub_log
    have hcast : Filter.Tendsto
        (fun n : ℕ => (((harmonic n : ℝ) - Real.log n : ℝ) : ℂ))
        Filter.atTop (nhds ((Real.eulerMascheroniConstant : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp hreal
    have hmul : Filter.Tendsto
        (fun n : ℕ => w * (((harmonic n : ℝ) - Real.log n : ℝ) : ℂ))
        Filter.atTop (nhds (w * (Real.eulerMascheroniConstant : ℂ))) :=
      tendsto_const_nhds.mul hcast
    have hcomp := (Complex.continuous_exp.tendsto _).comp hmul
    refine hcomp.congr fun n => ?_
    push_cast
    rfl
  have hprod : Filter.Tendsto
      (fun n : ℕ => ∏ k ∈ Finset.range n, weierstrassFactor k w)
      Filter.atTop (nhds (∏' k : ℕ, weierstrassFactor k w)) :=
    (multipliable_weierstrassFactor w).hasProd.tendsto_prod_nat
  have h2 : Filter.Tendsto
      (fun n : ℕ =>
        w * Complex.exp (w * (((harmonic n : ℝ) : ℂ) - (Real.log n : ℂ)))
          * ∏ k ∈ Finset.range n, weierstrassFactor k w)
      Filter.atTop
      (nhds (w * Complex.exp (w * (Real.eulerMascheroniConstant : ℂ))
        * ∏' k : ℕ, weierstrassFactor k w)) :=
    (tendsto_const_nhds.mul hexp).mul hprod
  have hEE : (fun n : ℕ => (Complex.GammaSeq w n)⁻¹)
      =ᶠ[Filter.atTop]
      (fun n : ℕ =>
        w * Complex.exp (w * (((harmonic n : ℝ) : ℂ) - (Real.log n : ℂ)))
          * ∏ k ∈ Finset.range n, weierstrassFactor k w) := by
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    exact one_div_GammaSeq_eq w n hn
  exact tendsto_nhds_unique (h1.congr' hEE) h2

/-- Step 5: locally-uniform multipliability on a ball around any point of
the half-plane (bounded set ⟹ one summable envelope; the eventual `3‖u‖²`
bound; the `eta_logDeriv` pattern via Mathlib's `nat_one_add` M-test).
The engine (step 7) fires at `w` with `s := ball w (w.re/2)`. -/
private lemma multipliableLocallyUniformlyOn_weierstrass {w : ℂ} (hw : 0 < w.re) :
    MultipliableLocallyUniformlyOn (fun n z => weierstrassFactor n z)
      (Metric.ball w (w.re / 2)) := by
  set R : ℝ := ‖w‖ + w.re / 2 with hR
  refine MultipliableLocallyUniformlyOn_congr
    (f := fun n (z : ℂ) => 1 + (weierstrassFactor n z - 1))
    (fun n z _ => by ring) ?_
  have hu : Summable (fun n : ℕ => 3 * R ^ 2 * (1 / ((n : ℝ) + 1) ^ 2)) := by
    apply Summable.mul_left
    have h : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
      (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
    have h2 := (summable_nat_add_iff 1).mpr h
    push_cast at h2; exact h2
  refine hu.multipliableLocallyUniformlyOn_nat_one_add Metric.isOpen_ball ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop ⌈R⌉₊] with n hn z hz
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hzR : ‖z‖ ≤ R := by
      have h1 : ‖z‖ ≤ ‖z - w‖ + ‖w‖ := by
        simpa using norm_add_le (z - w) w
      have h2 : ‖z - w‖ < w.re / 2 := by
        rw [← dist_eq_norm]; exact Metric.mem_ball.mp hz
      rw [hR]; linarith
    have hwn : ‖z‖ ≤ (n : ℝ) + 1 := by
      calc ‖z‖ ≤ R := hzR
        _ ≤ (⌈R⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ (n : ℝ) := by exact_mod_cast hn
        _ ≤ (n : ℝ) + 1 := by linarith
    set u : ℂ := z / ((n : ℂ) + 1) with hu
    have hnc : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    have hnu : ‖u‖ = ‖z‖ / ((n : ℝ) + 1) := by
      rw [hu, hnc, norm_div, Complex.norm_real, Real.norm_of_nonneg hn1.le]
    have hu1 : ‖u‖ ≤ 1 := by
      rw [hnu, div_le_one hn1]; exact hwn
    have hfac : weierstrassFactor n z - 1
        = (Complex.exp (-u) - 1 - (-u)) + u * (Complex.exp (-u) - 1) := by
      rw [weierstrassFactor, hu]; ring
    have h1 : ‖Complex.exp (-u) - 1 - (-u)‖ ≤ ‖(-u)‖ ^ 2 :=
      Complex.norm_exp_sub_one_sub_id_le (by simpa using hu1)
    have h2 : ‖Complex.exp (-u) - 1‖ ≤ 2 * ‖(-u)‖ :=
      Complex.norm_exp_sub_one_le (by simpa using hu1)
    have hb : ‖weierstrassFactor n z - 1‖ ≤ 3 * ‖u‖ ^ 2 := by
      rw [hfac]
      calc ‖(Complex.exp (-u) - 1 - (-u)) + u * (Complex.exp (-u) - 1)‖
          ≤ ‖Complex.exp (-u) - 1 - (-u)‖ + ‖u‖ * ‖Complex.exp (-u) - 1‖ := by
            rw [← norm_mul]; exact norm_add_le _ _
        _ ≤ ‖u‖ ^ 2 + ‖u‖ * (2 * ‖u‖) := by
            gcongr
            · simpa using h1
            · simpa using h2
        _ = 3 * ‖u‖ ^ 2 := by ring
    have hRnn : (0 : ℝ) ≤ R := by rw [hR]; positivity
    calc ‖weierstrassFactor n z - 1‖ ≤ 3 * ‖u‖ ^ 2 := hb
      _ = 3 * (‖z‖ / ((n : ℝ) + 1)) ^ 2 := by rw [hnu]
      _ ≤ 3 * (R / ((n : ℝ) + 1)) ^ 2 := by gcongr
      _ = 3 * R ^ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by field_simp
  · intro n
    unfold weierstrassFactor
    fun_prop

/-- Step 6: the factor's log-derivative — `1/(w+n+1) − 1/(n+1)`. -/
private lemma logDeriv_weierstrassFactor (n : ℕ) {w : ℂ} (hw : 0 < w.re) :
    logDeriv (weierstrassFactor n) w
      = (w + ((n : ℂ) + 1))⁻¹ - ((n : ℂ) + 1)⁻¹ := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnc : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
  have hnne : ((n : ℂ) + 1) ≠ 0 := by
    rw [hnc]
    exact_mod_cast ne_of_gt hn1
  have h1ne : (1 + w / ((n : ℂ) + 1)) ≠ 0 := by
    intro h
    have h0 := congrArg Complex.re h
    rw [hnc] at h0
    simp only [Complex.add_re, Complex.one_re, Complex.div_ofReal_re,
      Complex.zero_re] at h0
    have hpos : 0 < w.re / ((n : ℝ) + 1) := by positivity
    linarith
  have hwne : w + ((n : ℂ) + 1) ≠ 0 := by
    intro h
    have h0 := congrArg Complex.re h
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re,
      Complex.zero_re] at h0
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hsplit : weierstrassFactor n =
      fun z : ℂ => (1 + z / ((n : ℂ) + 1)) * Complex.exp (-z / ((n : ℂ) + 1)) := rfl
  have hmul := logDeriv_mul (f := fun z : ℂ => 1 + z / ((n : ℂ) + 1))
      (g := fun z : ℂ => Complex.exp (-z / ((n : ℂ) + 1))) w h1ne
      (Complex.exp_ne_zero _) (by fun_prop) (by fun_prop)
  have hlog1 : logDeriv (fun z : ℂ => 1 + z / ((n : ℂ) + 1)) w
      = (w + ((n : ℂ) + 1))⁻¹ := by
    have hd : HasDerivAt (fun z : ℂ => 1 + z / ((n : ℂ) + 1)) (((n : ℂ) + 1)⁻¹) w := by
      simpa [one_div] using (((hasDerivAt_id w).div_const ((n : ℂ) + 1)).const_add 1)
    rw [logDeriv_apply, hd.deriv]
    field_simp
    rw [add_comm ((n : ℂ) + 1) w, div_self hwne]
  have hlog2 : logDeriv (fun z : ℂ => Complex.exp (-z / ((n : ℂ) + 1))) w
      = -((n : ℂ) + 1)⁻¹ := by
    have hlin : HasDerivAt (fun z : ℂ => -z / ((n : ℂ) + 1)) (-((n : ℂ) + 1)⁻¹) w := by
      simpa [one_div, neg_div] using ((hasDerivAt_neg w).div_const ((n : ℂ) + 1))
    have hd := hlin.cexp
    rw [logDeriv_apply, hd.deriv, mul_comm, mul_div_assoc,
      div_self (Complex.exp_ne_zero _), mul_one]
  rw [hsplit, hmul, hlog1, hlog2]
  ring

/-- Step 6b: summability of the factor log-derivatives. -/
private lemma summable_logDeriv_weierstrassFactor {w : ℂ} (hw : 0 < w.re) :
    Summable fun n : ℕ => logDeriv (weierstrassFactor n) w := by
  have hcongr : ∀ n : ℕ, logDeriv (weierstrassFactor n) w
      = (w + ((n : ℂ) + 1))⁻¹ - ((n : ℂ) + 1)⁻¹ :=
    fun n => logDeriv_weierstrassFactor n hw
  rw [summable_congr hcongr]
  apply Summable.of_norm
  have hbase : Summable (fun n : ℕ => ‖w‖ * (1 / ((n : ℝ) + 1) ^ 2)) := by
    apply Summable.mul_left
    have h : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
      (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
    have h2 := (summable_nat_add_iff 1).mpr h
    push_cast at h2; exact h2
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hbase
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnc : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
  have hnne : ((n : ℂ) + 1) ≠ 0 := by rw [hnc]; exact_mod_cast ne_of_gt hn1
  have hwne : w + ((n : ℂ) + 1) ≠ 0 := by
    intro h
    have h0 := congrArg Complex.re h
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.zero_re] at h0
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hid : (w + ((n : ℂ) + 1))⁻¹ - ((n : ℂ) + 1)⁻¹
      = -w / ((w + ((n : ℂ) + 1)) * ((n : ℂ) + 1)) := by
    field_simp
    ring
  rw [hid, norm_div, norm_neg, norm_mul]
  have hden1 : ((n : ℝ) + 1) ≤ ‖w + ((n : ℂ) + 1)‖ := by
    have h := Complex.re_le_norm (w + ((n : ℂ) + 1))
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re] at h
    linarith
  have hden2 : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
    rw [hnc, Complex.norm_real, Real.norm_of_nonneg hn1.le]
  calc ‖w‖ / (‖w + ((n : ℂ) + 1)‖ * ‖((n : ℂ) + 1)‖)
      ≤ ‖w‖ / (((n : ℝ) + 1) * ((n : ℝ) + 1)) := by
        apply div_le_div_of_nonneg_left (norm_nonneg w) (by positivity)
        rw [hden2]
        exact mul_le_mul_of_nonneg_right hden1 hn1.le
    _ = ‖w‖ * (1 / ((n : ℝ) + 1) ^ 2) := by field_simp

/-- Step 7: the partial-fraction identity in product-indexed form —
the engine (`logDeriv_tprod_eq_tsum`) fired on steps 4–6b through
`Γ·(w·e^{γw}·P) = 1`. -/
private lemma digamma_eq_neg_gamma_sub_inv_add_tsum {w : ℂ} (hw : 0 < w.re) :
    Complex.digamma w = -(Real.eulerMascheroniConstant : ℂ) - w⁻¹
      + ∑' n : ℕ, (((n : ℂ) + 1)⁻¹ - (w + ((n : ℂ) + 1))⁻¹) := by
  classical
  set γc : ℂ := (Real.eulerMascheroniConstant : ℂ) with hγc
  set s : Set ℂ := Metric.ball w (w.re / 2) with hs_def
  have hs : IsOpen s := Metric.isOpen_ball
  have hws : w ∈ s := Metric.mem_ball_self (by positivity)
  have hzre : ∀ z ∈ s, 0 < z.re := by
    intro z hz
    have hd : ‖z - w‖ < w.re / 2 := by
      rw [← dist_eq_norm]; exact Metric.mem_ball.mp hz
    have habs : |z.re - w.re| ≤ ‖z - w‖ := by
      have := Complex.abs_re_le_norm (z - w)
      simpa [Complex.sub_re] using this
    have h2 := abs_lt.mp (lt_of_le_of_lt habs hd)
    linarith [h2.1]
  have hw0 : w ≠ 0 := by
    intro h; rw [h] at hw; simp at hw
  set P : ℂ → ℂ := fun z => ∏' n : ℕ, weierstrassFactor n z with hPdef
  have hΓne : ∀ z ∈ s, Complex.Gamma z ≠ 0 := fun z hz =>
    Complex.Gamma_ne_zero_of_re_pos (hzre z hz)
  have hfne : ∀ (n : ℕ) (z : ℂ), 0 < z.re → weierstrassFactor n z ≠ 0 := by
    intro n z hz
    rw [weierstrassFactor]
    refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
    intro h
    have h0 := congrArg Complex.re h
    have hnc : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hnc] at h0
    simp only [Complex.add_re, Complex.one_re, Complex.div_ofReal_re,
      Complex.zero_re] at h0
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have : 0 < z.re / ((n : ℝ) + 1) := by positivity
    linarith
  have hPval : ∀ z ∈ s, (Complex.Gamma z)⁻¹ = z * Complex.exp (z * γc) * P z :=
    fun z hz => one_div_Gamma_eq_weierstrass (hzre z hz)
  have hPw : P w ≠ 0 := by
    intro h0
    have hv := hPval w hws
    rw [h0, mul_zero] at hv
    exact (inv_ne_zero (Complex.Gamma_ne_zero_of_re_pos hw)) hv
  -- THE ENGINE (the eta_logDeriv assembly, transposed)
  have HG := logDeriv_tprod_eq_tsum (s := s) hs hws
    (f := fun n z => weierstrassFactor n z)
    (fun n => hfne n w hw)
    (fun n => by unfold weierstrassFactor; fun_prop)
    (summable_logDeriv_weierstrassFactor hw)
    (multipliableLocallyUniformlyOn_weierstrass hw)
    hPw
  -- P is differentiable at w (locally uniform limit of finite products)
  have hPdiff : DifferentiableAt ℂ P w := by
    have htend :=
      (multipliableLocallyUniformlyOn_weierstrass hw).hasProdLocallyUniformlyOn
    have htlu := hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp htend
    have hdiff : DifferentiableOn ℂ P s := by
      refine htlu.differentiableOn ?_ hs
      refine Filter.Eventually.of_forall fun b => ?_
      have hfn : (fun x : ℂ => ∏ i ∈ b, weierstrassFactor i x)
          = ∏ i ∈ b, (fun z : ℂ => weierstrassFactor i z) := by
        funext z
        simp [Finset.prod_apply]
      rw [hfn]
      refine DifferentiableOn.finset_prod fun i _ => ?_
      unfold weierstrassFactor
      fun_prop
    exact (hdiff w hws).differentiableAt (hs.mem_nhds hws)
  -- the eventual identity Γ·(z·e^{γz}·P) = 1 near w
  have hone : (fun z => Complex.Gamma z * (z * Complex.exp (z * γc) * P z))
      =ᶠ[nhds w] (fun _ => (1 : ℂ)) := by
    filter_upwards [hs.mem_nhds hws] with z hz
    rw [← hPval z hz, mul_inv_cancel₀ (hΓne z hz)]
  have hlogone : logDeriv
      (fun z => Complex.Gamma z * (z * Complex.exp (z * γc) * P z)) w = 0 := by
    rw [logDeriv_apply, hone.deriv_eq, hone.eq_of_nhds]
    simp
  -- split by logDeriv_mul
  have hΓdiff : DifferentiableAt ℂ Complex.Gamma w := by
    refine Complex.differentiableAt_Gamma w fun m => ?_
    intro h
    rw [h] at hw
    simp only [Complex.neg_re, Complex.natCast_re] at hw
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hF1ne : w * Complex.exp (w * γc) ≠ 0 :=
    mul_ne_zero hw0 (Complex.exp_ne_zero _)
  have hF1diff : DifferentiableAt ℂ (fun z : ℂ => z * Complex.exp (z * γc)) w := by
    fun_prop
  have hsplit1 := logDeriv_mul (f := Complex.Gamma)
    (g := fun z => z * Complex.exp (z * γc) * P z) w
    (Complex.Gamma_ne_zero_of_re_pos hw) (mul_ne_zero hF1ne hPw)
    hΓdiff (hF1diff.mul hPdiff)
  have hsplit2 := logDeriv_mul (f := fun z : ℂ => z * Complex.exp (z * γc))
    (g := P) w hF1ne hPw hF1diff hPdiff
  have hsplit3 := logDeriv_mul (f := fun z : ℂ => z)
    (g := fun z : ℂ => Complex.exp (z * γc)) w hw0 (Complex.exp_ne_zero _)
    differentiableAt_id (by fun_prop)
  have hlogexp : logDeriv (fun z : ℂ => Complex.exp (z * γc)) w = γc := by
    have hlin : HasDerivAt (fun z : ℂ => z * γc) γc w := by
      simpa using (hasDerivAt_id w).mul_const γc
    have hd := hlin.cexp
    rw [logDeriv_apply, hd.deriv, mul_comm, mul_div_assoc,
      div_self (Complex.exp_ne_zero _), mul_one]
  have htsum : ∑' n : ℕ, logDeriv (weierstrassFactor n) w
      = ∑' n : ℕ, ((w + ((n : ℂ) + 1))⁻¹ - ((n : ℂ) + 1)⁻¹) :=
    tsum_congr fun n => logDeriv_weierstrassFactor n hw
  -- assemble: ψ + (1/w + γ + Σ) = 0
  have h0 := hlogone
  rw [hsplit1, hsplit2, hsplit3, logDeriv_id'] at h0
  rw [hlogexp] at h0
  have hHG' : logDeriv P w
      = ∑' n : ℕ, ((w + ((n : ℂ) + 1))⁻¹ - ((n : ℂ) + 1)⁻¹) := by
    rw [hPdef]
    rw [show (fun z => ∏' n : ℕ, weierstrassFactor n z)
        = (∏' n : ℕ, weierstrassFactor n ·) from rfl]
    rw [HG]
    exact htsum
  rw [hHG'] at h0
  have hψ : logDeriv Complex.Gamma w = Complex.digamma w := by
    rw [Complex.digamma_def]
  rw [hψ] at h0
  have hflip : ∑' n : ℕ, (((n : ℂ) + 1)⁻¹ - (w + ((n : ℂ) + 1))⁻¹)
      = -∑' n : ℕ, ((w + ((n : ℂ) + 1))⁻¹ - ((n : ℂ) + 1)⁻¹) := by
    rw [← tsum_neg]
    exact tsum_congr fun n => by ring
  rw [hflip]
  have hone_div : (1 : ℂ) / w = w⁻¹ := one_div w
  linear_combination h0 - hone_div

/-- Step 8a: the telescoping constant for the reindex. -/
private lemma tsum_telescope_inv :
    ∑' n : ℕ, (((n : ℂ) + 1)⁻¹ - ((n : ℂ) + 2)⁻¹) = 1 := by
  set f : ℕ → ℂ := fun k => ((k : ℂ) + 1)⁻¹ with hf
  have hstep : ∀ n : ℕ, ((n : ℂ) + 1)⁻¹ - ((n : ℂ) + 2)⁻¹ = f n - f (n + 1) := by
    intro n; rw [hf]; push_cast; ring_nf
  have hsum : Summable (fun n : ℕ => ((n : ℂ) + 1)⁻¹ - ((n : ℂ) + 2)⁻¹) := by
    apply Summable.of_norm
    have hbase : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
      have h : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
        (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
      have h2 := (summable_nat_add_iff 1).mpr h
      push_cast at h2; exact h2
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hbase
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hcast : ((n : ℂ) + 1)⁻¹ - ((n : ℂ) + 2)⁻¹
        = ((((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 2)⁻¹ : ℝ) : ℂ) := by
      push_cast
      ring
    have hne1 : ((n : ℝ) + 1) ≠ 0 := ne_of_gt hn1
    have hne2 : ((n : ℝ) + 2) ≠ 0 := ne_of_gt hn2
    have hreal : ((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 2)⁻¹
        = (((n : ℝ) + 1) * ((n : ℝ) + 2))⁻¹ := by
      field_simp
      ring
    rw [hcast, Complex.norm_real, hreal,
      Real.norm_of_nonneg (by positivity)]
    rw [one_div, inv_le_inv₀ (by positivity) (by positivity)]
    nlinarith
  have htel : ∀ N : ℕ, ∑ k ∈ Finset.range N, (((k : ℂ) + 1)⁻¹ - ((k : ℂ) + 2)⁻¹)
      = 1 - ((N : ℂ) + 1)⁻¹ := by
    intro N
    have := Finset.sum_range_sub' f N
    rw [Finset.sum_congr rfl (fun k _ => hstep k), this, hf]
    simp
  have hlim : Filter.Tendsto
      (fun N : ℕ => ∑ k ∈ Finset.range N, (((k : ℂ) + 1)⁻¹ - ((k : ℂ) + 2)⁻¹))
      Filter.atTop (nhds 1) := by
    simp only [htel]
    have h0 : Filter.Tendsto (fun N : ℕ => ((N : ℂ) + 1)⁻¹) Filter.atTop (nhds 0) := by
      have hreal : Filter.Tendsto (fun N : ℕ => 1 / ((N : ℝ) + 1))
          Filter.atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have hcast : Filter.Tendsto (fun N : ℕ => (((1 / ((N : ℝ) + 1) : ℝ)) : ℂ))
          Filter.atTop (nhds ((0 : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto _).comp hreal
      refine hcast.congr fun N => ?_
      push_cast
      rw [one_div]
    simpa using tendsto_const_nhds.sub h0
  exact tendsto_nhds_unique (hsum.hasSum.tendsto_sum_nat) hlim

/-- **Euler's series for the digamma function** (classical): for `Re w > 0`,
`ψ(w) = −γ + Σ_{n≥0} (1/(n+1) − 1/(w+n))`.

STATUS: proved (see below); the module's last gap (weierstrassFactor_sub_one_bound) closed 2026-07-05. It is a standard
classical identity, but its Lean derivation requires the *locally uniform*
Euler limit `GammaSeq → Γ` on `{Re > 0}` (to transfer `deriv` through the
limit and identify `logDeriv Γ = ψ` with `lim (log n − Σ_{k≤n} 1/(w+k))`).
Mathlib's snapshot has only the *pointwise* `Complex.GammaSeq_tendsto_Gamma`
(Analysis/SpecialFunctions/Gamma/Beta.lean); no locally-uniform upgrade,
uniform-in-parameter dominated convergence, or Vitali–Porter/Montel theorem
for holomorphic sequences is available upstream, and the vendored packing
corpus contains no `GammaSeq`/`digamma` content (raw grep, 2026-07-03).
Everything downstream of this identity — `hasDerivAt_digamma` and the arch
kernel's monotonicity/uniqueness — is proved outright; the entire open
mathematics of this module is concentrated in this single classical formula. -/
private theorem digamma_eq_neg_gamma_add_tail_series {w : ℂ} (hw : 0 < w.re) :
    Complex.digamma w = (-(Real.eulerMascheroniConstant : ℂ))
      + ∑' n : ℕ, (((n : ℂ) + 1)⁻¹ - (w + n)⁻¹) := by
  have h7 := digamma_eq_neg_gamma_sub_inv_add_tsum hw
  -- summabilities: T1 (the socket-7 tail), the telescope, T2 (the shifted tail)
  have hT1 : Summable (fun n : ℕ => ((n : ℂ) + 1)⁻¹ - (w + ((n : ℂ) + 1))⁻¹) := by
    have hneg := (summable_logDeriv_weierstrassFactor hw).neg
    refine hneg.congr fun n => ?_
    rw [logDeriv_weierstrassFactor n hw]
    ring
  have htel : Summable (fun n : ℕ => ((n : ℂ) + 1)⁻¹ - ((n : ℂ) + 2)⁻¹) := by
    apply Summable.of_norm
    have hbase : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
      have h : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
        (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
      have h2 := (summable_nat_add_iff 1).mpr h
      push_cast at h2; exact h2
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hbase
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hcast : ((n : ℂ) + 1)⁻¹ - ((n : ℂ) + 2)⁻¹
        = ((((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 2)⁻¹ : ℝ) : ℂ) := by
      push_cast
      ring
    have hne1 : ((n : ℝ) + 1) ≠ 0 := ne_of_gt hn1
    have hne2 : ((n : ℝ) + 2) ≠ 0 := ne_of_gt hn2
    have hreal : ((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 2)⁻¹
        = (((n : ℝ) + 1) * ((n : ℝ) + 2))⁻¹ := by
      field_simp
      ring
    rw [hcast, Complex.norm_real, hreal,
      Real.norm_of_nonneg (by positivity)]
    rw [one_div, inv_le_inv₀ (by positivity) (by positivity)]
    nlinarith
  have hT2 : Summable (fun n : ℕ => ((n : ℂ) + 2)⁻¹ - (w + ((n : ℂ) + 1))⁻¹) := by
    have hsub := hT1.sub htel
    refine hsub.congr fun n => ?_
    ring
  have hTarget : Summable (fun n : ℕ => ((n : ℂ) + 1)⁻¹ - (w + n)⁻¹) := by
    rw [← summable_nat_add_iff 1]
    refine hT2.congr fun n => ?_
    push_cast
    ring
  -- the target sum splits at n = 0 into (1 − w⁻¹) + T2
  have hsplit : ∑' n : ℕ, (((n : ℂ) + 1)⁻¹ - (w + n)⁻¹)
      = (1 - w⁻¹) + ∑' n : ℕ, (((n : ℂ) + 2)⁻¹ - (w + ((n : ℂ) + 1))⁻¹) := by
    rw [Summable.tsum_eq_zero_add hTarget]
    congr 1
    · norm_num
    · refine tsum_congr fun n => ?_
      push_cast
      ring
  -- T1 = telescope + T2 = 1 + T2
  have hcombine : (∑' n : ℕ, (((n : ℂ) + 1)⁻¹ - ((n : ℂ) + 2)⁻¹))
      + ∑' n : ℕ, (((n : ℂ) + 2)⁻¹ - (w + ((n : ℂ) + 1))⁻¹)
      = ∑' n : ℕ, (((n : ℂ) + 1)⁻¹ - (w + ((n : ℂ) + 1))⁻¹) := by
    rw [← Summable.tsum_add htel hT2]
    exact tsum_congr fun n => by ring
  have hT1split : ∑' n : ℕ, (((n : ℂ) + 1)⁻¹ - (w + ((n : ℂ) + 1))⁻¹)
      = 1 + ∑' n : ℕ, (((n : ℂ) + 2)⁻¹ - (w + ((n : ℂ) + 1))⁻¹) := by
    rw [← hcombine, tsum_telescope_inv]
  rw [h7, hT1split, hsplit]
  ring

end RH.Thesis.ArchKernel

end

section

/-

The two named bricks of `PairGram.pair_cauchy_schwarz` (ledger
2026-07-11, driven by the main session): `hclosed` (windows are closed
under linear combination) and `hexp` (the quadratic expansion of
`weilForm` along a pencil g₁ + t·g₂), from the bilinearity of the
three ingredients — poleMoment and cosTransform are integrals of
g-linear integrands; autocorr is an integral of a g-bilinear
integrand; primeComb is a finite sum of autocorr values. Integrability
throughout from smooth + compactly-supported (the `IsWindow` fields,
via `Continuous.integrable_of_hasCompactSupport`).
Background lane: no root-socket claim.
-/

namespace RH.Thesis.PairGramExpansion

open MeasureTheory
open scoped ArithmeticFunction

/-- A window has compact support (as `HasCompactSupport`). -/
private theorem isWindow_hasCompactSupport {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    HasCompactSupport g := by
  refine HasCompactSupport.intro
    (isCompact_Icc (a := -(Real.log x / 2)) (b := Real.log x / 2)) ?_
  intro w hw
  apply hg.support
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hw
  rcases hw with h | h
  · calc Real.log x / 2 < -w := by linarith
      _ ≤ |w| := neg_le_abs w
  · exact lt_of_lt_of_le h (le_abs_self w)

/-- **Window closure**: the window class at level `x` is closed under
the pencil `g₁ + t·g₂`. -/
private theorem isWindow_pencil {x : ℝ} {g₁ g₂ : ℝ → ℝ}
    (h₁ : IsWindow x g₁) (h₂ : IsWindow x g₂) (t : ℝ) :
    IsWindow x (fun w => g₁ w + t * g₂ w) where
  smooth := h₁.smooth.add (contDiff_const.mul h₂.smooth)
  even := fun w => by simp [h₁.even w, h₂.even w]
  support := fun w hw => by simp [h₁.support w hw, h₂.support w hw]

end RH.Thesis.PairGramExpansion

end

section

namespace RH.Thesis.ExplicitFormulaWindows

open RH.Thesis MeasureTheory

noncomputable section

/-- The window's analytic transform at a point ρ: the Laplace-type integral of its
autocorrelation against e^{(ρ−½)w}. The zero-side carrier of the W2 split. -/
private def zeroTransform (g : ℝ → ℝ) (ρ : ℂ) : ℂ :=
  ∫ w : ℝ, (autocorr g w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ))

/-- Reflection: ρ ↔ 1 − ρ invariance, from autocorr_neg alone (w ↦ −w substitution). -/
private theorem zeroTransform_reflect (g : ℝ → ℝ) (ρ : ℂ) :
    zeroTransform g (1 - ρ) = zeroTransform g ρ := by
  unfold zeroTransform
  have hpt : ∀ w : ℝ, (autocorr g w : ℂ) * Complex.exp (((1 : ℂ) - ρ - 1 / 2) * (w : ℂ)) =
      (autocorr g (-w) : ℂ) * Complex.exp ((ρ - 1 / 2) * ((-w : ℝ) : ℂ)) := by
    intro w
    rw [autocorr_neg g w,
      show ((1 : ℂ) - ρ - 1 / 2) * (w : ℂ) = (ρ - 1 / 2) * ((-w : ℝ) : ℂ) from by
        push_cast; ring]
  simp_rw [hpt]
  exact MeasureTheory.integral_neg_eq_self
    (fun w : ℝ => (autocorr g w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ))) MeasureTheory.volume

/-- Pole match: at ρ = 0 and ρ = 1 the transform is the pole moment squared
(Fubini + substitution u = t + w; evenness of the window). -/
private theorem zeroTransform_pole (x : ℝ) (g : ℝ → ℝ) (hg : IsWindow x g) :
    zeroTransform g 0 = (poleMoment g : ℂ) ^ 2 ∧
    zeroTransform g 1 = (poleMoment g : ℂ) ^ 2 := by
  have hcont : Continuous g := hg.smooth.continuous
  have hbound : ∀ w, g w ≠ 0 → |w| ≤ Real.log x / 2 :=
    fun w hw => not_lt.mp (fun h => hw (hg.support w h))
  -- The Fubini + translation core: `∫ w, autocorr g w * exp(a w) = J(a) * J(-a)`,
  -- with `J(b) := ∫ w, g w * exp(b w)`.
  have hI : ∀ a : ℝ, (∫ w : ℝ, autocorr g w * Real.exp (a * w)) =
      (∫ w : ℝ, g w * Real.exp (a * w)) * (∫ w : ℝ, g w * Real.exp ((-a) * w)) := by
    intro a
    have hswap : (∫ w : ℝ, ∫ t : ℝ, g t * g (t + w) * Real.exp (a * w)) =
        ∫ t : ℝ, ∫ w : ℝ, g t * g (t + w) * Real.exp (a * w) := by
      have hcs : Continuous (Function.uncurry (fun t w : ℝ => g t * g (t + w) * Real.exp (a * w))) ∧
          HasCompactSupport
            (Function.uncurry (fun t w : ℝ => g t * g (t + w) * Real.exp (a * w))) := by
        constructor
        · apply Continuous.mul
          apply Continuous.mul
          · exact hcont.comp continuous_fst
          · exact hcont.comp (continuous_fst.add continuous_snd)
          · exact Real.continuous_exp.comp (continuous_const.mul continuous_snd)
        · apply HasCompactSupport.of_support_subset_isCompact
            (K := Set.Icc (-(Real.log x / 2)) (Real.log x / 2)
              ×ˢ Set.Icc (-(Real.log x)) (Real.log x))
          · exact isCompact_Icc.prod isCompact_Icc
          · rintro ⟨t, w⟩ hmem
            simp only [Function.uncurry, Function.mem_support] at hmem
            have h1 : g t ≠ 0 := by intro h; apply hmem; rw [h]; ring
            have h2 : g (t + w) ≠ 0 := by intro h; apply hmem; rw [h]; ring
            have hb1 : |t| ≤ Real.log x / 2 := hbound t h1
            have hb2 : |t + w| ≤ Real.log x / 2 := hbound (t + w) h2
            rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc]
            rw [abs_le] at hb1 hb2
            exact ⟨hb1, by constructor <;> linarith [hb1.1, hb1.2, hb2.1, hb2.2]⟩
      exact integral_integral_swap_of_hasCompactSupport hcs.1 hcs.2 |>.symm
    calc (∫ w : ℝ, autocorr g w * Real.exp (a * w))
        = ∫ w : ℝ, (∫ t, g t * g (t + w)) * Real.exp (a * w) := by unfold autocorr; rfl
      _ = ∫ w : ℝ, ∫ t, g t * g (t + w) * Real.exp (a * w) := by
            congr 1; funext w; rw [MeasureTheory.integral_mul_const]
      _ = ∫ t : ℝ, ∫ w : ℝ, g t * g (t + w) * Real.exp (a * w) := hswap
      _ = ∫ t : ℝ, g t * (Real.exp (-(a * t)) * ∫ w : ℝ, g w * Real.exp (a * w)) := by
            congr 1; funext t
            rw [show (∫ w : ℝ, g t * g (t + w) * Real.exp (a * w)) =
                g t * ∫ w : ℝ, g (t + w) * Real.exp (a * w) from by
              rw [← MeasureTheory.integral_const_mul]
              congr 1; funext w; ring]
            congr 1
            have key := MeasureTheory.integral_add_right_eq_self
              (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ))
              (fun w : ℝ => g w * Real.exp (a * (w - t))) t
            simp only [add_sub_cancel_right] at key
            have keyed : (∫ w : ℝ, g (t + w) * Real.exp (a * w)) =
                ∫ y : ℝ, g y * Real.exp (a * (y - t)) := by
              rw [← key]; congr 1; funext w; rw [add_comm t w]
            rw [keyed]
            rw [show (∫ w : ℝ, g w * Real.exp (a * (w - t))) =
                ∫ w : ℝ, g w * Real.exp (a * w) * Real.exp (-(a * t)) from by
              congr 1; funext w
              rw [show a * (w - t) = a * w + (-(a * t)) by ring, Real.exp_add]; ring]
            rw [MeasureTheory.integral_mul_const]; ring
      _ = (∫ w : ℝ, g w * Real.exp (a * w)) * (∫ w : ℝ, g w * Real.exp ((-a) * w)) := by
            have e1 : (∫ t : ℝ, g t * (Real.exp (-(a * t)) * ∫ w : ℝ, g w * Real.exp (a * w))) =
                (∫ w : ℝ, g w * Real.exp (a * w)) * (∫ t : ℝ, g t * Real.exp (-(a * t))) := by
              rw [mul_comm (∫ w : ℝ, g w * Real.exp (a * w)) _, ← MeasureTheory.integral_mul_const]
              congr 1; funext t; ring
            rw [e1]
            congr 1
            congr 1
            funext t
            rw [neg_mul]
  -- Evenness: `J(b) = J(-b)`.
  have hJsym : ∀ b : ℝ, (∫ w : ℝ, g w * Real.exp (b * w)) = ∫ w : ℝ, g w * Real.exp (-(b * w)) := by
    intro b
    have h := MeasureTheory.integral_neg_eq_self
      (fun w : ℝ => g w * Real.exp (b * w)) MeasureTheory.volume
    rw [← h]
    congr 1
    funext w
    rw [hg.even w, mul_neg]
  -- Cast bridge: the real integral, cast to ℂ, is `zeroTransform` at `ρ = a + 1/2`.
  have hcast : ∀ a : ℝ, zeroTransform g ((a : ℂ) + 1 / 2) =
      ((∫ w : ℝ, autocorr g w * Real.exp (a * w) : ℝ) : ℂ) := by
    intro a
    unfold zeroTransform
    rw [← integral_complex_ofReal]
    congr 1
    funext w
    rw [Complex.ofReal_mul, Complex.ofReal_exp]
    push_cast
    ring_nf
  have hJ_neghalf : (∫ w : ℝ, g w * Real.exp ((-(1 / 2) : ℝ) * w)) = poleMoment g := by
    unfold poleMoment
    congr 1
    funext w
    congr 1
    ring
  refine ⟨?_, ?_⟩
  · have h0 : (0 : ℂ) = ((-(1 / 2) : ℝ) : ℂ) + 1 / 2 := by push_cast; ring
    rw [h0, hcast, hI (-(1 / 2))]
    have hJhalf : (∫ w : ℝ, g w * Real.exp ((-(-(1 / 2) : ℝ)) * w)) = poleMoment g := by
      rw [show (∫ w : ℝ, g w * Real.exp ((-(-(1 / 2) : ℝ)) * w)) =
          ∫ w : ℝ, g w * Real.exp (-((-(1 / 2) : ℝ) * w)) from by
        congr 1; funext w; congr 1; ring]
      rw [← hJsym (-(1 / 2) : ℝ)]
      exact hJ_neghalf
    rw [hJ_neghalf, hJhalf]
    push_cast
    ring
  · have h1 : (1 : ℂ) = ((1 / 2 : ℝ) : ℂ) + 1 / 2 := by push_cast; ring
    rw [h1, hcast, hI (1 / 2 : ℝ)]
    have hJhalf : (∫ w : ℝ, g w * Real.exp ((1 / 2 : ℝ) * w)) = poleMoment g := by
      rw [hJsym (1 / 2 : ℝ)]
      rw [show (∫ w : ℝ, g w * Real.exp (-((1 / 2 : ℝ) * w))) =
          ∫ w : ℝ, g w * Real.exp ((-(1 / 2) : ℝ) * w) from by
        congr 1; funext w; congr 1; ring]
      exact hJ_neghalf
    rw [hJhalf, hJ_neghalf]
    push_cast
    ring

/-- The window's Mellin root: the pole leg `e^{−w/2}` dressed by `e^{ρw}` — the
multiplicative Θ_E8 direction evaluated at ρ. -/
private noncomputable def mellinWindow (g : ℝ → ℝ) (ρ : ℂ) : ℂ :=
  ∫ w : ℝ, (g w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ))

/-- Fubini + translation core for the single-window transform `J_c := ∫ g(w) e^{cw} dw`:
the autocorrelation transform splits as `J_c · J_{-c}`, for every complex `c`
(`hIc` of `zeroTransform_archimedean`, generalized to a standalone lemma). -/
private lemma autocorr_ftransform (x : ℝ) (g : ℝ → ℝ) (hg : IsWindow x g) (c : ℂ) :
    (∫ w : ℝ, (autocorr g w : ℂ) * Complex.exp (c * w)) =
      (∫ w : ℝ, (g w : ℂ) * Complex.exp (c * w)) *
        (∫ w : ℝ, (g w : ℂ) * Complex.exp ((-c) * w)) := by
  have hcont : Continuous g := hg.smooth.continuous
  have hbound : ∀ w, g w ≠ 0 → |w| ≤ Real.log x / 2 :=
    fun w hw => not_lt.mp (fun h => hw (hg.support w h))
  have hswap : (∫ w : ℝ, ∫ t : ℝ, (g t : ℂ) * (g (t + w) : ℂ) * Complex.exp (c * w)) =
      ∫ t : ℝ, ∫ w : ℝ, (g t : ℂ) * (g (t + w) : ℂ) * Complex.exp (c * w) := by
    have hcs : Continuous (Function.uncurry
        (fun t w : ℝ => (g t : ℂ) * (g (t + w) : ℂ) * Complex.exp (c * w))) ∧
        HasCompactSupport (Function.uncurry
          (fun t w : ℝ => (g t : ℂ) * (g (t + w) : ℂ) * Complex.exp (c * w))) := by
      constructor
      · apply Continuous.mul
        apply Continuous.mul
        · exact Complex.continuous_ofReal.comp (hcont.comp continuous_fst)
        · exact Complex.continuous_ofReal.comp (hcont.comp (continuous_fst.add continuous_snd))
        · exact Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))
      · apply HasCompactSupport.of_support_subset_isCompact
          (K := Set.Icc (-(Real.log x / 2)) (Real.log x / 2)
            ×ˢ Set.Icc (-(Real.log x)) (Real.log x))
        · exact isCompact_Icc.prod isCompact_Icc
        · rintro ⟨t, w⟩ hmem
          simp only [Function.uncurry, Function.mem_support] at hmem
          have h1 : g t ≠ 0 := by intro h; apply hmem; rw [h]; simp
          have h2 : g (t + w) ≠ 0 := by intro h; apply hmem; rw [h]; simp
          have hb1 : |t| ≤ Real.log x / 2 := hbound t h1
          have hb2 : |t + w| ≤ Real.log x / 2 := hbound (t + w) h2
          rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc]
          rw [abs_le] at hb1 hb2
          exact ⟨hb1, by constructor <;> linarith [hb1.1, hb1.2, hb2.1, hb2.2]⟩
    exact integral_integral_swap_of_hasCompactSupport hcs.1 hcs.2 |>.symm
  calc (∫ w : ℝ, (autocorr g w : ℂ) * Complex.exp (c * w))
      = ∫ w : ℝ, (∫ t, (g t : ℂ) * (g (t + w) : ℂ)) * Complex.exp (c * w) := by
          congr 1; funext w
          congr 1
          rw [autocorr, ← integral_complex_ofReal]
          congr 1; funext t; push_cast; ring
    _ = ∫ w : ℝ, ∫ t, (g t : ℂ) * (g (t + w) : ℂ) * Complex.exp (c * w) := by
          congr 1; funext w; rw [MeasureTheory.integral_mul_const]
    _ = ∫ t : ℝ, ∫ w : ℝ, (g t : ℂ) * (g (t + w) : ℂ) * Complex.exp (c * w) := hswap
    _ = ∫ t : ℝ, (g t : ℂ) *
          (Complex.exp (-(c * t)) * ∫ w : ℝ, (g w : ℂ) * Complex.exp (c * w)) := by
          congr 1; funext t
          rw [show (∫ w : ℝ, (g t : ℂ) * (g (t + w) : ℂ) * Complex.exp (c * w)) =
              (g t : ℂ) * ∫ w : ℝ, (g (t + w) : ℂ) * Complex.exp (c * w) from by
            rw [← MeasureTheory.integral_const_mul]
            congr 1; funext w; ring]
          congr 1
          have key := MeasureTheory.integral_add_right_eq_self
            (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ))
            (fun w : ℝ => (g w : ℂ) * Complex.exp (c * ((w : ℂ) - (t : ℂ)))) t
          have keyed : (∫ w : ℝ, (g (t + w) : ℂ) * Complex.exp (c * w)) =
              ∫ y : ℝ, (g y : ℂ) * Complex.exp (c * ((y : ℂ) - (t : ℂ))) := by
            rw [← key]
            congr 1; funext w
            rw [show ((w : ℝ) + t : ℝ) = t + w from by ring, add_comm t w]
            congr 2
            push_cast
            ring
          rw [keyed]
          rw [show (∫ w : ℝ, (g w : ℂ) * Complex.exp (c * ((w : ℂ) - (t : ℂ)))) =
              ∫ w : ℝ, (g w : ℂ) * Complex.exp (c * w) * Complex.exp (-(c * t)) from by
            congr 1; funext w
            rw [show c * ((w : ℂ) - (t : ℂ)) = c * (w : ℂ) + (-(c * (t : ℂ))) by ring,
              Complex.exp_add]
            ring]
          rw [MeasureTheory.integral_mul_const]; ring
    _ = (∫ w : ℝ, (g w : ℂ) * Complex.exp (c * w)) *
          (∫ w : ℝ, (g w : ℂ) * Complex.exp ((-c) * w)) := by
          have e1 : (∫ t : ℝ, (g t : ℂ) *
                (Complex.exp (-(c * t)) * ∫ w : ℝ, (g w : ℂ) * Complex.exp (c * w))) =
              (∫ w : ℝ, (g w : ℂ) * Complex.exp (c * w)) *
                (∫ t : ℝ, (g t : ℂ) * Complex.exp (-(c * t))) := by
            rw [mul_comm (∫ w : ℝ, (g w : ℂ) * Complex.exp (c * w)) _,
              ← MeasureTheory.integral_mul_const]
            congr 1; funext t; ring
          rw [e1]
          congr 1
          congr 1
          funext t
          rw [neg_mul]

/-- Reflection of the single-window transform: `J_c = J_{-c}` for any complex `c`, from
evenness alone (`hJcsym` of `zeroTransform_archimedean`, generalized to a standalone
lemma). -/
private lemma gTransform_symm (g : ℝ → ℝ) (heven : ∀ w, g (-w) = g w) (c : ℂ) :
    (∫ w : ℝ, (g w : ℂ) * Complex.exp (c * w)) =
      ∫ w : ℝ, (g w : ℂ) * Complex.exp (-(c * w)) := by
  have h := MeasureTheory.integral_neg_eq_self
    (fun w : ℝ => (g w : ℂ) * Complex.exp (c * w)) MeasureTheory.volume
  rw [← h]
  congr 1
  funext w
  rw [heven w]
  congr 2
  push_cast
  ring

/-- Real evenness of the single-window transform: `∫ g e^{bw} = ∫ g e^{-bw}` for real `b`
(the real-valued companion of `gTransform_symm`, mirroring `hJsym` of `zeroTransform_pole`). -/
private lemma gReal_symm (g : ℝ → ℝ) (heven : ∀ w, g (-w) = g w) (b : ℝ) :
    (∫ w : ℝ, g w * Real.exp (b * w)) = ∫ w : ℝ, g w * Real.exp (-(b * w)) := by
  have h := MeasureTheory.integral_neg_eq_self
    (fun w : ℝ => g w * Real.exp (b * w)) MeasureTheory.volume
  rw [← h]
  congr 1
  funext w
  rw [heven w, mul_neg]

/-- Real-to-complex bridge: the single-window transform at a real exponent constant equals
the real integral cast to `ℂ` (the pointwise cast step of `hcast` in `zeroTransform_pole`,
generalized to a standalone lemma). -/
private lemma gTransform_ofReal (g : ℝ → ℝ) (a : ℝ) :
    (∫ w : ℝ, (g w : ℂ) * Complex.exp ((a : ℂ) * (w : ℂ))) =
      ((∫ w : ℝ, g w * Real.exp (a * w) : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  congr 1
  funext w
  rw [Complex.ofReal_mul, Complex.ofReal_exp]
  push_cast
  ring_nf

/-- The single-window transform on the critical line is the cosine transform — the sine
part killed by evenness (`hJcval` of `zeroTransform_archimedean`, generalized to a
standalone lemma). -/
private lemma gTransform_critical (x : ℝ) (g : ℝ → ℝ) (hg : IsWindow x g) (τ : ℝ) :
    (∫ w : ℝ, (g w : ℂ) * Complex.exp (((τ : ℂ) * Complex.I) * w)) =
      (cosTransform g τ : ℂ) := by
  have hcont : Continuous g := hg.smooth.continuous
  have hbound : ∀ w, g w ≠ 0 → |w| ≤ Real.log x / 2 :=
    fun w hw => not_lt.mp (fun h => hw (hg.support w h))
  have hsin0 : (∫ w : ℝ, g w * Real.sin (τ * w)) = 0 := by
    have h := MeasureTheory.integral_neg_eq_self
      (fun w : ℝ => g w * Real.sin (τ * w)) MeasureTheory.volume
    have heq : (fun w : ℝ => g (-w) * Real.sin (τ * (-w))) =
        fun w => -(g w * Real.sin (τ * w)) := by
      funext w
      rw [hg.even w, show τ * (-w) = -(τ * w) by ring, Real.sin_neg]
      ring
    rw [heq] at h
    rw [MeasureTheory.integral_neg] at h
    linarith
  have hgsupp : Function.support g ⊆ Set.Icc (-(Real.log x / 2)) (Real.log x / 2) :=
    fun w hw => Set.mem_Icc.mpr (abs_le.mp (hbound w hw))
  have hIntCos : Integrable (fun w : ℝ => g w * Real.cos (τ * w)) := by
    apply Continuous.integrable_of_hasCompactSupport (f := fun w : ℝ => g w * Real.cos (τ * w))
      (by fun_prop)
    apply HasCompactSupport.of_support_subset_isCompact
      (K := Set.Icc (-(Real.log x / 2)) (Real.log x / 2)) isCompact_Icc
    intro w hw
    apply hgsupp
    simp only [Function.mem_support] at hw ⊢
    intro h; apply hw; rw [h]; ring
  have hIntSin : Integrable (fun w : ℝ => g w * Real.sin (τ * w)) := by
    apply Continuous.integrable_of_hasCompactSupport (f := fun w : ℝ => g w * Real.sin (τ * w))
      (by fun_prop)
    apply HasCompactSupport.of_support_subset_isCompact
      (K := Set.Icc (-(Real.log x / 2)) (Real.log x / 2)) isCompact_Icc
    intro w hw
    apply hgsupp
    simp only [Function.mem_support] at hw ⊢
    intro h; apply hw; rw [h]; ring
  have hpt : ∀ w : ℝ, (g w : ℂ) * Complex.exp (((τ : ℂ) * Complex.I) * w) =
      ((g w * Real.cos (τ * w) : ℝ) : ℂ) + Complex.I * ((g w * Real.sin (τ * w) : ℝ) : ℂ) := by
    intro w
    rw [show ((τ : ℂ) * Complex.I) * (w : ℂ) = ((τ : ℂ) * (w : ℂ)) * Complex.I from by ring,
      show (τ : ℂ) * (w : ℂ) = ((τ * w : ℝ) : ℂ) from by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  calc (∫ w : ℝ, (g w : ℂ) * Complex.exp (((τ : ℂ) * Complex.I) * w))
      = ∫ w : ℝ,
          ((g w * Real.cos (τ * w) : ℝ) : ℂ) + Complex.I * ((g w * Real.sin (τ * w) : ℝ) : ℂ) := by
        simp_rw [hpt]
    _ = (∫ w : ℝ, ((g w * Real.cos (τ * w) : ℝ) : ℂ)) +
        ∫ w : ℝ, Complex.I * ((g w * Real.sin (τ * w) : ℝ) : ℂ) :=
        integral_add (hIntCos.ofReal) (hIntSin.ofReal.const_mul Complex.I)
    _ = ((∫ w : ℝ, g w * Real.cos (τ * w) : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ) := by
        rw [integral_complex_ofReal, MeasureTheory.integral_const_mul, integral_complex_ofReal,
          hsin0]
    _ = (cosTransform g τ : ℂ) := by unfold cosTransform; simp

/-- **The square**: the transform of every window is a perfect square at EVERY ρ —
the multiplicative root-shifting square (assembly design, layer 1). The two previously
proved identities (`zeroTransform_pole`, `zeroTransform_archimedean`) are its ρ = 0, 1
and critical-line specializations. -/
private theorem zeroTransform_sq (x : ℝ) (g : ℝ → ℝ) (hg : IsWindow x g) (ρ : ℂ) :
    zeroTransform g ρ = (mellinWindow g ρ) ^ 2 := by
  unfold zeroTransform mellinWindow
  rw [autocorr_ftransform x g hg (ρ - 1 / 2)]
  have hsym := gTransform_symm g hg.even (ρ - 1 / 2)
  have hrw : (∫ w : ℝ, (g w : ℂ) * Complex.exp ((-(ρ - 1 / 2)) * w)) =
      ∫ w : ℝ, (g w : ℂ) * Complex.exp ((ρ - 1 / 2) * w) := by
    rw [show (∫ w : ℝ, (g w : ℂ) * Complex.exp ((-(ρ - 1 / 2)) * w)) =
        ∫ w : ℝ, (g w : ℂ) * Complex.exp (-((ρ - 1 / 2) * w)) from by
      congr 1; funext w; rw [neg_mul]]
    exact hsym.symm
  rw [hrw]
  ring

/-- The root at the pole points is the pole moment. -/
private theorem mellinWindow_pole (x : ℝ) (g : ℝ → ℝ) (hg : IsWindow x g) :
    mellinWindow g 0 = (poleMoment g : ℂ) ∧ mellinWindow g 1 = (poleMoment g : ℂ) := by
  have hnegHalf : (∫ w : ℝ, g w * Real.exp ((-(1 / 2) : ℝ) * w)) = poleMoment g := by
    unfold poleMoment
    congr 1
    funext w
    congr 1
    ring
  refine ⟨?_, ?_⟩
  · unfold mellinWindow
    rw [show ((0 : ℂ) - 1 / 2) = (((-(1 / 2) : ℝ)) : ℂ) from by push_cast; ring]
    rw [gTransform_ofReal g (-(1 / 2))]
    rw [hnegHalf]
  · unfold mellinWindow
    rw [show ((1 : ℂ) - 1 / 2) = ((1 / 2 : ℝ) : ℂ) from by push_cast; ring]
    rw [gTransform_ofReal g (1 / 2)]
    rw [gReal_symm g hg.even (1 / 2)]
    rw [show (∫ w : ℝ, g w * Real.exp (-((1 / 2 : ℝ) * w))) =
        ∫ w : ℝ, g w * Real.exp ((-(1 / 2) : ℝ) * w) from by
      congr 1; funext w; congr 1; ring]
    rw [hnegHalf]

/-- The root on the critical line is the cosine transform. -/
private theorem mellinWindow_critical (x : ℝ) (g : ℝ → ℝ) (hg : IsWindow x g) (τ : ℝ) :
    mellinWindow g (1 / 2 + (τ : ℂ) * Complex.I) = (cosTransform g τ : ℂ) := by
  unfold mellinWindow
  rw [show (1 / 2 + (τ : ℂ) * Complex.I - 1 / 2) = (τ : ℂ) * Complex.I from by ring]
  exact gTransform_critical x g hg τ

end
end RH.Thesis.ExplicitFormulaWindows

end

section

/-

Piece A of the ANNIHILATOR KNIFE (ledger 2026-07-11, design fixed;
main session's hands). Differentiation is a Mellin multiplier:
`M(g', ρ) = −(ρ−½)·M(g, ρ)` (integration by parts, boundaries free by
compact support), so real even polynomials `P((ρ−½)²)` act on windows
as even-order differential operators — parity, smoothness, and support
all preserved. Consequence (pieces B/C, next): the FINITE local danger
set of any off-line zero (`danger_height_bounded`) can be ANNIHILATED
— exact zeros, not domination — while ρ₀'s own term survives (rigidity
forbids accidental root collisions) and on-line terms stay real-squared
harmless (P real on the critical line). The quantifier order that
defeated T8/T9/T10 (select-then-shrink) is replaced by: ρ₀ → finite
locals → FIXED P → a → 0.
Background lane: no root-socket claim.
-/

namespace RH.Thesis.Annihilator

open MeasureTheory PairGramExpansion
open RH.Thesis.ExplicitFormulaWindows

/-- The derivative of a window vanishes outside the support band. -/
private theorem deriv_support {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g)
    {w : ℝ} (hw : Real.log x / 2 < |w|) : deriv g w = 0 := by
  have hev : g =ᶠ[nhds w] 0 := by
    have hopen : IsOpen {v : ℝ | Real.log x / 2 < |v|} :=
      isOpen_lt continuous_const continuous_abs
    filter_upwards [hopen.mem_nhds hw] with v hv
    exact hg.support v hv
  rw [hev.deriv_eq]
  simp

/-- The derivative of a window is smooth with the same support band
(parity flips — hence the even-order discipline downstream). -/
private theorem deriv_smooth {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv g) :=
  (contDiff_infty_iff_deriv.mp hg.smooth).2

/-- **The second derivative of a window is a window** — even-order
derivatives preserve all three fields. -/
private theorem isWindow_deriv2 {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    IsWindow x (deriv (deriv g)) where
  smooth := (contDiff_infty_iff_deriv.mp (deriv_smooth hg)).2
  even := by
    intro w
    have hodd : ∀ v, deriv g (-v) = -deriv g v := by
      intro v
      have hge : g = fun u => g (-u) := funext fun u => (hg.even u).symm
      have h1 : deriv (fun u => g (-u)) v = -deriv g (-v) :=
        deriv_comp_neg g v
      rw [← hge] at h1
      linarith [h1]
    have h2 : deriv (fun u => deriv g (-u)) w = -deriv (deriv g) (-w) :=
      deriv_comp_neg (deriv g) w
    have h3 : (fun u => deriv g (-u)) = -(deriv g) := funext fun u => by
      simpa using hodd u
    rw [h3, deriv.neg] at h2
    linarith [h2]
  support := by
    intro w hw
    have hev : deriv g =ᶠ[nhds w] 0 := by
      have hopen : IsOpen {v : ℝ | Real.log x / 2 < |v|} :=
        isOpen_lt continuous_const continuous_abs
      filter_upwards [hopen.mem_nhds hw] with v hv
      exact deriv_support hg hv
    rw [hev.deriv_eq]
    simp

/-- **The Mellin multiplier identity** (support-and-smoothness form —
evenness deliberately NOT required, since first derivatives are odd):
differentiation multiplies the window transform by `−(ρ − ½)`.
Integration by parts; boundaries vanish by compact support. -/
private theorem mellinWindow_deriv' {L : ℝ} {g : ℝ → ℝ}
    (hsm : ContDiff ℝ (⊤ : ℕ∞) g)
    (hsupp : ∀ w, L < |w| → g w = 0) (ρ : ℂ) :
    mellinWindow (deriv g) ρ = -(ρ - 1 / 2) * mellinWindow g ρ := by
  unfold mellinWindow
  set c : ℂ := ρ - 1 / 2 with hc
  have hgdiff : Differentiable ℝ g := (contDiff_infty_iff_deriv.mp hsm).1
  have hu : ∀ w : ℝ, HasDerivAt (fun w : ℝ => (g w : ℂ))
      ((deriv g w : ℝ) : ℂ) w := by
    intro w
    exact HasDerivAt.ofReal_comp (hgdiff w).hasDerivAt
  have hv : ∀ w : ℝ, HasDerivAt (fun w : ℝ => Complex.exp (c * (w : ℂ)))
      (c * Complex.exp (c * w)) w := by
    intro w
    have hz : HasDerivAt (fun z : ℂ => Complex.exp (c * z))
        (Complex.exp (c * (w : ℂ)) * c) (w : ℂ) := by
      exact ((Complex.hasDerivAt_exp (c * (w : ℂ))).comp (w : ℂ)
        ((hasDerivAt_id (w : ℂ)).const_mul c)).congr_deriv (by simp)
    simpa [mul_comm] using hz.comp_ofReal
  have hgcs : HasCompactSupport g := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -L) (b := L)) ?_
    intro w hw
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hw
    apply hsupp
    rcases hw with h | h
    · calc L < -w := by linarith
        _ ≤ |w| := neg_le_abs w
    · exact lt_of_lt_of_le h (le_abs_self w)
  have hdcs : HasCompactSupport (deriv g) := hgcs.deriv
  have hsuppuv : ∀ w : ℝ, L < |w| →
      (g w : ℂ) * Complex.exp (c * w) = 0 := by
    intro w hw
    rw [hsupp w hw]
    simp
  have htop : Filter.Tendsto (fun w : ℝ => (g w : ℂ) * Complex.exp (c * w))
      Filter.atTop (nhds 0) := by
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [Filter.eventually_gt_atTop L] with w hw
    exact (hsuppuv w (lt_of_lt_of_le hw (le_abs_self w))).symm
  have hbot : Filter.Tendsto (fun w : ℝ => (g w : ℂ) * Complex.exp (c * w))
      Filter.atBot (nhds 0) := by
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [Filter.eventually_lt_atBot (-L)] with w hw
    refine (hsuppuv w ?_).symm
    calc L < -w := by linarith
      _ ≤ |w| := neg_le_abs w
  have hint1 : MeasureTheory.Integrable fun w : ℝ =>
      (g w : ℂ) * (c * Complex.exp (c * w)) := by
    have hcont : Continuous fun w : ℝ =>
        (g w : ℂ) * (c * Complex.exp (c * w)) :=
      (Complex.continuous_ofReal.comp hsm.continuous).mul
        (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)))
    have hsupp' : HasCompactSupport fun w : ℝ =>
        (g w : ℂ) * (c * Complex.exp (c * w)) :=
      (hgcs.comp_left (g := Complex.ofReal) rfl).mul_right
    exact hcont.integrable_of_hasCompactSupport hsupp'
  have hint2 : MeasureTheory.Integrable fun w : ℝ =>
      ((deriv g w : ℝ) : ℂ) * Complex.exp (c * w) := by
    have hdc : Continuous (deriv g) := (contDiff_infty_iff_deriv.mp hsm).2.continuous
    have hcont : Continuous fun w : ℝ =>
        ((deriv g w : ℝ) : ℂ) * Complex.exp (c * w) :=
      (Complex.continuous_ofReal.comp hdc).mul
        (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))
    have hsupp' : HasCompactSupport fun w : ℝ =>
        ((deriv g w : ℝ) : ℂ) * Complex.exp (c * w) :=
      (hdcs.comp_left (g := Complex.ofReal) rfl).mul_right
    exact hcont.integrable_of_hasCompactSupport hsupp'
  have hint3 : MeasureTheory.Integrable
      ((fun w : ℝ => (g w : ℂ)) * fun w : ℝ => Complex.exp (c * (w : ℂ))) := by
    have hcont : Continuous fun w : ℝ =>
        (g w : ℂ) * Complex.exp (c * (w : ℂ)) :=
      (Complex.continuous_ofReal.comp hsm.continuous).mul
        (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))
    have hsupp' : HasCompactSupport fun w : ℝ =>
        (g w : ℂ) * Complex.exp (c * (w : ℂ)) :=
      (hgcs.comp_left (g := Complex.ofReal) rfl).mul_right
    exact hcont.integrable_of_hasCompactSupport hsupp'
  have hkey : (∫ w : ℝ, (g w : ℂ) * (c * Complex.exp (c * w)))
      = -∫ w : ℝ, ((deriv g w : ℝ) : ℂ) * Complex.exp (c * w) :=
    MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun w _ => hu w) (fun w _ => hv w) hint1 hint2 hint3
  calc (∫ w : ℝ, ((deriv g w : ℝ) : ℂ) * Complex.exp (c * w))
      = -∫ w : ℝ, (g w : ℂ) * (c * Complex.exp (c * w)) := by
        rw [hkey]; ring
    _ = -c * ∫ w : ℝ, (g w : ℂ) * Complex.exp (c * w) := by
        rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_neg]
        congr 1; funext w; ring
    _ = -(ρ - 1 / 2) * ∫ w : ℝ, (g w : ℂ) * Complex.exp (c * w) := by
        rw [hc]

/-- The window version of the multiplier identity. -/
private theorem mellinWindow_deriv {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g)
    (ρ : ℂ) :
    mellinWindow (deriv g) ρ = -(ρ - 1 / 2) * mellinWindow g ρ :=
  mellinWindow_deriv' hg.smooth hg.support ρ

/-- **The even multiplier**: the second derivative multiplies the
window transform by `(ρ − ½)²` — the annihilator's atomic factor.
Two applications of the multiplier identity; the intermediate (odd)
first derivative needs only smoothness and support, which it has. -/
private theorem mellinWindow_deriv2 {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g)
    (ρ : ℂ) :
    mellinWindow (deriv (deriv g)) ρ
      = (ρ - 1 / 2) ^ 2 * mellinWindow g ρ := by
  rw [mellinWindow_deriv' (contDiff_infty_iff_deriv.mp hg.smooth).2
      (fun w hw => deriv_support hg hw) ρ,
    mellinWindow_deriv hg ρ]
  ring

/-- Linearity of the window transform over a real-coefficient pencil. -/
private theorem mellinWindow_pencil {x : ℝ} {g₁ g₂ : ℝ → ℝ}
    (h₁ : IsWindow x g₁) (h₂ : IsWindow x g₂) (t : ℝ) (ρ : ℂ) :
    mellinWindow (fun w => g₁ w + t * g₂ w) ρ
      = mellinWindow g₁ ρ + t * mellinWindow g₂ ρ := by
  unfold mellinWindow
  have mk : ∀ {g : ℝ → ℝ}, IsWindow x g → MeasureTheory.Integrable
      fun w : ℝ => (g w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ)) := by
    intro g hg
    have hcont : Continuous fun w : ℝ =>
        (g w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ)) :=
      (Complex.continuous_ofReal.comp hg.smooth.continuous).mul
        (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))
    have hsupp : HasCompactSupport fun w : ℝ =>
        (g w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ)) :=
      ((isWindow_hasCompactSupport hg).comp_left
        (g := Complex.ofReal) rfl).mul_right
    exact hcont.integrable_of_hasCompactSupport hsupp
  have i₁ := mk h₁
  have i₂ := mk h₂
  rw [show (fun w : ℝ => ((g₁ w + t * g₂ w : ℝ) : ℂ)
        * Complex.exp ((ρ - 1 / 2) * (w : ℂ)))
      = fun w : ℝ => (g₁ w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ))
          + (t : ℂ) * ((g₂ w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ)))
    from funext fun w => by push_cast; ring]
  rw [MeasureTheory.integral_add i₁ (i₂.const_mul _),
    MeasureTheory.integral_const_mul]

/-- The quartic factor of a window is a window. -/
private theorem isWindow_quarticFactor {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g)
    (r : ℂ) : IsWindow x (quarticFactor r g) := by
  have h4 : IsWindow x (deriv (deriv (deriv (deriv g)))) :=
    isWindow_deriv2 (isWindow_deriv2 hg)
  have h2 : IsWindow x (deriv (deriv g)) := isWindow_deriv2 hg
  have hstep : IsWindow x (fun w => deriv (deriv (deriv (deriv g))) w
      + (-(2 * r.re)) * deriv (deriv g) w) :=
    PairGramExpansion.isWindow_pencil h4 h2 (-(2 * r.re))
  have e : quarticFactor r g = fun w =>
      (fun v => deriv (deriv (deriv (deriv g))) v
        + (-(2 * r.re)) * deriv (deriv g) v) w
      + Complex.normSq r * g w := by
    funext w; unfold quarticFactor; ring
  rw [e]
  exact PairGramExpansion.isWindow_pencil hstep hg (Complex.normSq r)

/-- The quartic factor's multiplier identity. -/
private theorem mellinWindow_quarticFactor {x : ℝ} {g : ℝ → ℝ}
    (hg : IsWindow x g) (r : ℂ) (ρ : ℂ) :
    mellinWindow (quarticFactor r g) ρ
      = ((ρ - 1 / 2) ^ 2 - r) * ((ρ - 1 / 2) ^ 2 - (starRingEnd ℂ) r)
        * mellinWindow g ρ := by
  have h4 : IsWindow x (deriv (deriv (deriv (deriv g)))) :=
    isWindow_deriv2 (isWindow_deriv2 hg)
  have h2 : IsWindow x (deriv (deriv g)) := isWindow_deriv2 hg
  have hstep : IsWindow x (fun w => deriv (deriv (deriv (deriv g))) w
      + (-(2 * r.re)) * deriv (deriv g) w) :=
    PairGramExpansion.isWindow_pencil h4 h2 (-(2 * r.re))
  have e : quarticFactor r g = fun w =>
      (fun v => deriv (deriv (deriv (deriv g))) v
        + (-(2 * r.re)) * deriv (deriv g) v) w
      + Complex.normSq r * g w := by
    funext w; unfold quarticFactor; ring
  rw [e, mellinWindow_pencil hstep hg (Complex.normSq r) ρ,
    mellinWindow_pencil h4 h2 (-(2 * r.re)) ρ,
    mellinWindow_deriv2 (isWindow_deriv2 hg) ρ,
    mellinWindow_deriv2 hg ρ]
  have hns : ((Complex.normSq r : ℝ) : ℂ) = r * (starRingEnd ℂ) r := by
    rw [← Complex.mul_conj]
  have hre : ((r.re : ℝ) : ℂ) = (r + (starRingEnd ℂ) r) / 2 := by
    rw [Complex.add_conj]; push_cast; ring
  push_cast
  rw [hns, hre]
  ring

/-- The annihilator of a window is a window. -/
private theorem isWindow_annihilatorOp {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    ∀ rs : List ℂ, IsWindow x (annihilatorOp rs g)
  | [] => hg
  | r :: rs => isWindow_quarticFactor (isWindow_annihilatorOp hg rs) r

/-- **THE ANNIHILATOR MULTIPLIER THEOREM**: the operator's transform is
the real even polynomial `Π ((ρ−½)² − r)((ρ−½)² − r̄)` times the
window's — the knife's dressing, kernel-complete. -/
private theorem mellinWindow_annihilatorOp {x : ℝ} {g : ℝ → ℝ}
    (hg : IsWindow x g) (rs : List ℂ) (ρ : ℂ) :
    mellinWindow (annihilatorOp rs g) ρ
      = (rs.map (fun r => ((ρ - 1 / 2) ^ 2 - r)
          * ((ρ - 1 / 2) ^ 2 - (starRingEnd ℂ) r))).prod
        * mellinWindow g ρ := by
  induction rs with
  | nil => simp [annihilatorOp]
  | cons r rs ih =>
    rw [show annihilatorOp (r :: rs) g = quarticFactor r (annihilatorOp rs g)
      from rfl]
    rw [mellinWindow_quarticFactor (isWindow_annihilatorOp hg rs) r ρ, ih]
    simp [List.map_cons, List.prod_cons]
    ring

end RH.Thesis.Annihilator

end

section

namespace RH.Thesis.Xi

open Complex

/-- The divisor of ξ on all of ℂ: `xiDivisor u` is the multiplicity of `u`
as a zero of ξ (and `0` off the zero set). ξ is entire, so this is
`MeromorphicOn.divisor` on `Set.univ`. -/
private noncomputable def xiDivisor : ℂ → ℤ :=
  ⇑(MeromorphicOn.divisor xi Set.univ)

/-- The zero set of ξ as a type — by `xi_zero_iff` these are exactly the
nontrivial zeros of ζ. Multiplicity is carried by `xiDivisor`, never
assumed `1`. -/
private def XiZeros : Type := {u : ℂ // xi u = 0}

/-- The genus-1 elementary factor `E₁(s/u) = (1 − s/u)·e^{s/u}`, raised to
the zero's multiplicity. -/
private noncomputable def xiFactor (u : XiZeros) (s : ℂ) : ℂ :=
  ((1 - s / (u.val : ℂ)) * cexp (s / (u.val : ℂ))) ^ (xiDivisor u.val).toNat

/-- ξ is nonvanishing on some ball at the origin (`ξ(0) = ½` and continuity);
hence every zero has norm `≥ r₀ > 0`. -/
private lemma exists_xi_zeroFree_ball : ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ z : ℂ, ‖z‖ < r₀ → xi z ≠ 0 := by
  have h : ∀ᶠ z in nhds (0 : ℂ), xi z ≠ 0 :=
    (xi_differentiable.continuous.continuousAt).eventually_ne (by rw [xi_zero]; norm_num)
  rw [Metric.eventually_nhds_iff] at h
  obtain ⟨ε, hε, hb⟩ := h
  exact ⟨ε, hε, fun z hz => hb (by simpa [dist_zero_right] using hz)⟩

/-- **The count bridge**: any finite set of zeros of ξ inside the closed ball of
radius `R ≥ 2` has cardinality at most the divisor sum over that ball — each
genuine zero contributes order `≥ 1` to the divisor (`ξ` is analytic, not
identically zero since `ξ(0) = ½`), and the divisor of an analytic function is
nonnegative. Combined with the `xi_zeroCount` bound, the count is `≤ C·R·log R`. -/
private lemma card_le_of_zeros_in_ball {C : ℝ}
    (hCount : ∀ R : ℝ, 2 ≤ R →
      (∑ᶠ u, ((MeromorphicOn.divisor xi (Metric.closedBall 0 R)) u : ℝ))
        ≤ C * R * Real.log R)
    {R : ℝ} (hR : 2 ≤ R) (G : Finset ℂ)
    (hGz : ∀ z ∈ G, xi z = 0) (hGR : ∀ z ∈ G, ‖z‖ ≤ R) :
    (G.card : ℝ) ≤ C * R * Real.log R := by
  have hmero : MeromorphicOn xi (Metric.closedBall (0 : ℂ) R) :=
    fun z _ => (xi_differentiable.analyticAt z).meromorphicAt
  set D := MeromorphicOn.divisor xi (Metric.closedBall (0 : ℂ) R) with hD
  have hDfin : (Function.support ⇑D).Finite :=
    D.finiteSupport (isCompact_closedBall 0 R)
  -- each zero in the ball has divisor value ≥ 1
  have hone : ∀ z ∈ G, 1 ≤ D z := by
    intro z hz
    have hzball : z ∈ Metric.closedBall (0 : ℂ) R :=
      mem_closedBall_zero_iff.mpr (hGR z hz)
    have hA : AnalyticAt ℂ xi z := xi_differentiable.analyticAt z
    -- the analytic order at z is not ⊤ (else ξ ≡ 0 near z, hence everywhere by the
    -- identity theorem, contradicting ξ(0) = ½)
    have hne_top : analyticOrderAt xi z ≠ ⊤ := by
      intro htop
      have hev : xi =ᶠ[nhds z] 0 := analyticOrderAt_eq_top.mp htop
      have hall : Set.EqOn xi 0 Set.univ :=
        AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          (fun w _ => xi_differentiable.analyticAt w) isPreconnected_univ
          (Set.mem_univ z) hev
      have h0 := hall (Set.mem_univ (0 : ℂ))
      rw [xi_zero] at h0
      norm_num at h0
    -- and not 0 (z IS a zero)
    have hne_zero : analyticOrderAt xi z ≠ 0 :=
      analyticOrderAt_ne_zero.mpr ⟨hA, hGz z hz⟩
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hne_top
    have hn1 : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with h0 | h1
      · exact absurd (by rw [← hn, h0]; rfl) hne_zero
      · exact h1
    have hDz : D z = (n : ℤ) := by
      rw [hD, MeromorphicOn.divisor_apply hmero hzball, hA.meromorphicOrderAt_eq, ← hn]
      rfl
    rw [hDz]
    exact_mod_cast hn1
  -- divisor values are nonnegative everywhere (ξ analytic)
  have hnonneg : ∀ z : ℂ, 0 ≤ (D z : ℝ) := by
    intro z
    by_cases hzball : z ∈ Metric.closedBall (0 : ℂ) R
    · rw [hD, MeromorphicOn.divisor_apply hmero hzball]
      have := (xi_differentiable.analyticAt z).meromorphicOrderAt_nonneg
      exact_mod_cast WithTop.untop₀_nonneg.mpr this
    · simp [hD, MeromorphicOn.divisor_def, hzball]
  -- G sits inside the divisor's support
  have hsub : G ⊆ hDfin.toFinset := by
    intro z hz
    rw [Set.Finite.mem_toFinset, Function.mem_support]
    intro h0
    have := hone z hz
    omega
  -- assemble: card ≤ Σ_G D ≤ Σ_support D = finsum ≤ C·R·log R
  have hfs : (∑ᶠ u, ((D u : ℤ) : ℝ)) = ∑ z ∈ hDfin.toFinset, ((D z : ℤ) : ℝ) := by
    have hsupp : (Function.support fun u => ((D u : ℤ) : ℝ)) = Function.support ⇑D := by
      ext u; simp
    exact finsum_eq_sum_of_support_subset _
      (by rw [hsupp, Set.Finite.coe_toFinset])
  calc (G.card : ℝ) = ∑ _z ∈ G, (1 : ℝ) := by simp
    _ ≤ ∑ z ∈ G, ((D z : ℤ) : ℝ) := by
        refine Finset.sum_le_sum fun z hz => ?_
        exact_mod_cast hone z hz
    _ ≤ ∑ z ∈ hDfin.toFinset, ((D z : ℤ) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => hnonneg z
    _ = ∑ᶠ u, ((D u : ℤ) : ℝ) := hfs.symm
    _ ≤ C * R * Real.log R := hCount R hR

/-- Every genuine zero of ξ inside the closed ball of radius `R` carries ball-divisor
value `≥ 1` (analytic order neither `0` nor `⊤`, the latter by the identity theorem
against `ξ(0) = ½`). -/
private lemma one_le_ball_divisor {R : ℝ} {z : ℂ} (hz : xi z = 0) (hzR : ‖z‖ ≤ R) :
    1 ≤ MeromorphicOn.divisor xi (Metric.closedBall 0 R) z := by
  have hmero : MeromorphicOn xi (Metric.closedBall (0 : ℂ) R) :=
    fun w _ => (xi_differentiable.analyticAt w).meromorphicAt
  have hzball : z ∈ Metric.closedBall (0 : ℂ) R := mem_closedBall_zero_iff.mpr hzR
  have hA : AnalyticAt ℂ xi z := xi_differentiable.analyticAt z
  have hne_top : analyticOrderAt xi z ≠ ⊤ := by
    intro htop
    have hev : xi =ᶠ[nhds z] 0 := analyticOrderAt_eq_top.mp htop
    have hall : Set.EqOn xi 0 Set.univ :=
      AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (fun w _ => xi_differentiable.analyticAt w) isPreconnected_univ
        (Set.mem_univ z) hev
    have h0 := hall (Set.mem_univ (0 : ℂ))
    rw [xi_zero] at h0
    norm_num at h0
  have hne_zero : analyticOrderAt xi z ≠ 0 := analyticOrderAt_ne_zero.mpr ⟨hA, hz⟩
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hne_top
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | h1
    · exact absurd (by rw [← hn, h0]; rfl) hne_zero
    · exact h1
  have hDz : MeromorphicOn.divisor xi (Metric.closedBall 0 R) z = (n : ℤ) := by
    rw [MeromorphicOn.divisor_apply hmero hzball, hA.meromorphicOrderAt_eq, ← hn]
    rfl
  rw [hDz]
  exact_mod_cast hn1

/-- `xiDivisor` agrees with the ball divisor at points of the ball (both are the
meromorphic order). -/
private lemma xiDivisor_eq_ball_divisor {R : ℝ} {z : ℂ} (hzR : ‖z‖ ≤ R) :
    xiDivisor z = MeromorphicOn.divisor xi (Metric.closedBall 0 R) z := by
  have hmero : MeromorphicOn xi (Metric.closedBall (0 : ℂ) R) :=
    fun w _ => (xi_differentiable.analyticAt w).meromorphicAt
  have hmeroU : MeromorphicOn xi (Set.univ : Set ℂ) :=
    fun w _ => (xi_differentiable.analyticAt w).meromorphicAt
  rw [xiDivisor, MeromorphicOn.divisor_apply hmeroU (Set.mem_univ z),
    MeromorphicOn.divisor_apply hmero (mem_closedBall_zero_iff.mpr hzR)]

/-- **The mass bridge** (the multiplicity-weighted count): the divisor mass of any
finite set of zeros of ξ in the ball of radius `R ≥ 2` is `≤ C·R·log R`. -/
private lemma divisorSum_le_of_zeros_in_ball {C : ℝ}
    (hCount : ∀ R : ℝ, 2 ≤ R →
      (∑ᶠ u, ((MeromorphicOn.divisor xi (Metric.closedBall 0 R)) u : ℝ))
        ≤ C * R * Real.log R)
    {R : ℝ} (hR : 2 ≤ R) (G : Finset ℂ)
    (hGz : ∀ z ∈ G, xi z = 0) (hGR : ∀ z ∈ G, ‖z‖ ≤ R) :
    (∑ z ∈ G, ((MeromorphicOn.divisor xi (Metric.closedBall 0 R)) z : ℝ))
      ≤ C * R * Real.log R := by
  have hmero : MeromorphicOn xi (Metric.closedBall (0 : ℂ) R) :=
    fun w _ => (xi_differentiable.analyticAt w).meromorphicAt
  set D := MeromorphicOn.divisor xi (Metric.closedBall (0 : ℂ) R) with hD
  have hDfin : (Function.support ⇑D).Finite :=
    D.finiteSupport (isCompact_closedBall 0 R)
  have hnonneg : ∀ z : ℂ, 0 ≤ (D z : ℝ) := by
    intro z
    by_cases hzball : z ∈ Metric.closedBall (0 : ℂ) R
    · rw [hD, MeromorphicOn.divisor_apply hmero hzball]
      have := (xi_differentiable.analyticAt z).meromorphicOrderAt_nonneg
      exact_mod_cast WithTop.untop₀_nonneg.mpr this
    · simp [hD, MeromorphicOn.divisor_def, hzball]
  have hsub : G ⊆ hDfin.toFinset := by
    intro z hz
    rw [Set.Finite.mem_toFinset, Function.mem_support]
    intro h0
    have := one_le_ball_divisor (hGz z hz) (hGR z hz)
    rw [← hD] at this
    omega
  have hfs : (∑ᶠ u, ((D u : ℤ) : ℝ)) = ∑ z ∈ hDfin.toFinset, ((D z : ℤ) : ℝ) := by
    have hsupp : (Function.support fun u => ((D u : ℤ) : ℝ)) = Function.support ⇑D := by
      ext u; simp
    exact finsum_eq_sum_of_support_subset _
      (by rw [hsupp, Set.Finite.coe_toFinset])
  calc (∑ z ∈ G, ((D z : ℤ) : ℝ))
      ≤ ∑ z ∈ hDfin.toFinset, ((D z : ℤ) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => hnonneg z
    _ = ∑ᶠ u, ((D u : ℤ) : ℝ) := hfs.symm
    _ ≤ C * R * Real.log R := hCount R hR

/-- Zeros of ξ in any ball form a finite set (they inject into the ball divisor's
finite support). -/
private lemma xiZeros_finite_norm_le (R : ℝ) : {u : XiZeros | ‖u.val‖ ≤ R}.Finite := by
  set R' : ℝ := max R 0 with hR'def
  have hDfin :=
    (MeromorphicOn.divisor xi (Metric.closedBall (0 : ℂ) R')).finiteSupport
      (isCompact_closedBall 0 R')
  have himg : Subtype.val '' {u : XiZeros | ‖u.val‖ ≤ R}
      ⊆ Function.support ⇑(MeromorphicOn.divisor xi (Metric.closedBall (0 : ℂ) R')) := by
    rintro z ⟨u, hu, rfl⟩
    rw [Function.mem_support]
    intro h0
    have h1 := one_le_ball_divisor u.property
      (le_trans hu (le_max_left R 0) : ‖u.val‖ ≤ R')
    omega
  exact Set.Finite.of_finite_image (hDfin.subset himg) Subtype.val_injective.injOn

/-- The divisor is nonnegative at every point (ξ is analytic). -/
private lemma xiDivisor_nonneg (z : ℂ) : (0 : ℝ) ≤ (xiDivisor z : ℝ) := by
  have hmero : MeromorphicOn xi (Set.univ : Set ℂ) :=
    fun w _ => (xi_differentiable.analyticAt w).meromorphicAt
  rw [xiDivisor, MeromorphicOn.divisor_apply hmero (Set.mem_univ z)]
  have := (xi_differentiable.analyticAt z).meromorphicOrderAt_nonneg
  exact_mod_cast WithTop.untop₀_nonneg.mpr this

/-- **The single-zero multiplicity bound**: `m_ρ ≤ C·(‖ρ‖+2)·log(‖ρ‖+2)` —
the mass bridge applied to the singleton. -/
private lemma xiDivisor_le_of_count {C : ℝ}
    (hCount : ∀ R : ℝ, 2 ≤ R →
      (∑ᶠ u, ((MeromorphicOn.divisor xi (Metric.closedBall 0 R)) u : ℝ))
        ≤ C * R * Real.log R)
    (u : XiZeros) :
    (xiDivisor u.val : ℝ) ≤ C * (‖u.val‖ + 2) * Real.log (‖u.val‖ + 2) := by
  have hn0 : (0 : ℝ) ≤ ‖u.val‖ := norm_nonneg _
  have hR : (2 : ℝ) ≤ ‖u.val‖ + 2 := by linarith
  have hb := divisorSum_le_of_zeros_in_ball hCount hR {u.val}
    (by intro z hz; rw [Finset.mem_singleton] at hz; rw [hz]; exact u.property)
    (by intro z hz; rw [Finset.mem_singleton] at hz; rw [hz]; linarith)
  rw [Finset.sum_singleton] at hb
  rwa [xiDivisor_eq_ball_divisor (by linarith : ‖u.val‖ ≤ ‖u.val‖ + 2)]

/-- **The weighted square-summability** — multiplicities included:
`Σ_ρ m_ρ/‖ρ‖² < ∞`. Same bucket comparison as `xiZeros_summable_inv_sq`, with
each bucket's divisor MASS (not cardinality) bounded by the mass bridge — this
is what the M-test for the exponentiated factors actually consumes. -/
private theorem xiZeros_summable_divisor_inv_sq :
    Summable (fun u : XiZeros => (xiDivisor u.val : ℝ) / ‖u.val‖ ^ 2) := by
  classical
  obtain ⟨C, hCpos, hCount⟩ := xi_zeroCount
  obtain ⟨r₀, hr₀pos, hr₀⟩ := exists_xi_zeroFree_ball
  have hnorm_ge : ∀ u : XiZeros, r₀ ≤ ‖u.val‖ := by
    intro u
    by_contra h
    push_neg at h
    exact hr₀ u.val h u.property
  set B : ℝ := 1 + 1 / r₀ ^ 2 with hBdef
  have hB1 : (1 : ℝ) ≤ B := by
    have : (0 : ℝ) ≤ 1 / r₀ ^ 2 := by positivity
    rw [hBdef]; linarith
  have hBpos : (0 : ℝ) < B := lt_of_lt_of_le one_pos hB1
  set σf : XiZeros → ℕ := fun u => Nat.log 2 ⌊‖u.val‖⌋₊ with hσdef
  have hpoint : ∀ u : XiZeros, 1 / ‖u.val‖ ^ 2 ≤ B * (1/4 : ℝ) ^ σf u := by
    intro u
    rcases Nat.eq_zero_or_pos (σf u) with h0 | h1
    · rw [h0, pow_zero, mul_one]
      calc 1 / ‖u.val‖ ^ 2 ≤ 1 / r₀ ^ 2 := by
            apply one_div_le_one_div_of_le (by positivity)
            exact pow_le_pow_left₀ hr₀pos.le (hnorm_ge u) 2
        _ ≤ B := by rw [hBdef]; linarith
    · have h1' : 0 < Nat.log 2 ⌊‖u.val‖⌋₊ := h1
      have hfl_ne : ⌊‖u.val‖⌋₊ ≠ 0 := by
        intro hfl
        rw [hfl, Nat.log_zero_right] at h1'
        exact absurd h1' (lt_irrefl 0)
      have h2σ : (2 : ℝ) ^ σf u ≤ ‖u.val‖ := by
        have hnat : (2 : ℕ) ^ Nat.log 2 ⌊‖u.val‖⌋₊ ≤ ⌊‖u.val‖⌋₊ :=
          Nat.pow_log_le_self 2 hfl_ne
        calc (2 : ℝ) ^ σf u = ((2 ^ Nat.log 2 ⌊‖u.val‖⌋₊ : ℕ) : ℝ) := by push_cast; rfl
          _ ≤ (⌊‖u.val‖⌋₊ : ℝ) := by exact_mod_cast hnat
          _ ≤ ‖u.val‖ := Nat.floor_le (norm_nonneg _)
      have h4σ : (4 : ℝ) ^ σf u ≤ ‖u.val‖ ^ 2 := by
        calc (4 : ℝ) ^ σf u = ((2 : ℝ) ^ σf u) ^ 2 := by
              rw [← pow_mul, mul_comm (σf u) 2, pow_mul]; norm_num
          _ ≤ ‖u.val‖ ^ 2 := pow_le_pow_left₀ (by positivity) h2σ 2
      calc 1 / ‖u.val‖ ^ 2 ≤ 1 / (4 : ℝ) ^ σf u :=
            one_div_le_one_div_of_le (by positivity) h4σ
        _ = (1/4 : ℝ) ^ σf u := by rw [one_div_pow]
        _ ≤ B * (1/4 : ℝ) ^ σf u := le_mul_of_one_le_left (by positivity) hB1
  have hbucket : ∀ u : XiZeros, ‖u.val‖ ≤ (2 : ℝ) ^ (σf u + 1) := by
    intro u
    have h1 : ‖u.val‖ < ⌊‖u.val‖⌋₊ + 1 := Nat.lt_floor_add_one _
    have h2 : ⌊‖u.val‖⌋₊ + 1 ≤ 2 ^ (Nat.log 2 ⌊‖u.val‖⌋₊ + 1) := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊‖u.val‖⌋₊
      omega
    calc ‖u.val‖ ≤ ((⌊‖u.val‖⌋₊ + 1 : ℕ) : ℝ) := by push_cast; linarith
      _ ≤ ((2 ^ (Nat.log 2 ⌊‖u.val‖⌋₊ + 1) : ℕ) : ℝ) := by exact_mod_cast h2
      _ = (2 : ℝ) ^ (σf u + 1) := by push_cast; rfl
  have hser : Summable (fun n : ℕ => ((n : ℝ) + 1) * (1/2 : ℝ) ^ n) := by
    have h1 : Summable (fun n : ℕ => (n : ℝ) ^ 1 * (1/2 : ℝ) ^ n) :=
      summable_pow_mul_geometric_of_norm_lt_one 1 (by rw [Real.norm_eq_abs]; norm_num)
    have h2 : Summable (fun n : ℕ => (1/2 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have h3 := h1.add h2
    simpa [add_mul, pow_one] using h3
  set T : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) * (1/2 : ℝ) ^ n with hTdef
  apply summable_of_sum_le (c := B * (2 * C * Real.log 2 * T))
    (by intro u; have := xiDivisor_nonneg u.val; positivity)
  intro F
  -- the bucket MASS bound at R = 2^(n+1)
  have hmass : ∀ n : ℕ,
      (∑ u ∈ F.filter (fun u => σf u = n), (xiDivisor u.val : ℝ))
        ≤ C * (2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * Real.log 2 := by
    intro n
    have hR2 : (2 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hnorm_mem : ∀ u ∈ F.filter (fun u => σf u = n), ‖u.val‖ ≤ (2 : ℝ) ^ (n + 1) := by
      intro u hu
      have hb := hbucket u
      rw [(Finset.mem_filter.mp hu).2] at hb
      exact hb
    have himg : (∑ u ∈ F.filter (fun u => σf u = n), (xiDivisor u.val : ℝ))
        = ∑ z ∈ (F.filter (fun u => σf u = n)).image Subtype.val,
            ((MeromorphicOn.divisor xi (Metric.closedBall 0 ((2 : ℝ) ^ (n + 1)))) z : ℝ) := by
      refine Eq.trans ?_ (Finset.sum_image (fun a _ b _ h => Subtype.val_injective h)).symm
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [xiDivisor_eq_ball_divisor (hnorm_mem u hu)]
    rw [himg]
    calc (∑ z ∈ (F.filter (fun u => σf u = n)).image Subtype.val,
            ((MeromorphicOn.divisor xi (Metric.closedBall 0 ((2 : ℝ) ^ (n + 1)))) z : ℝ))
        ≤ C * (2 : ℝ) ^ (n + 1) * Real.log ((2 : ℝ) ^ (n + 1)) := by
          apply divisorSum_le_of_zeros_in_ball hCount hR2
          · intro z hz
            obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hz
            exact u.property
          · intro z hz
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
            exact hnorm_mem u hu
      _ = C * (2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * Real.log 2 := by
          rw [Real.log_pow]; push_cast; ring
  calc ∑ u ∈ F, (xiDivisor u.val : ℝ) / ‖u.val‖ ^ 2
      ≤ ∑ u ∈ F, (xiDivisor u.val : ℝ) * (B * (1/4 : ℝ) ^ σf u) := by
        refine Finset.sum_le_sum fun u _ => ?_
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left (hpoint u) (xiDivisor_nonneg u.val)
    _ = ∑ n ∈ F.image σf, ∑ u ∈ F.filter (fun u => σf u = n),
          (xiDivisor u.val : ℝ) * (B * (1/4 : ℝ) ^ σf u) :=
        (Finset.sum_fiberwise_of_maps_to (fun u hu => Finset.mem_image_of_mem σf hu) _).symm
    _ = ∑ n ∈ F.image σf, (B * (1/4 : ℝ) ^ n) *
          ∑ u ∈ F.filter (fun u => σf u = n), (xiDivisor u.val : ℝ) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [(Finset.mem_filter.mp hu).2]
        ring
    _ ≤ ∑ n ∈ F.image σf, (B * (1/4 : ℝ) ^ n) *
          (C * (2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * Real.log 2) := by
        refine Finset.sum_le_sum fun n _ => ?_
        exact mul_le_mul_of_nonneg_left (hmass n) (by positivity)
    _ = ∑ n ∈ F.image σf, (B * (2 * C * Real.log 2)) * (((n : ℝ) + 1) * (1/2 : ℝ) ^ n) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        have h24 : (2 : ℝ) ^ (n + 1) * (1/4 : ℝ) ^ n = 2 * (1/2 : ℝ) ^ n := by
          rw [pow_succ, show ((1/2 : ℝ)) ^ n = (2 * (1/4 : ℝ)) ^ n by norm_num, mul_pow]
          ring
        calc (B * (1/4 : ℝ) ^ n) * (C * (2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * Real.log 2)
            = B * C * Real.log 2 * ((n : ℝ) + 1) * ((2 : ℝ) ^ (n + 1) * (1/4 : ℝ) ^ n) := by
              ring
          _ = B * C * Real.log 2 * ((n : ℝ) + 1) * (2 * (1/2 : ℝ) ^ n) := by rw [h24]
          _ = (B * (2 * C * Real.log 2)) * (((n : ℝ) + 1) * (1/2 : ℝ) ^ n) := by ring
    _ = (B * (2 * C * Real.log 2)) * ∑ n ∈ F.image σf, (((n : ℝ) + 1) * (1/2 : ℝ) ^ n) := by
        rw [Finset.mul_sum]
    _ ≤ (B * (2 * C * Real.log 2)) * T := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [hTdef]
        exact hser.sum_le_tsum _ (fun n _ => by positivity)
    _ = B * (2 * C * Real.log 2 * T) := by ring

/-- The genus-1 factor is quadratically close to `1`: `‖(1−z)e^z − 1‖ ≤ 3‖z‖²`
for `‖z‖ ≤ 1` — the keystone's Taylor estimate transposed
(`(1−z)e^z = (1+u)e^{−u}` at `u = −z`; same two Mathlib bounds). -/
private lemma norm_E1_sub_one_le {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(1 - z) * Complex.exp z - 1‖ ≤ 3 * ‖z‖ ^ 2 := by
  have hfac : (1 - z) * Complex.exp z - 1
      = (Complex.exp z - 1 - z) - z * (Complex.exp z - 1) := by ring
  have h1 : ‖Complex.exp z - 1 - z‖ ≤ ‖z‖ ^ 2 := Complex.norm_exp_sub_one_sub_id_le hz
  have h2 : ‖Complex.exp z - 1‖ ≤ 2 * ‖z‖ := Complex.norm_exp_sub_one_le hz
  calc ‖(1 - z) * Complex.exp z - 1‖
      = ‖(Complex.exp z - 1 - z) - z * (Complex.exp z - 1)‖ := by rw [hfac]
    _ ≤ ‖Complex.exp z - 1 - z‖ + ‖z * (Complex.exp z - 1)‖ := norm_sub_le _ _
    _ = ‖Complex.exp z - 1 - z‖ + ‖z‖ * ‖Complex.exp z - 1‖ := by rw [norm_mul]
    _ ≤ ‖z‖ ^ 2 + ‖z‖ * (2 * ‖z‖) := by gcongr
    _ = 3 * ‖z‖ ^ 2 := by ring

/-- Powers stay quadratically close to `1`: if `‖a − 1‖ ≤ δ` then
`‖a^m − 1‖ ≤ m·δ·(1+δ)^m` (geometric-sum identity + termwise bounds). -/
private lemma norm_pow_sub_one_le' {a : ℂ} {δ : ℝ} (hδ0 : 0 ≤ δ) (ha : ‖a - 1‖ ≤ δ) (m : ℕ) :
    ‖a ^ m - 1‖ ≤ m * δ * (1 + δ) ^ m := by
  have hnorm_a : ‖a‖ ≤ 1 + δ := by
    calc ‖a‖ = ‖(a - 1) + 1‖ := by ring_nf
      _ ≤ ‖a - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ δ + 1 := by rw [norm_one]; linarith
      _ = 1 + δ := by ring
  have hgeom : a ^ m - 1 = (a - 1) * ∑ k ∈ Finset.range m, a ^ k := by
    rw [← geom_sum_mul, mul_comm]
  rw [hgeom, norm_mul]
  have hsum : ‖∑ k ∈ Finset.range m, a ^ k‖ ≤ m * (1 + δ) ^ m := by
    calc ‖∑ k ∈ Finset.range m, a ^ k‖ ≤ ∑ k ∈ Finset.range m, ‖a ^ k‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range m, (1 + δ) ^ m := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [norm_pow]
          calc ‖a‖ ^ k ≤ (1 + δ) ^ k := pow_le_pow_left₀ (norm_nonneg a) hnorm_a k
            _ ≤ (1 + δ) ^ m := pow_le_pow_right₀ (by linarith)
                (Finset.mem_range.mp hk).le
      _ = m * (1 + δ) ^ m := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc ‖a - 1‖ * ‖∑ k ∈ Finset.range m, a ^ k‖ ≤ δ * (m * (1 + δ) ^ m) :=
        mul_le_mul ha hsum (norm_nonneg _) hδ0
    _ = m * δ * (1 + δ) ^ m := by ring

/-- **Step 3b — the product over ξ's zeros converges locally uniformly on
ℂ.** Fill route: `‖E₁(z) − 1‖ ≤ C‖z‖²` on compacts + S3a via the M-test;
the worked patterns are the keystone's `multipliable_weierstrass` and the
corpus's `multipliableLocallyUniformlyOn_eta`. -/
private theorem xiFactor_multipliableLocallyUniformlyOn :
    MultipliableLocallyUniformlyOn (fun u : XiZeros => xiFactor u) Set.univ := by
  classical
  obtain ⟨C, hCpos, hCount⟩ := xi_zeroCount
  have hfun : (fun u : XiZeros => xiFactor u)
      = fun u : XiZeros => fun s => 1 + (xiFactor u s - 1) := by
    funext u s; ring
  rw [hfun]
  refine ⟨fun s => ∏' u : XiZeros, (1 + (xiFactor u s - 1)), ?_⟩
  apply hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ
  intro K _hKsub hcK
  -- a norm radius for the compact
  obtain ⟨r, hr⟩ := hcK.isBounded.subset_closedBall 0
  set R : ℝ := max r 1 with hRdef
  have hRpos : (0 : ℝ) < R := lt_of_lt_of_le one_pos (le_max_right r 1)
  have hKR : ∀ x ∈ K, ‖x‖ ≤ R := by
    intro x hx
    have := hr hx
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact le_trans this (le_max_left r 1)
  -- the weight and its summability
  set W : ℝ := 3 * R ^ 2 * Real.exp (12 * C * R ^ 2) with hWdef
  have hWpos : 0 < W := by rw [hWdef]; positivity
  have hsum : Summable (fun u : XiZeros => W * ((xiDivisor u.val : ℝ) / ‖u.val‖ ^ 2)) :=
    xiZeros_summable_divisor_inv_sq.mul_left W
  set N : ℝ := max (2 * R) 2 with hNdef
  refine Summable.hasProdUniformlyOn_one_add hcK hsum ?_ ?_
  · -- the cofinite M-test bound: fails only on the finitely many zeros with ‖u‖ ≤ N
    rw [Filter.eventually_cofinite]
    apply Set.Finite.subset (xiZeros_finite_norm_le N)
    intro u hu
    simp only [Set.mem_setOf_eq] at hu ⊢
    by_contra hN
    push_neg at hN
    apply hu
    intro x hx
    have hNu : N ≤ ‖u.val‖ := hN.le
    have hu2 : (2 : ℝ) ≤ ‖u.val‖ := le_trans (le_max_right (2 * R) 2) hNu
    have huR : 2 * R ≤ ‖u.val‖ := le_trans (le_max_left (2 * R) 2) hNu
    have hu0 : (0 : ℝ) < ‖u.val‖ := lt_of_lt_of_le two_pos hu2
    -- ‖x/u‖ ≤ 1/2 ≤ 1 and the E₁ estimate
    have hxu : ‖x / u.val‖ ≤ 1 := by
      rw [norm_div, div_le_one hu0]
      calc ‖x‖ ≤ R := hKR x hx
        _ ≤ 2 * R := by linarith
        _ ≤ ‖u.val‖ := huR
    set δ : ℝ := 3 * R ^ 2 / ‖u.val‖ ^ 2 with hδdef
    have hδ0 : 0 ≤ δ := by rw [hδdef]; positivity
    have hδb : ‖(1 - x / u.val) * Complex.exp (x / u.val) - 1‖ ≤ δ := by
      calc ‖(1 - x / u.val) * Complex.exp (x / u.val) - 1‖
          ≤ 3 * ‖x / u.val‖ ^ 2 := norm_E1_sub_one_le hxu
        _ ≤ δ := by
            rw [hδdef, norm_div, div_pow]
            have : ‖x‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg x) (hKR x hx) 2
            rw [mul_div_assoc]
            gcongr
    set m : ℕ := (xiDivisor u.val).toNat with hmdef
    have hZnn : (0 : ℤ) ≤ xiDivisor u.val := by exact_mod_cast xiDivisor_nonneg u.val
    have hmcast : ((m : ℤ) : ℝ) = (xiDivisor u.val : ℝ) := by
      rw [hmdef, Int.toNat_of_nonneg hZnn]
    -- multiplicity ratio bound: m/‖u‖² ≤ 4C
    have hmb : (m : ℝ) ≤ 4 * C * ‖u.val‖ ^ 2 := by
      have hlog : Real.log (‖u.val‖ + 2) ≤ 2 * ‖u.val‖ := by
        calc Real.log (‖u.val‖ + 2) ≤ (‖u.val‖ + 2) - 1 :=
              Real.log_le_sub_one_of_pos (by linarith)
          _ ≤ 2 * ‖u.val‖ := by linarith
      have hlognn : 0 ≤ Real.log (‖u.val‖ + 2) := Real.log_nonneg (by linarith)
      have hple : ‖u.val‖ + 2 ≤ 2 * ‖u.val‖ := by linarith
      calc (m : ℝ) = (xiDivisor u.val : ℝ) := by exact_mod_cast hmcast
        _ ≤ C * (‖u.val‖ + 2) * Real.log (‖u.val‖ + 2) := xiDivisor_le_of_count hCount u
        _ = C * ((‖u.val‖ + 2) * Real.log (‖u.val‖ + 2)) := by ring
        _ ≤ C * ((2 * ‖u.val‖) * (2 * ‖u.val‖)) := by
            apply mul_le_mul_of_nonneg_left _ hCpos.le
            exact mul_le_mul hple hlog hlognn (by linarith)
        _ = 4 * C * ‖u.val‖ ^ 2 := by ring
    -- exponent control: (1+δ)^m ≤ exp(12CR²)
    have hexp : (1 + δ) ^ m ≤ Real.exp (12 * C * R ^ 2) := by
      calc (1 + δ) ^ m ≤ Real.exp δ ^ m :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp δ]) m
        _ = Real.exp (m * δ) := (Real.exp_nat_mul δ m).symm
        _ ≤ Real.exp (12 * C * R ^ 2) := by
            apply Real.exp_le_exp.mpr
            have hmd : (m : ℝ) * δ = 3 * R ^ 2 * ((m : ℝ) / ‖u.val‖ ^ 2) := by
              rw [hδdef]; field_simp
            rw [hmd]
            calc 3 * R ^ 2 * ((m : ℝ) / ‖u.val‖ ^ 2) ≤ 3 * R ^ 2 * (4 * C) := by
                  apply mul_le_mul_of_nonneg_left _ (by positivity)
                  rw [div_le_iff₀ (by positivity)]
                  linarith [hmb]
              _ = 12 * C * R ^ 2 := by ring
    -- assemble the factor bound
    have hfactor : xiFactor u x
        = ((1 - x / u.val) * Complex.exp (x / u.val)) ^ m := rfl
    calc ‖xiFactor u x - 1‖
        = ‖((1 - x / u.val) * Complex.exp (x / u.val)) ^ m - 1‖ := by rw [hfactor]
      _ ≤ m * δ * (1 + δ) ^ m := norm_pow_sub_one_le' hδ0 hδb m
      _ ≤ m * δ * Real.exp (12 * C * R ^ 2) := by
          apply mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = (3 * R ^ 2 * ((m : ℝ) / ‖u.val‖ ^ 2)) * Real.exp (12 * C * R ^ 2) := by
          rw [hδdef]; field_simp
      _ = W * ((m : ℝ) / ‖u.val‖ ^ 2) := by rw [hWdef]; ring
      _ = W * ((xiDivisor u.val : ℝ) / ‖u.val‖ ^ 2) := by
          congr 1
          rw [show ((m : ℝ)) = (xiDivisor u.val : ℝ) by exact_mod_cast hmcast]
  · -- continuity of each factor on K
    intro u
    apply Continuous.continuousOn
    unfold xiFactor
    fun_prop

/-- The Hadamard product over ξ's zeros. -/
private noncomputable def xiProduct (s : ℂ) : ℂ :=
  ∏' u : XiZeros, xiFactor u s

/-- Zeros of ξ are nonzero (ξ(0) = ½). -/
private lemma xiZero_ne_zero (u : XiZeros) : u.val ≠ 0 := by
  intro h
  have := u.property
  rw [h, xi_zero] at this
  norm_num at this

/-- The linear factor is nonzero off the zero: `s ≠ u ⟹ 1 − s/u ≠ 0`. -/
private lemma one_sub_div_ne_zero (u : XiZeros) {s : ℂ} (hsu : s ≠ u.val) :
    (1 : ℂ) - s / u.val ≠ 0 := by
  intro h
  apply hsu
  rw [sub_eq_zero, eq_comm, div_eq_one_iff_eq (xiZero_ne_zero u)] at h
  exact h

/-- Each factor is entire. -/
private lemma xiFactor_differentiable (u : XiZeros) : Differentiable ℂ (xiFactor u) := by
  unfold xiFactor
  fun_prop

/-- The factor vanishes only at its own zero: for `s ≠ u`, `xiFactor u s ≠ 0`. -/
private lemma xiFactor_ne_zero (u : XiZeros) {s : ℂ} (hsu : s ≠ u.val) : xiFactor u s ≠ 0 := by
  unfold xiFactor
  apply pow_ne_zero
  exact mul_ne_zero (one_sub_div_ne_zero u hsu) (Complex.exp_ne_zero _)

/-- The pointwise tail bound (the S3b estimate at a single point): beyond the
threshold `max (2(‖s‖+1)) 2`, `‖xiFactor u s − 1‖ ≤ W·m_u/‖u‖²`. -/
private lemma xiFactor_sub_one_bound (s : ℂ) :
    ∃ W : ℝ, 0 < W ∧ ∀ u : XiZeros, max (2 * (‖s‖ + 1)) 2 ≤ ‖u.val‖ →
      ‖xiFactor u s - 1‖ ≤ W * ((xiDivisor u.val : ℝ) / ‖u.val‖ ^ 2) := by
  classical
  obtain ⟨C, hCpos, hCount⟩ := xi_zeroCount
  set R : ℝ := ‖s‖ + 1 with hRdef
  have hRpos : (0 : ℝ) < R := by positivity
  refine ⟨3 * R ^ 2 * Real.exp (12 * C * R ^ 2), by positivity, fun u hNu => ?_⟩
  have hu2 : (2 : ℝ) ≤ ‖u.val‖ := le_trans (le_max_right (2 * R) 2) hNu
  have huR : 2 * R ≤ ‖u.val‖ := le_trans (le_max_left (2 * R) 2) hNu
  have hu0 : (0 : ℝ) < ‖u.val‖ := lt_of_lt_of_le two_pos hu2
  have hxu : ‖s / u.val‖ ≤ 1 := by
    rw [norm_div, div_le_one hu0]
    calc ‖s‖ ≤ R := by rw [hRdef]; linarith
      _ ≤ 2 * R := by linarith
      _ ≤ ‖u.val‖ := huR
  set δ : ℝ := 3 * R ^ 2 / ‖u.val‖ ^ 2 with hδdef
  have hδ0 : 0 ≤ δ := by rw [hδdef]; positivity
  have hδb : ‖(1 - s / u.val) * Complex.exp (s / u.val) - 1‖ ≤ δ := by
    calc ‖(1 - s / u.val) * Complex.exp (s / u.val) - 1‖
        ≤ 3 * ‖s / u.val‖ ^ 2 := norm_E1_sub_one_le hxu
      _ ≤ δ := by
          rw [hδdef, norm_div, div_pow, mul_div_assoc]
          gcongr
          rw [hRdef]
          linarith [norm_nonneg s]
  set m : ℕ := (xiDivisor u.val).toNat with hmdef
  have hZnn : (0 : ℤ) ≤ xiDivisor u.val := by exact_mod_cast xiDivisor_nonneg u.val
  have hmcast : ((m : ℤ) : ℝ) = (xiDivisor u.val : ℝ) := by
    rw [hmdef, Int.toNat_of_nonneg hZnn]
  have hmb : (m : ℝ) ≤ 4 * C * ‖u.val‖ ^ 2 := by
    have hlog : Real.log (‖u.val‖ + 2) ≤ 2 * ‖u.val‖ := by
      calc Real.log (‖u.val‖ + 2) ≤ (‖u.val‖ + 2) - 1 :=
            Real.log_le_sub_one_of_pos (by linarith)
        _ ≤ 2 * ‖u.val‖ := by linarith
    have hlognn : 0 ≤ Real.log (‖u.val‖ + 2) := Real.log_nonneg (by linarith)
    have hple : ‖u.val‖ + 2 ≤ 2 * ‖u.val‖ := by linarith
    calc (m : ℝ) = (xiDivisor u.val : ℝ) := by exact_mod_cast hmcast
      _ ≤ C * (‖u.val‖ + 2) * Real.log (‖u.val‖ + 2) := xiDivisor_le_of_count hCount u
      _ = C * ((‖u.val‖ + 2) * Real.log (‖u.val‖ + 2)) := by ring
      _ ≤ C * ((2 * ‖u.val‖) * (2 * ‖u.val‖)) := by
          apply mul_le_mul_of_nonneg_left _ hCpos.le
          exact mul_le_mul hple hlog hlognn (by linarith)
      _ = 4 * C * ‖u.val‖ ^ 2 := by ring
  have hexp : (1 + δ) ^ m ≤ Real.exp (12 * C * R ^ 2) := by
    calc (1 + δ) ^ m ≤ Real.exp δ ^ m :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp δ]) m
      _ = Real.exp (m * δ) := (Real.exp_nat_mul δ m).symm
      _ ≤ Real.exp (12 * C * R ^ 2) := by
          apply Real.exp_le_exp.mpr
          have hmd : (m : ℝ) * δ = 3 * R ^ 2 * ((m : ℝ) / ‖u.val‖ ^ 2) := by
            rw [hδdef]; field_simp
          rw [hmd]
          calc 3 * R ^ 2 * ((m : ℝ) / ‖u.val‖ ^ 2) ≤ 3 * R ^ 2 * (4 * C) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                rw [div_le_iff₀ (by positivity)]
                linarith [hmb]
            _ = 12 * C * R ^ 2 := by ring
  have hfactor : xiFactor u s
      = ((1 - s / u.val) * Complex.exp (s / u.val)) ^ m := rfl
  calc ‖xiFactor u s - 1‖
      = ‖((1 - s / u.val) * Complex.exp (s / u.val)) ^ m - 1‖ := by rw [hfactor]
    _ ≤ m * δ * (1 + δ) ^ m := norm_pow_sub_one_le' hδ0 hδb m
    _ ≤ m * δ * Real.exp (12 * C * R ^ 2) := by
        apply mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (3 * R ^ 2 * ((m : ℝ) / ‖u.val‖ ^ 2)) * Real.exp (12 * C * R ^ 2) := by
        rw [hδdef]; field_simp
    _ = (3 * R ^ 2 * Real.exp (12 * C * R ^ 2)) * ((m : ℝ) / ‖u.val‖ ^ 2) := by ring
    _ = (3 * R ^ 2 * Real.exp (12 * C * R ^ 2)) * ((xiDivisor u.val : ℝ) / ‖u.val‖ ^ 2) := by
        rw [show ((m : ℝ)) = ((xiDivisor u.val : ℤ) : ℝ) from by exact_mod_cast hmcast]

/-- The pointwise summability of the factor deviations. -/
private lemma xiFactor_sub_one_summable (s : ℂ) :
    Summable (fun u : XiZeros => ‖xiFactor u s - 1‖) := by
  obtain ⟨W, hWpos, hbound⟩ := xiFactor_sub_one_bound s
  apply Summable.of_norm_bounded_eventually
    (g := fun u : XiZeros => W * ((xiDivisor u.val : ℝ) / ‖u.val‖ ^ 2))
    (xiZeros_summable_divisor_inv_sq.mul_left W)
  rw [Filter.eventually_cofinite]
  apply Set.Finite.subset (xiZeros_finite_norm_le (max (2 * (‖s‖ + 1)) 2))
  intro u hu
  simp only [Set.mem_setOf_eq] at hu ⊢
  by_contra hN
  push_neg at hN
  apply hu
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact hbound u hN.le

/-- The product is entire (locally uniform limit of finite products; the η pattern). -/
private lemma xiProduct_differentiable : Differentiable ℂ xiProduct := by
  intro z
  refine ((xiFactor_multipliableLocallyUniformlyOn.hasProdLocallyUniformlyOn.differentiableOn
    ?_ isOpen_univ z (Set.mem_univ z)).differentiableAt
    (isOpen_univ.mem_nhds (Set.mem_univ z)))
  filter_upwards with F
  simpa [Finset.prod_fn] using
    DifferentiableOn.finset_prod (fun u _ => (xiFactor_differentiable u).differentiableOn)

/-- Off the zero set the product does not vanish. -/
private lemma xiProduct_ne_zero {s : ℂ} (hs : xi s ≠ 0) : xiProduct s ≠ 0 := by
  have hne : ∀ u : XiZeros, s ≠ u.val := fun u h => hs (h ▸ u.property)
  have hrw : xiProduct s = ∏' u : XiZeros, (1 + (xiFactor u s - 1)) := by
    unfold xiProduct
    congr 1
    funext u
    ring
  rw [hrw]
  apply tprod_one_add_ne_zero_of_summable
  · intro u
    have h1 : (1 : ℂ) + (xiFactor u s - 1) = xiFactor u s := by ring
    rw [h1]
    exact xiFactor_ne_zero u (hne u)
  · exact xiFactor_sub_one_summable s

/-- The per-factor log-derivative: `logDeriv (E₁(·/u)^m) s = m·(1/(s−u) + 1/u)`. -/
private lemma logDeriv_xiFactor (u : XiZeros) {s : ℂ} (hsu : s ≠ u.val) :
    logDeriv (xiFactor u) s = (xiDivisor u.val : ℂ) * (1 / (s - u.val) + 1 / u.val) := by
  have hu0 : (u.val : ℂ) ≠ 0 := xiZero_ne_zero u
  have hZnn : (0 : ℤ) ≤ xiDivisor u.val := by exact_mod_cast xiDivisor_nonneg u.val
  set m : ℕ := (xiDivisor u.val).toNat with hmdef
  have hmcast : ((m : ℤ) : ℂ) = (xiDivisor u.val : ℂ) := by
    rw [hmdef, Int.toNat_of_nonneg hZnn]
  -- the base factor and its derivative
  set g : ℂ → ℂ := fun z => (1 - z / u.val) * Complex.exp (z / u.val) with hgdef
  have hgs : g s ≠ 0 :=
    mul_ne_zero (one_sub_div_ne_zero u hsu) (Complex.exp_ne_zero _)
  have hg' : HasDerivAt g (-(s / u.val ^ 2) * Complex.exp (s / u.val)) s := by
    have h1 : HasDerivAt (fun z : ℂ => 1 - z / u.val) (-(1 / u.val)) s := by
      simpa using ((hasDerivAt_id s).div_const (u.val : ℂ)).const_sub 1
    have h2 : HasDerivAt (fun z : ℂ => Complex.exp (z / u.val))
        (Complex.exp (s / u.val) * (1 / u.val)) s := by
      exact ((Complex.hasDerivAt_exp (s / u.val)).comp s
        ((hasDerivAt_id s).div_const (u.val : ℂ))).congr_deriv (by simp)
    have := h1.mul h2
    refine this.congr_deriv ?_
    field_simp
    ring
  -- logDeriv of the m-th power
  have hpow : HasDerivAt (fun z => g z ^ m) (m * g s ^ (m - 1) * (-(s / u.val ^ 2)
      * Complex.exp (s / u.val))) s := hg'.pow m
  have hxifac : xiFactor u = fun z => g z ^ m := rfl
  rw [hxifac, logDeriv, Pi.div_apply, hpow.deriv]
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · -- m = 0: both sides vanish
    have hd0 : ((xiDivisor u.val : ℤ) : ℂ) = 0 := by rw [← hmcast, hm0]; norm_num
    rw [hm0, hd0]
    simp
  · -- m ≥ 1: cancel g^{m−1}, then close the field algebra
    have hexp_ne : Complex.exp (s / u.val) ≠ 0 := Complex.exp_ne_zero _
    have hsub : (1 : ℂ) - s / u.val ≠ 0 := one_sub_div_ne_zero u hsu
    have hms : g s ^ m = g s ^ (m - 1) * g s := by
      rw [← pow_succ, Nat.sub_add_cancel hmpos]
    have hnum : (m : ℂ) * g s ^ (m - 1) * (-(s / u.val ^ 2) * Complex.exp (s / u.val))
        = g s ^ (m - 1) * ((m : ℂ) * (-(s / u.val ^ 2) * Complex.exp (s / u.val))) := by
      ring
    rw [hnum, hms, mul_div_mul_left _ _ (pow_ne_zero _ hgs), ← hmcast]
    have hgexp : g s = (1 - s / u.val) * Complex.exp (s / u.val) := rfl
    rw [hgexp]
    have hsu' : s - u.val ≠ 0 := sub_ne_zero.mpr hsu
    have hx : -s + (u.val : ℂ) ≠ 0 := by
      intro h
      exact hsu' (by linear_combination -h)
    push_cast
    field_simp
    ring

/-- **The engine half of S4′** — the log-derivative of the Hadamard product is the
zero sum, at every point off the zero set (`logDeriv_tprod_eq_tsum`'s fourth fire;
the summability rides `Σ m_ρ/‖ρ‖²` since `1/(s−ρ) + 1/ρ = s/(ρ(s−ρ))`). -/
private lemma logDeriv_xiProduct {s : ℂ} (hs : xi s ≠ 0) :
    logDeriv xiProduct s
      = ∑' u : XiZeros, ((xiDivisor u.val : ℂ) * (1 / (s - u.val) + 1 / u.val)) := by
  classical
  have hne : ∀ u : XiZeros, s ≠ u.val := fun u h => hs (h ▸ u.property)
  -- summability of the log-derivative terms
  have hm : Summable (fun u : XiZeros => logDeriv (xiFactor u) s) := by
    apply Summable.congr _ (fun u => (logDeriv_xiFactor u (hne u)).symm)
    -- Summable m·(1/(s−u)+1/u), bounded eventually by 2‖s‖·m/‖u‖²
    apply Summable.of_norm_bounded_eventually
      (g := fun u : XiZeros => (2 * ‖s‖) * ((xiDivisor u.val : ℝ) / ‖u.val‖ ^ 2))
      (xiZeros_summable_divisor_inv_sq.mul_left (2 * ‖s‖))
    rw [Filter.eventually_cofinite]
    apply Set.Finite.subset (xiZeros_finite_norm_le (2 * ‖s‖ + 2))
    intro u hu
    simp only [Set.mem_setOf_eq] at hu ⊢
    by_contra hN
    push_neg at hN
    apply hu
    have hu0 : (0 : ℝ) < ‖u.val‖ := by linarith [norm_nonneg s]
    have hsu' : (s : ℂ) - u.val ≠ 0 := sub_ne_zero.mpr (hne u)
    have hu0' : (u.val : ℂ) ≠ 0 := xiZero_ne_zero u
    -- collapse the two fractions and bound
    have hcollapse : (1 / (s - u.val) + 1 / u.val) = s / (u.val * (s - u.val)) := by
      field_simp
      ring
    have hlower : ‖u.val‖ / 2 ≤ ‖s - u.val‖ := by
      have h1 : ‖s - u.val‖ ≥ ‖u.val‖ - ‖s‖ := by
        calc ‖s - u.val‖ = ‖u.val - s‖ := by rw [norm_sub_rev]
          _ ≥ ‖u.val‖ - ‖s‖ := norm_sub_norm_le _ _
      linarith [hN.le]
    have hZnn : (0 : ℝ) ≤ (xiDivisor u.val : ℝ) := xiDivisor_nonneg u.val
    calc ‖(xiDivisor u.val : ℂ) * (1 / (s - u.val) + 1 / u.val)‖
        = (xiDivisor u.val : ℝ) * ‖(1 / (s - u.val) + 1 / u.val)‖ := by
          rw [norm_mul]
          congr 1
          rw [show ((xiDivisor u.val : ℤ) : ℂ) = (((xiDivisor u.val : ℤ) : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_of_nonneg hZnn]
      _ = (xiDivisor u.val : ℝ) * (‖s‖ / (‖u.val‖ * ‖s - u.val‖)) := by
          rw [hcollapse, norm_div, norm_mul]
      _ ≤ (xiDivisor u.val : ℝ) * (‖s‖ / (‖u.val‖ * (‖u.val‖ / 2))) := by
          apply mul_le_mul_of_nonneg_left _ hZnn
          apply div_le_div_of_nonneg_left (norm_nonneg s) (by positivity)
          exact mul_le_mul_of_nonneg_left hlower (norm_nonneg _)
      _ = (2 * ‖s‖) * ((xiDivisor u.val : ℝ) / ‖u.val‖ ^ 2) := by
          field_simp
  -- fire the engine
  have h := logDeriv_tprod_eq_tsum (s := Set.univ) isOpen_univ (Set.mem_univ s)
    (f := fun u : XiZeros => xiFactor u)
    (fun u => xiFactor_ne_zero u (hne u))
    (fun u => (xiFactor_differentiable u).differentiableOn)
    hm
    xiFactor_multipliableLocallyUniformlyOn
    (xiProduct_ne_zero hs)
  have h2 : logDeriv xiProduct s = ∑' u : XiZeros, logDeriv (xiFactor u) s := h
  rw [h2]
  exact tsum_congr fun u => logDeriv_xiFactor u (hne u)

-- ── Stage 2 bricks: the product's local structure at each zero ──

/-- The product splits off any single factor. -/
private lemma xiProduct_split (u₀ : XiZeros) (s : ℂ) :
    xiProduct s = xiFactor u₀ s
      * ∏' u : ({u₀}ᶜ : Set XiZeros), xiFactor u.val s := by
  have hms : Multipliable ((fun u : XiZeros => xiFactor u s) ∘ (↑) :
      ({u₀} : Set XiZeros) → ℂ) := by
    haveI : Finite ({u₀} : Set XiZeros) := (Set.finite_singleton u₀).to_subtype
    exact Multipliable.of_finite
  have hmc : Multipliable ((fun u : XiZeros => xiFactor u s) ∘ (↑) :
      ({u₀}ᶜ : Set XiZeros) → ℂ) := by
    have hnorm := (xiFactor_sub_one_summable s).subtype (({u₀}ᶜ : Set XiZeros))
    have h2 : Summable (fun v : ({u₀}ᶜ : Set XiZeros) => xiFactor v.val s - 1) :=
      hnorm.of_norm
    have h := Complex.multipliable_one_add_of_summable h2
    exact h.congr fun v => by simp only [Function.comp_apply]; ring
  have h := Multipliable.tprod_mul_tprod_compl (f := fun u : XiZeros => xiFactor u s) hms hmc
  calc xiProduct s = ∏' u : XiZeros, xiFactor u s := rfl
    _ = (∏' u : ({u₀} : Set XiZeros), xiFactor u.val s)
        * ∏' u : ({u₀}ᶜ : Set XiZeros), xiFactor u.val s := h.symm
    _ = xiFactor u₀ s * ∏' u : ({u₀}ᶜ : Set XiZeros), xiFactor u.val s := by
        rw [show (∏' u : ({u₀} : Set XiZeros), xiFactor u.val s) = xiFactor u₀ s from
          tprod_singleton u₀ (fun u : XiZeros => xiFactor u s)]

/-- The complementary product does not vanish at the omitted zero. -/
private lemma xiProduct_rest_ne_zero (u₀ : XiZeros) :
    (∏' u : ({u₀}ᶜ : Set XiZeros), xiFactor u.val u₀.val) ≠ 0 := by
  have hrw : (∏' u : ({u₀}ᶜ : Set XiZeros), xiFactor u.val u₀.val)
      = ∏' u : ({u₀}ᶜ : Set XiZeros), (1 + (xiFactor u.val u₀.val - 1)) := by
    exact tprod_congr fun u => by ring
  rw [hrw]
  apply tprod_one_add_ne_zero_of_summable
  · intro u
    have hvne : u.val ≠ u₀ := fun h => u.property (Set.mem_singleton_iff.mpr h)
    have hne : u₀.val ≠ u.val.val := (Subtype.val_injective.ne hvne).symm
    have h1 : (1 : ℂ) + (xiFactor u.val u₀.val - 1) = xiFactor u.val u₀.val := by ring
    rw [h1]
    exact xiFactor_ne_zero u.val hne
  · have hs := (xiFactor_sub_one_summable u₀.val).subtype ({u₀}ᶜ : Set XiZeros)
    exact hs.congr fun u => rfl

/-- The omitted factor in explicit unit form: `xiFactor u₀ s = (s−u₀)^m · unit(s)^m`. -/
private lemma xiFactor_eq_pow_mul_unit (u₀ : XiZeros) (s : ℂ) :
    xiFactor u₀ s = (s - u₀.val) ^ (xiDivisor u₀.val).toNat
      * ((-1 / u₀.val) * Complex.exp (s / u₀.val)) ^ (xiDivisor u₀.val).toNat := by
  unfold xiFactor
  rw [← mul_pow]
  congr 1
  have hu := xiZero_ne_zero u₀
  field_simp
  ring

/-- The S3b M-test, generalized to an arbitrary subfamily of zeros: the product over
any `S : Set XiZeros` converges locally uniformly on ℂ. -/
private theorem xiFactor_multipliableLocallyUniformlyOn_subtype (S : Set XiZeros) :
    MultipliableLocallyUniformlyOn (fun v : S => xiFactor v.val) Set.univ := by
  classical
  obtain ⟨C, hCpos, hCount⟩ := xi_zeroCount
  have hfun : (fun v : S => xiFactor v.val)
      = fun v : S => fun s => 1 + (xiFactor v.val s - 1) := by
    funext v s; ring
  rw [hfun]
  refine ⟨fun s => ∏' v : S, (1 + (xiFactor v.val s - 1)), ?_⟩
  apply hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ
  intro K _hKsub hcK
  obtain ⟨r, hr⟩ := hcK.isBounded.subset_closedBall 0
  set R : ℝ := max r 1 with hRdef
  have hRpos : (0 : ℝ) < R := lt_of_lt_of_le one_pos (le_max_right r 1)
  have hKR : ∀ x ∈ K, ‖x‖ ≤ R := by
    intro x hx
    have := hr hx
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact le_trans this (le_max_left r 1)
  set W : ℝ := 3 * R ^ 2 * Real.exp (12 * C * R ^ 2) with hWdef
  have hsum : Summable (fun v : S => W * ((xiDivisor v.val.val : ℝ) / ‖v.val.val‖ ^ 2)) := by
    have h0 := (xiZeros_summable_divisor_inv_sq.mul_left W).subtype S
    exact h0.congr fun v => rfl
  set N : ℝ := max (2 * R) 2 with hNdef
  refine Summable.hasProdUniformlyOn_one_add hcK hsum ?_ ?_
  · -- cofinite M-test bound on the subfamily
    rw [Filter.eventually_cofinite]
    have hfin : {v : S | ‖v.val.val‖ ≤ N}.Finite := by
      have h1 : {v : S | ‖v.val.val‖ ≤ N}
          = Subtype.val ⁻¹' {u : XiZeros | ‖u.val‖ ≤ N} := rfl
      rw [h1]
      exact (xiZeros_finite_norm_le N).preimage Subtype.val_injective.injOn
    apply Set.Finite.subset hfin
    intro v hv
    simp only [Set.mem_setOf_eq] at hv ⊢
    by_contra hN
    push_neg at hN
    apply hv
    intro x hx
    have hNu : N ≤ ‖v.val.val‖ := hN.le
    have hu2 : (2 : ℝ) ≤ ‖v.val.val‖ := le_trans (le_max_right (2 * R) 2) hNu
    have huR : 2 * R ≤ ‖v.val.val‖ := le_trans (le_max_left (2 * R) 2) hNu
    have hu0 : (0 : ℝ) < ‖v.val.val‖ := lt_of_lt_of_le two_pos hu2
    have hxu : ‖x / v.val.val‖ ≤ 1 := by
      rw [norm_div, div_le_one hu0]
      calc ‖x‖ ≤ R := hKR x hx
        _ ≤ 2 * R := by linarith
        _ ≤ ‖v.val.val‖ := huR
    set δ : ℝ := 3 * R ^ 2 / ‖v.val.val‖ ^ 2 with hδdef
    have hδ0 : 0 ≤ δ := by rw [hδdef]; positivity
    have hδb : ‖(1 - x / v.val.val) * Complex.exp (x / v.val.val) - 1‖ ≤ δ := by
      calc ‖(1 - x / v.val.val) * Complex.exp (x / v.val.val) - 1‖
          ≤ 3 * ‖x / v.val.val‖ ^ 2 := norm_E1_sub_one_le hxu
        _ ≤ δ := by
            rw [hδdef, norm_div, div_pow, mul_div_assoc]
            gcongr
            exact hKR x hx
    set m : ℕ := (xiDivisor v.val.val).toNat with hmdef
    have hZnn : (0 : ℤ) ≤ xiDivisor v.val.val := by exact_mod_cast xiDivisor_nonneg v.val.val
    have hmcast : ((m : ℤ) : ℝ) = (xiDivisor v.val.val : ℝ) := by
      rw [hmdef, Int.toNat_of_nonneg hZnn]
    have hmb : (m : ℝ) ≤ 4 * C * ‖v.val.val‖ ^ 2 := by
      have hlog : Real.log (‖v.val.val‖ + 2) ≤ 2 * ‖v.val.val‖ := by
        calc Real.log (‖v.val.val‖ + 2) ≤ (‖v.val.val‖ + 2) - 1 :=
              Real.log_le_sub_one_of_pos (by linarith)
          _ ≤ 2 * ‖v.val.val‖ := by linarith
      have hlognn : 0 ≤ Real.log (‖v.val.val‖ + 2) := Real.log_nonneg (by linarith)
      have hple : ‖v.val.val‖ + 2 ≤ 2 * ‖v.val.val‖ := by linarith
      calc (m : ℝ) = (xiDivisor v.val.val : ℝ) := by exact_mod_cast hmcast
        _ ≤ C * (‖v.val.val‖ + 2) * Real.log (‖v.val.val‖ + 2) :=
            xiDivisor_le_of_count hCount v.val
        _ = C * ((‖v.val.val‖ + 2) * Real.log (‖v.val.val‖ + 2)) := by ring
        _ ≤ C * ((2 * ‖v.val.val‖) * (2 * ‖v.val.val‖)) := by
            apply mul_le_mul_of_nonneg_left _ hCpos.le
            exact mul_le_mul hple hlog hlognn (by linarith)
        _ = 4 * C * ‖v.val.val‖ ^ 2 := by ring
    have hexp : (1 + δ) ^ m ≤ Real.exp (12 * C * R ^ 2) := by
      calc (1 + δ) ^ m ≤ Real.exp δ ^ m :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp δ]) m
        _ = Real.exp (m * δ) := (Real.exp_nat_mul δ m).symm
        _ ≤ Real.exp (12 * C * R ^ 2) := by
            apply Real.exp_le_exp.mpr
            have hmd : (m : ℝ) * δ = 3 * R ^ 2 * ((m : ℝ) / ‖v.val.val‖ ^ 2) := by
              rw [hδdef]; field_simp
            rw [hmd]
            calc 3 * R ^ 2 * ((m : ℝ) / ‖v.val.val‖ ^ 2) ≤ 3 * R ^ 2 * (4 * C) := by
                  apply mul_le_mul_of_nonneg_left _ (by positivity)
                  rw [div_le_iff₀ (by positivity)]
                  linarith [hmb]
              _ = 12 * C * R ^ 2 := by ring
    have hfactor : xiFactor v.val x
        = ((1 - x / v.val.val) * Complex.exp (x / v.val.val)) ^ m := rfl
    calc ‖xiFactor v.val x - 1‖
        = ‖((1 - x / v.val.val) * Complex.exp (x / v.val.val)) ^ m - 1‖ := by rw [hfactor]
      _ ≤ m * δ * (1 + δ) ^ m := norm_pow_sub_one_le' hδ0 hδb m
      _ ≤ m * δ * Real.exp (12 * C * R ^ 2) := by
          apply mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = (3 * R ^ 2 * ((m : ℝ) / ‖v.val.val‖ ^ 2)) * Real.exp (12 * C * R ^ 2) := by
          rw [hδdef]; field_simp
      _ = W * ((m : ℝ) / ‖v.val.val‖ ^ 2) := by rw [hWdef]; ring
      _ = W * ((xiDivisor v.val.val : ℝ) / ‖v.val.val‖ ^ 2) := by
          rw [show ((m : ℝ)) = ((xiDivisor v.val.val : ℤ) : ℝ) from by exact_mod_cast hmcast]
  · intro v
    apply Continuous.continuousOn
    unfold xiFactor
    fun_prop

/-- The complementary product is entire. -/
private lemma xiProduct_rest_differentiable (u₀ : XiZeros) :
    Differentiable ℂ (fun s => ∏' v : ({u₀}ᶜ : Set XiZeros), xiFactor v.val s) := by
  intro z
  have hM := xiFactor_multipliableLocallyUniformlyOn_subtype ({u₀}ᶜ : Set XiZeros)
  refine ((hM.hasProdLocallyUniformlyOn.differentiableOn
    ?_ isOpen_univ z (Set.mem_univ z)).differentiableAt
    (isOpen_univ.mem_nhds (Set.mem_univ z)))
  filter_upwards with F
  simpa [Finset.prod_fn] using
    DifferentiableOn.finset_prod
      (fun v _ => (xiFactor_differentiable v.val).differentiableOn)

/-- ξ is not locally identically zero anywhere (identity theorem against ξ(0) = ½). -/
private lemma xi_analyticOrderAt_ne_top (z : ℂ) : analyticOrderAt xi z ≠ ⊤ := by
  intro htop
  have hev : xi =ᶠ[nhds z] 0 := analyticOrderAt_eq_top.mp htop
  have hall : Set.EqOn xi 0 Set.univ :=
    AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (fun w _ => xi_differentiable.analyticAt w) isPreconnected_univ
      (Set.mem_univ z) hev
  have h0 := hall (Set.mem_univ (0 : ℂ))
  rw [xi_zero] at h0
  norm_num at h0

/-- **ξ's local factorization at each zero**: `ξ =ᶠ (s−u₀)^m • A` with `A` analytic
and nonvanishing at `u₀`, where `m = xiDivisor u₀` — the divisor IS the local order. -/
private lemma xi_locally_eq_pow_smul (u₀ : XiZeros) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A u₀.val ∧ A u₀.val ≠ 0 ∧
      ∀ᶠ s in nhds u₀.val, xi s = (s - u₀.val) ^ (xiDivisor u₀.val).toNat • A s := by
  have hA : AnalyticAt ℂ xi u₀.val := xi_differentiable.analyticAt u₀.val
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (xi_analyticOrderAt_ne_top u₀.val)
  have hmeroU : MeromorphicOn xi (Set.univ : Set ℂ) :=
    fun w _ => (xi_differentiable.analyticAt w).meromorphicAt
  have hdiv : xiDivisor u₀.val = (n : ℤ) := by
    rw [xiDivisor, MeromorphicOn.divisor_apply hmeroU (Set.mem_univ _),
      hA.meromorphicOrderAt_eq, ← hn]
    rfl
  have htn : (xiDivisor u₀.val).toNat = n := by rw [hdiv]; exact Int.toNat_natCast n
  obtain ⟨g, hg, hg0, hev⟩ := (hA.analyticOrderAt_eq_natCast).mp hn.symm
  exact ⟨g, hg, hg0, by rw [htn]; exact hev⟩

/-- **The product's global factorization at each zero, unit exhibited**:
`P(s) = (s−u₀)^m · [unit(s)^m · rest(s)]` for every `s`. -/
private lemma xiProduct_eq_pow_mul (u₀ : XiZeros) (s : ℂ) :
    xiProduct s = (s - u₀.val) ^ (xiDivisor u₀.val).toNat
      * (((-1 / u₀.val) * Complex.exp (s / u₀.val)) ^ (xiDivisor u₀.val).toNat
        * ∏' v : ({u₀}ᶜ : Set XiZeros), xiFactor v.val s) := by
  rw [xiProduct_split u₀ s, xiFactor_eq_pow_mul_unit u₀ s]
  ring

/-- The product's unit bracket is analytic at the zero. -/
private lemma xiProduct_unit_analyticAt (u₀ : XiZeros) :
    AnalyticAt ℂ (fun s => ((-1 / u₀.val) * Complex.exp (s / u₀.val))
        ^ (xiDivisor u₀.val).toNat
      * ∏' v : ({u₀}ᶜ : Set XiZeros), xiFactor v.val s) u₀.val := by
  apply AnalyticAt.mul
  · apply Differentiable.analyticAt
    fun_prop
  · exact (xiProduct_rest_differentiable u₀).analyticAt u₀.val

/-- The product's unit bracket does not vanish at the zero. -/
private lemma xiProduct_unit_ne_zero (u₀ : XiZeros) :
    ((-1 / u₀.val) * Complex.exp (u₀.val / u₀.val)) ^ (xiDivisor u₀.val).toNat
      * (∏' v : ({u₀}ᶜ : Set XiZeros), xiFactor v.val u₀.val) ≠ 0 := by
  apply mul_ne_zero
  · apply pow_ne_zero
    apply mul_ne_zero
    · have := xiZero_ne_zero u₀
      simp [this]
    · exact Complex.exp_ne_zero _
  · exact xiProduct_rest_ne_zero u₀

/-- The zero set of ξ is countable (a countable union of the finite ball slices). -/
private lemma xiZeroSet_countable : {z : ℂ | xi z = 0}.Countable := by
  have h : {z : ℂ | xi z = 0} = ⋃ n : ℕ, Subtype.val '' {u : XiZeros | ‖u.val‖ ≤ n} := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_image]
    constructor
    · intro hz
      obtain ⟨n, hn⟩ := exists_nat_ge ‖z‖
      exact ⟨n, ⟨z, hz⟩, hn, rfl⟩
    · rintro ⟨n, u, _, rfl⟩
      exact u.property
  rw [h]
  exact Set.countable_iUnion fun n => ((xiZeros_finite_norm_le n).image _).countable

/-- `h = logDeriv ξ − logDeriv P` is born meromorphic. -/
private lemma logDeriv_sub_meromorphicOn :
    MeromorphicOn (logDeriv xi - logDeriv xiProduct) Set.univ := by
  have h1 : MeromorphicOn xi Set.univ :=
    fun z _ => (xi_differentiable.analyticAt z).meromorphicAt
  have h2 : MeromorphicOn xiProduct Set.univ :=
    fun z _ => (xiProduct_differentiable.analyticAt z).meromorphicAt
  exact h1.logDeriv.sub h2.logDeriv

/-- Off the zero set, `h` is analytic. -/
private lemma logDeriv_sub_analyticAt {s : ℂ} (hs : xi s ≠ 0) :
    AnalyticAt ℂ (logDeriv xi - logDeriv xiProduct) s := by
  have hP := xiProduct_ne_zero hs
  have h1 : AnalyticAt ℂ (logDeriv xi) s :=
    ((xi_differentiable.analyticAt s).deriv).div (xi_differentiable.analyticAt s) hs
  have h2 : AnalyticAt ℂ (logDeriv xiProduct) s :=
    ((xiProduct_differentiable.analyticAt s).deriv).div
      (xiProduct_differentiable.analyticAt s) hP
  exact h1.sub h2

/-- The shifted-power log-derivative: `logDeriv ((·−a)^m) s = m/(s−a)` for `s ≠ a`. -/
private lemma logDeriv_pow_sub {a s : ℂ} (m : ℕ) (hs : s ≠ a) :
    logDeriv (fun z => (z - a) ^ m) s = m / (s - a) := by
  have hcomp : (fun z : ℂ => (z - a) ^ m) = (· ^ m) ∘ (· - a) := rfl
  rw [hcomp, logDeriv_comp (by fun_prop) (by fun_prop), logDeriv_pow]
  have hd : deriv (· - a) s = 1 := by
    simpa using deriv_sub_const (f := fun z : ℂ => z) (c := a)
  rw [hd, mul_one]

/-- **The pole cancellation**: at every zero, `h` has nonnegative order — the
`m/(s−u₀)` poles of the two log-derivatives cancel through the matching
factorizations. -/
private lemma logDeriv_sub_orderAt_nonneg (u₀ : XiZeros) :
    0 ≤ meromorphicOrderAt (logDeriv xi - logDeriv xiProduct) u₀.val := by
  classical
  obtain ⟨A, hA, hA0, hAev⟩ := xi_locally_eq_pow_smul u₀
  set m : ℕ := (xiDivisor u₀.val).toNat with hm
  set G : ℂ → ℂ := fun s => ((-1 / u₀.val) * Complex.exp (s / u₀.val)) ^ m
      * ∏' v : ({u₀}ᶜ : Set XiZeros), xiFactor v.val s with hGdef
  have hGan : AnalyticAt ℂ G u₀.val := xiProduct_unit_analyticAt u₀
  have hG0 : G u₀.val ≠ 0 := xiProduct_unit_ne_zero u₀
  have hPfun : xiProduct = fun s => (s - u₀.val) ^ m * G s :=
    funext fun s => xiProduct_eq_pow_mul u₀ s
  have hGdiff : Differentiable ℂ G := by
    rw [hGdef]
    exact (Differentiable.pow (by fun_prop) m).mul (xiProduct_rest_differentiable u₀)
  have hAev0 : ∀ᶠ s in nhds u₀.val, A s ≠ 0 := hA.continuousAt.eventually_ne hA0
  have hGev0 : ∀ᶠ s in nhds u₀.val, G s ≠ 0 := hGan.continuousAt.eventually_ne hG0
  -- the identity h = logDeriv A − logDeriv G on a punctured neighborhood
  have hkey : (logDeriv xi - logDeriv xiProduct)
      =ᶠ[nhdsWithin u₀.val {u₀.val}ᶜ] (logDeriv A - logDeriv G) := by
    have hAloc : ∀ᶠ s in nhds u₀.val,
        xi =ᶠ[nhds s] fun z => (z - u₀.val) ^ m • A z := hAev.eventually_nhds
    filter_upwards [nhdsWithin_le_nhds hAloc, nhdsWithin_le_nhds hAev0,
      nhdsWithin_le_nhds hGev0, nhdsWithin_le_nhds hA.eventually_analyticAt,
      self_mem_nhdsWithin] with s hxi hAs hGs hAan hne
    have hsne : s ≠ u₀.val := hne
    have hpow_ne : (s - u₀.val) ^ m ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hsne)
    -- ξ side
    have hld_xi : logDeriv xi s = m / (s - u₀.val) + logDeriv A s := by
      have h1 : logDeriv xi s = logDeriv (fun z => (z - u₀.val) ^ m • A z) s := by
        unfold logDeriv
        rw [Pi.div_apply, Pi.div_apply, hxi.deriv_eq, hxi.self_of_nhds]
      rw [h1]
      have hsmul : (fun z => (z - u₀.val) ^ m • A z)
          = fun z => (z - u₀.val) ^ m * A z := by
        funext z; rw [smul_eq_mul]
      rw [hsmul, logDeriv_mul s hpow_ne hAs (by fun_prop) hAan.differentiableAt,
        logDeriv_pow_sub m hsne]
    -- P side
    have hld_P : logDeriv xiProduct s = m / (s - u₀.val) + logDeriv G s := by
      rw [hPfun, logDeriv_mul (f := fun z => (z - u₀.val) ^ m) (g := G) s hpow_ne hGs
        (by fun_prop) (hGdiff s), logDeriv_pow_sub m hsne]
    simp only [Pi.sub_apply]
    rw [hld_xi, hld_P]
    ring
  rw [meromorphicOrderAt_congr hkey]
  have han : AnalyticAt ℂ (logDeriv A - logDeriv G) u₀.val := by
    have h1 : AnalyticAt ℂ (logDeriv A) u₀.val := (hA.deriv).div hA hA0
    have h2 : AnalyticAt ℂ (logDeriv G) u₀.val := (hGan.deriv).div hGan hG0
    exact h1.sub h2
  exact han.meromorphicOrderAt_nonneg

/-- `h` has nonnegative order at every point of ℂ. -/
private lemma logDeriv_sub_orderAt_nonneg_all (z : ℂ) :
    0 ≤ meromorphicOrderAt (logDeriv xi - logDeriv xiProduct) z := by
  by_cases hz : xi z = 0
  · exact logDeriv_sub_orderAt_nonneg ⟨z, hz⟩
  · exact (logDeriv_sub_analyticAt hz).meromorphicOrderAt_nonneg

/-- **The entire extension of `logDeriv ξ − logDeriv P`** — the normal-form
representative of the born-meromorphic difference. -/
private noncomputable def logDerivDiff : ℂ → ℂ :=
  toMeromorphicNFOn (logDeriv xi - logDeriv xiProduct) Set.univ

/-- The extension is entire (nonnegative divisor ⟺ analytic, on the NF representative). -/
private lemma logDerivDiff_analyticOnNhd : AnalyticOnNhd ℂ logDerivDiff Set.univ := by
  unfold logDerivDiff
  have hNF : MeromorphicNFOn
      (toMeromorphicNFOn (logDeriv xi - logDeriv xiProduct) Set.univ) Set.univ :=
    meromorphicNFOn_toMeromorphicNFOn _ _
  rw [← hNF.divisor_nonneg_iff_analyticOnNhd,
    MeromorphicOn.divisor_of_toMeromorphicNFOn logDeriv_sub_meromorphicOn]
  intro z
  simp only [Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply,
    MeromorphicOn.divisor_apply logDeriv_sub_meromorphicOn (Set.mem_univ z)]
  exact WithTop.untop₀_nonneg.mpr (logDeriv_sub_orderAt_nonneg_all z)

/-- Off the zero set, the extension IS the difference of the log-derivatives. -/
private lemma logDerivDiff_eq_off_zeros {s : ℂ} (hs : xi s ≠ 0) :
    logDerivDiff s = logDeriv xi s - logDeriv xiProduct s := by
  have han := logDeriv_sub_analyticAt hs
  have h1 := toMeromorphicNFOn_eq_toMeromorphicNFAt_on_nhds
    logDeriv_sub_meromorphicOn (Set.mem_univ s)
  have h2 : toMeromorphicNFAt (logDeriv xi - logDeriv xiProduct) s
      = (logDeriv xi - logDeriv xiProduct) :=
    toMeromorphicNFAt_eq_self.2 han.meromorphicNFAt
  have h3 : logDerivDiff s = toMeromorphicNFAt (logDeriv xi - logDeriv xiProduct) s s := by
    have := h1.self_of_nhds
    exact this
  rw [h3, h2]
  rfl

/-- The log-derivative of `e^{Bz}` is `B`. -/
private lemma logDeriv_exp_mul (B s : ℂ) : logDeriv (fun z => Complex.exp (B * z)) s = B := by
  have h : (fun z : ℂ => Complex.exp (B * z)) = Complex.exp ∘ (fun z => B * z) := rfl
  rw [h, logDeriv_comp (by fun_prop) (by fun_prop)]
  have h1 : logDeriv Complex.exp (B * s) = 1 := by
    rw [logDeriv_apply, Complex.deriv_exp, div_self (Complex.exp_ne_zero _)]
  have h2 : deriv (fun z : ℂ => B * z) s = B := by
    simpa using ((hasDerivAt_id s).const_mul B).deriv
  rw [h1, h2, one_mul]

/-- **S4 given constancy — the assembly.** If the entire extension of
`logDeriv ξ − logDeriv P` is constant, the Hadamard factorization follows:
`logDeriv_eqOn_iff` on the zero-free set hands proportionality, and the identity
theorem extends it to all of ℂ. -/
private lemma xi_eq_exp_mul_xiProduct_of_const
    (hconst : ∃ B : ℂ, ∀ s : ℂ, logDerivDiff s = B) :
    ∃ A B : ℂ, ∀ s : ℂ, xi s = Complex.exp (A + B * s) * xiProduct s := by
  classical
  obtain ⟨B, hB⟩ := hconst
  set U : Set ℂ := {s : ℂ | xi s ≠ 0} with hUdef
  have hUopen : IsOpen U := by
    rw [hUdef]
    exact xi_differentiable.continuous.isOpen_preimage _ isOpen_ne
  have hUconn : IsPreconnected U := by
    have h1 : U = {z : ℂ | xi z = 0}ᶜ := by
      rw [hUdef]; ext z; simp
    rw [h1]
    have hpath := xiZeroSet_countable.isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)
    exact hpath.isConnected.isPreconnected
  set g : ℂ → ℂ := fun s => Complex.exp (B * s) * xiProduct s with hgdef
  have hgd : Differentiable ℂ g := by
    rw [hgdef]
    exact (Differentiable.mul (by fun_prop) xiProduct_differentiable)
  have hfn : ∀ s ∈ U, xi s ≠ 0 := fun s hs => hs
  have hgn : ∀ s ∈ U, g s ≠ 0 := fun s hs =>
    mul_ne_zero (Complex.exp_ne_zero _) (xiProduct_ne_zero hs)
  have heq : Set.EqOn (logDeriv xi) (logDeriv g) U := by
    intro s hs
    have h1 : logDeriv g s = B + logDeriv xiProduct s := by
      rw [hgdef,
        logDeriv_mul (f := fun z => Complex.exp (B * z)) (g := xiProduct) s
          (Complex.exp_ne_zero _) (xiProduct_ne_zero hs)
          (by fun_prop) (xiProduct_differentiable s),
        logDeriv_exp_mul]
    have h2 : logDeriv xi s = logDerivDiff s + logDeriv xiProduct s := by
      rw [logDerivDiff_eq_off_zeros hs]; ring
    rw [h2, hB s, h1]
  have hiff := logDeriv_eqOn_iff
    (xi_differentiable.differentiableOn) (hgd.differentiableOn) hUopen hUconn hgn hfn
  obtain ⟨c, hc0, hcg⟩ := hiff.mp heq
  -- 2 is off the zero set (nontrivial zeros live in the open strip)
  have hU2 : (2 : ℂ) ∈ U := by
    rw [hUdef]
    simp only [Set.mem_setOf_eq, Ne, xi_zero_iff]
    rintro ⟨-, -, h3⟩
    norm_num at h3
  have hev : xi =ᶠ[nhds 2] (fun s => c * g s) := by
    filter_upwards [hUopen.mem_nhds hU2] with s hs
    simpa [smul_eq_mul] using hcg hs
  have hxian : AnalyticOnNhd ℂ xi Set.univ := fun z _ => xi_differentiable.analyticAt z
  have hcgan : AnalyticOnNhd ℂ (fun s => c * g s) Set.univ := fun z _ =>
    Differentiable.analyticAt (hgd.const_mul c) z
  have hall : Set.EqOn xi (fun s => c * g s) Set.univ :=
    hxian.eqOn_of_preconnected_of_eventuallyEq hcgan isPreconnected_univ
      (Set.mem_univ 2) hev
  refine ⟨Complex.log c, B, fun s => ?_⟩
  have hs := hall (Set.mem_univ s)
  rw [hs, hgdef]
  rw [Complex.exp_add, Complex.exp_log hc0]
  ring

/-- ξ's meromorphic order at a zero is its divisor. -/
private lemma xi_meromorphicOrderAt (u₀ : XiZeros) :
    meromorphicOrderAt xi u₀.val = ((xiDivisor u₀.val).toNat : ℤ) := by
  have hA : AnalyticAt ℂ xi u₀.val := xi_differentiable.analyticAt u₀.val
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (xi_analyticOrderAt_ne_top u₀.val)
  have hmeroU : MeromorphicOn xi (Set.univ : Set ℂ) :=
    fun w _ => (xi_differentiable.analyticAt w).meromorphicAt
  have hdiv : xiDivisor u₀.val = (n : ℤ) := by
    rw [xiDivisor, MeromorphicOn.divisor_apply hmeroU (Set.mem_univ _),
      hA.meromorphicOrderAt_eq, ← hn]
    rfl
  rw [hA.meromorphicOrderAt_eq, ← hn, hdiv]
  rfl

/-- The shifted power has meromorphic order `m` at its base point. -/
private lemma meromorphicOrderAt_pow_sub (a : ℂ) (m : ℕ) :
    meromorphicOrderAt (fun z : ℂ => (z - a) ^ m) a = (m : ℤ) := by
  have hA : AnalyticAt ℂ (fun z : ℂ => (z - a) ^ m) a := by fun_prop
  rw [hA.meromorphicOrderAt_eq]
  have h : analyticOrderAt (fun z : ℂ => (z - a) ^ m) a = (m : ℕ∞) := by
    rw [hA.analyticOrderAt_eq_natCast]
    exact ⟨fun _ => 1, analyticAt_const, one_ne_zero, by
      filter_upwards with z
      simp⟩
  rw [h]
  rfl

/-- The product's meromorphic order at each zero is the divisor. -/
private lemma xiProduct_meromorphicOrderAt (u₀ : XiZeros) :
    meromorphicOrderAt xiProduct u₀.val = ((xiDivisor u₀.val).toNat : ℤ) := by
  set m : ℕ := (xiDivisor u₀.val).toNat with hm
  set G : ℂ → ℂ := fun s => ((-1 / u₀.val) * Complex.exp (s / u₀.val)) ^ m
      * ∏' v : ({u₀}ᶜ : Set XiZeros), xiFactor v.val s with hGdef
  have hGan : AnalyticAt ℂ G u₀.val := xiProduct_unit_analyticAt u₀
  have hG0 : G u₀.val ≠ 0 := xiProduct_unit_ne_zero u₀
  have hPfun : xiProduct = fun s => (s - u₀.val) ^ m * G s :=
    funext fun s => xiProduct_eq_pow_mul u₀ s
  rw [hPfun]
  have hbridge : (fun s => (s - u₀.val) ^ m * G s)
      = (fun z : ℂ => (z - u₀.val) ^ m) * G := rfl
  rw [hbridge,
    meromorphicOrderAt_mul
      (by fun_prop : AnalyticAt ℂ (fun z : ℂ => (z - u₀.val) ^ m) u₀.val).meromorphicAt
      hGan.meromorphicAt,
    meromorphicOrderAt_pow_sub]
  have hGord : meromorphicOrderAt G u₀.val = 0 := by
    rw [hGan.meromorphicOrderAt_eq]
    have h0 : analyticOrderAt G u₀.val = 0 := by
      rw [analyticOrderAt_eq_zero]
      exact Or.inr hG0
    rw [h0]
    rfl
  rw [hGord, add_zero]

/-- The quotient ξ/P has meromorphic order ZERO at every point. -/
private lemma xi_div_xiProduct_orderAt (z : ℂ) :
    meromorphicOrderAt (fun s => xi s / xiProduct s) z = 0 := by
  have hxA : AnalyticAt ℂ xi z := xi_differentiable.analyticAt z
  have hPA : AnalyticAt ℂ xiProduct z := xiProduct_differentiable.analyticAt z
  have hdiv : (fun s => xi s / xiProduct s) = fun s => xi s * (xiProduct s)⁻¹ := by
    funext s; rw [div_eq_mul_inv]
  have hbridge : (fun s => xi s * (xiProduct s)⁻¹) = xi * xiProduct⁻¹ := rfl
  rw [hdiv, hbridge, meromorphicOrderAt_mul hxA.meromorphicAt hPA.meromorphicAt.inv,
    meromorphicOrderAt_inv]
  by_cases hz : xi z = 0
  · rw [xi_meromorphicOrderAt ⟨z, hz⟩, xiProduct_meromorphicOrderAt ⟨z, hz⟩]
    simp
  · have h1 : meromorphicOrderAt xi z = 0 := by
      rw [hxA.meromorphicOrderAt_eq]
      have : analyticOrderAt xi z = 0 := by
        rw [analyticOrderAt_eq_zero]; exact Or.inr hz
      rw [this]; rfl
    have h2 : meromorphicOrderAt xiProduct z = 0 := by
      rw [hPA.meromorphicOrderAt_eq]
      have : analyticOrderAt xiProduct z = 0 := by
        rw [analyticOrderAt_eq_zero]
        exact Or.inr (xiProduct_ne_zero hz)
      rw [this]; rfl
    rw [h1, h2]
    simp

/-- The raw quotient is meromorphic. -/
private lemma xi_div_xiProduct_meromorphicOn :
    MeromorphicOn (fun s => xi s / xiProduct s) Set.univ := by
  have h1 : MeromorphicOn xi Set.univ :=
    fun z _ => (xi_differentiable.analyticAt z).meromorphicAt
  have h2 : MeromorphicOn xiProduct Set.univ :=
    fun z _ => (xiProduct_differentiable.analyticAt z).meromorphicAt
  exact h1.div h2

/-- **The Hadamard quotient** — the entire, nowhere-vanishing normal-form
representative of ξ/P. -/
private noncomputable def xiQuotient : ℂ → ℂ :=
  toMeromorphicNFOn (fun s => xi s / xiProduct s) Set.univ

/-- The quotient's order is zero everywhere (transported through the NF agreement). -/
private lemma xiQuotient_orderAt (z : ℂ) : meromorphicOrderAt xiQuotient z = 0 := by
  have hagree := xi_div_xiProduct_meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE
    (Set.mem_univ z)
  rw [show xiQuotient = toMeromorphicNFOn (fun s => xi s / xiProduct s) Set.univ from rfl,
    meromorphicOrderAt_congr hagree]
  exact xi_div_xiProduct_orderAt z

/-- The quotient is entire. -/
private lemma xiQuotient_analyticAt (z : ℂ) : AnalyticAt ℂ xiQuotient z := by
  have hNF : MeromorphicNFOn xiQuotient Set.univ := meromorphicNFOn_toMeromorphicNFOn _ _
  have := (hNF (Set.mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt
  exact this.mp (by rw [xiQuotient_orderAt])

/-- The quotient never vanishes. -/
private lemma xiQuotient_ne_zero (z : ℂ) : xiQuotient z ≠ 0 := by
  have hNF : MeromorphicNFOn xiQuotient Set.univ := meromorphicNFOn_toMeromorphicNFOn _ _
  exact ((hNF (Set.mem_univ z)).meromorphicOrderAt_eq_zero_iff).mp (xiQuotient_orderAt z)

/-- Off the zero set, the quotient IS ξ/P. -/
private lemma xiQuotient_eq_off_zeros {s : ℂ} (hs : xi s ≠ 0) :
    xiQuotient s = xi s / xiProduct s := by
  have han : AnalyticAt ℂ (fun z => xi z / xiProduct z) s := by
    exact (xi_differentiable.analyticAt s).div
      (xiProduct_differentiable.analyticAt s) (xiProduct_ne_zero hs)
  have h1 := toMeromorphicNFOn_eq_toMeromorphicNFAt_on_nhds
    xi_div_xiProduct_meromorphicOn (Set.mem_univ s)
  have h2 : toMeromorphicNFAt (fun z => xi z / xiProduct z) s
      = (fun z => xi z / xiProduct z) :=
    toMeromorphicNFAt_eq_self.2 han.meromorphicNFAt
  have h3 : xiQuotient s = toMeromorphicNFAt (fun z => xi z / xiProduct z) s s :=
    h1.self_of_nhds
  rw [h3, h2]

/-- `2` is not a zero of ξ (nontrivial zeros live in the open strip). -/
private lemma xi_two_ne_zero : xi 2 ≠ 0 := by
  rw [Ne, xi_zero_iff]
  rintro ⟨-, -, h3⟩
  norm_num at h3

/-- **(d2) — the wire**: the log-derivative of the Hadamard quotient IS the entire
extension of `logDeriv ξ − logDeriv P` (identity theorem from the zero-free set). -/
private lemma logDeriv_xiQuotient_eq : logDeriv xiQuotient = logDerivDiff := by
  have hUopen : IsOpen {s : ℂ | xi s ≠ 0} :=
    xi_differentiable.continuous.isOpen_preimage _ isOpen_ne
  have hlQ : AnalyticOnNhd ℂ (logDeriv xiQuotient) Set.univ := fun z _ =>
    ((xiQuotient_analyticAt z).deriv).div (xiQuotient_analyticAt z) (xiQuotient_ne_zero z)
  have hev : logDeriv xiQuotient =ᶠ[nhds 2] logDerivDiff := by
    filter_upwards [hUopen.mem_nhds xi_two_ne_zero] with s hs
    have hPne := xiProduct_ne_zero hs
    have hevQ : xiQuotient =ᶠ[nhds s] fun z => xi z / xiProduct z := by
      filter_upwards [hUopen.mem_nhds hs] with z hz
      exact xiQuotient_eq_off_zeros hz
    have h1 : logDeriv xiQuotient s = logDeriv (fun z => xi z / xiProduct z) s := by
      unfold logDeriv
      rw [Pi.div_apply, Pi.div_apply, hevQ.deriv_eq, hevQ.self_of_nhds]
    rw [h1,
      logDeriv_div (f := xi) (g := xiProduct) s hs hPne
        (xi_differentiable s) (xiProduct_differentiable s),
      logDerivDiff_eq_off_zeros hs]
  have hall := hlQ.eqOn_of_preconnected_of_eventuallyEq logDerivDiff_analyticOnNhd
    isPreconnected_univ (Set.mem_univ 2) hev
  funext s
  exact hall (Set.mem_univ s)

open Metric

/-- Elementary: `e^{−2x} ≤ 1 − x` on `[0, ½]` — from `(1−x)(1+2x) = 1+x−2x² ≥ 1`. -/
private lemma exp_neg_two_mul_le_one_sub {x : ℝ} (h0 : 0 ≤ x) (h2 : x ≤ 1/2) :
    Real.exp (-(2*x)) ≤ 1 - x := by
  have he : 1 + 2*x ≤ Real.exp (2*x) := by
    have := Real.add_one_le_exp (2*x)
    linarith
  have h1 : 1 ≤ (1 - x) * Real.exp (2*x) := by
    calc (1:ℝ) ≤ (1 - x) * (1 + 2*x) := by nlinarith
      _ ≤ (1 - x) * Real.exp (2*x) := by
          apply mul_le_mul_of_nonneg_left he (by linarith)
  have hepos : (0:ℝ) < Real.exp (2*x) := Real.exp_pos _
  rw [Real.exp_neg]
  rw [inv_le_iff_one_le_mul₀ hepos]
  linarith [h1]

/-- Far-factor root bound: for `‖z‖ ≤ 1/3`, `‖(1−z)e^z‖ ≥ e^{−6‖z‖²}`. -/
private lemma norm_E1_ge {z : ℂ} (hz : ‖z‖ ≤ 1/3) :
    Real.exp (-(6 * ‖z‖^2)) ≤ ‖(1 - z) * Complex.exp z‖ := by
  have h1 : ‖(1 - z) * Complex.exp z - 1‖ ≤ 3 * ‖z‖^2 :=
    norm_E1_sub_one_le (by linarith)
  have h2 : 1 - 3*‖z‖^2 ≤ ‖(1 - z) * Complex.exp z‖ := by
    have h3 : ‖(1:ℂ)‖ - ‖(1 - z) * Complex.exp z‖ ≤ ‖(1:ℂ) - (1 - z) * Complex.exp z‖ :=
      norm_sub_norm_le _ _
    rw [norm_one] at h3
    have h4 : ‖(1:ℂ) - (1 - z) * Complex.exp z‖ = ‖(1 - z) * Complex.exp z - 1‖ :=
      norm_sub_rev _ _
    linarith [h4 ▸ h3]
  have h5 : Real.exp (-(2 * (3*‖z‖^2))) ≤ 1 - 3*‖z‖^2 := by
    apply exp_neg_two_mul_le_one_sub (by positivity)
    nlinarith [norm_nonneg z]
  calc Real.exp (-(6*‖z‖^2)) = Real.exp (-(2*(3*‖z‖^2))) := by ring_nf
    _ ≤ 1 - 3*‖z‖^2 := h5
    _ ≤ ‖(1 - z) * Complex.exp z‖ := h2

/-- **The far-factor lower bound**: `‖xiFactor v s‖ ≥ e^{−6m‖s/v‖²}` when
`‖s/v‖ ≤ 1/3`. -/
private lemma norm_xiFactor_ge (v : XiZeros) (s : ℂ) (h : ‖s / (v.val : ℂ)‖ ≤ 1/3) :
    Real.exp (-(6 * ((xiDivisor v.val).toNat : ℝ) * ‖s / (v.val : ℂ)‖^2))
      ≤ ‖xiFactor v s‖ := by
  rw [xiFactor, norm_pow]
  have h1 := norm_E1_ge h
  calc Real.exp (-(6 * ((xiDivisor v.val).toNat : ℝ) * ‖s / (v.val : ℂ)‖^2))
      = (Real.exp (-(6 * ‖s / (v.val : ℂ)‖^2))) ^ (xiDivisor v.val).toNat := by
        rw [← Real.exp_nat_mul]
        ring_nf
    _ ≤ ‖(1 - s / (v.val : ℂ)) * Complex.exp (s / (v.val : ℂ))‖
          ^ (xiDivisor v.val).toNat := by
        apply pow_le_pow_left₀ (Real.exp_pos _).le h1

/-- The exact telescope: `a(n) = (2n+4)·2⁻ⁿ` has `a(n) − a(n+1) = (n+1)·2⁻ⁿ`. -/
private lemma tail_geom_sum_eq (n₀ : ℕ) : ∀ N : ℕ, n₀ ≤ N →
    ∑ n ∈ Finset.Icc n₀ N, ((n : ℝ) + 1) * (1/2)^n
      = (2*(n₀:ℝ) + 4) * (1/2)^n₀ - (2*(N:ℝ) + 6) * (1/2)^(N+1) := by
  refine Nat.le_induction ?_ ?_
  · rw [Finset.Icc_self, Finset.sum_singleton, pow_succ]
    ring
  · intro N hN ih
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    rw [pow_succ, pow_succ]
    ring

/-- The tail of the bucket series is controlled by its first term's budget. -/
private lemma tail_geom_sum_le (n₀ N : ℕ) :
    ∑ n ∈ Finset.Icc n₀ N, ((n : ℝ) + 1) * (1/2)^n
      ≤ (2*(n₀:ℝ) + 4) * (1/2)^n₀ := by
  by_cases h : n₀ ≤ N
  · rw [tail_geom_sum_eq n₀ N h]
    have hpos : (0:ℝ) ≤ (2*(N:ℝ) + 6) * (1/2)^(N+1) := by positivity
    linarith
  · push_neg at h
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    positivity

/-- **The far-tail sum bound (Stage A2)**: the divisor-weighted inverse-square sum
over zeros beyond radius `3r` decays like `log r / r` — the dyadic-shell bucket
comparison with the telescoped tail. -/
private lemma xiZeros_tail_sum_le :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ r : ℝ, 2 ≤ r → ∀ F : Finset XiZeros,
      (∀ v ∈ F, 3*r < ‖v.val‖) →
      ∑ v ∈ F, (xiDivisor v.val : ℝ) / ‖v.val‖ ^ 2 ≤ C₃ * Real.log r / r := by
  classical
  obtain ⟨C, hCpos, hCount⟩ := xi_zeroCount
  obtain ⟨r₀, hr₀pos, hr₀⟩ := exists_xi_zeroFree_ball
  have hnorm_ge : ∀ u : XiZeros, r₀ ≤ ‖u.val‖ := by
    intro u
    by_contra h
    push_neg at h
    exact hr₀ u.val h u.property
  set B : ℝ := 1 + 1 / r₀ ^ 2 with hBdef
  have hB1 : (1 : ℝ) ≤ B := by
    have : (0 : ℝ) ≤ 1 / r₀ ^ 2 := by positivity
    rw [hBdef]; linarith
  have hBpos : (0 : ℝ) < B := lt_of_lt_of_le one_pos hB1
  have hlog2pos : (0:ℝ) < Real.log 2 := Real.log_pos one_lt_two
  set σf : XiZeros → ℕ := fun u => Nat.log 2 ⌊‖u.val‖⌋₊ with hσdef
  have hpoint : ∀ u : XiZeros, 1 / ‖u.val‖ ^ 2 ≤ B * (1/4 : ℝ) ^ σf u := by
    intro u
    rcases Nat.eq_zero_or_pos (σf u) with h0 | h1
    · rw [h0, pow_zero, mul_one]
      calc 1 / ‖u.val‖ ^ 2 ≤ 1 / r₀ ^ 2 := by
            apply one_div_le_one_div_of_le (by positivity)
            exact pow_le_pow_left₀ hr₀pos.le (hnorm_ge u) 2
        _ ≤ B := by rw [hBdef]; linarith
    · have h1' : 0 < Nat.log 2 ⌊‖u.val‖⌋₊ := h1
      have hfl_ne : ⌊‖u.val‖⌋₊ ≠ 0 := by
        intro hfl
        rw [hfl, Nat.log_zero_right] at h1'
        exact absurd h1' (lt_irrefl 0)
      have h2σ : (2 : ℝ) ^ σf u ≤ ‖u.val‖ := by
        have hnat : (2 : ℕ) ^ Nat.log 2 ⌊‖u.val‖⌋₊ ≤ ⌊‖u.val‖⌋₊ :=
          Nat.pow_log_le_self 2 hfl_ne
        calc (2 : ℝ) ^ σf u = ((2 ^ Nat.log 2 ⌊‖u.val‖⌋₊ : ℕ) : ℝ) := by push_cast; rfl
          _ ≤ (⌊‖u.val‖⌋₊ : ℝ) := by exact_mod_cast hnat
          _ ≤ ‖u.val‖ := Nat.floor_le (norm_nonneg _)
      have h4σ : (4 : ℝ) ^ σf u ≤ ‖u.val‖ ^ 2 := by
        calc (4 : ℝ) ^ σf u = ((2 : ℝ) ^ σf u) ^ 2 := by
              rw [← pow_mul, mul_comm (σf u) 2, pow_mul]; norm_num
          _ ≤ ‖u.val‖ ^ 2 := pow_le_pow_left₀ (by positivity) h2σ 2
      calc 1 / ‖u.val‖ ^ 2 ≤ 1 / (4 : ℝ) ^ σf u :=
            one_div_le_one_div_of_le (by positivity) h4σ
        _ = (1/4 : ℝ) ^ σf u := by rw [one_div_pow]
        _ ≤ B * (1/4 : ℝ) ^ σf u := le_mul_of_one_le_left (by positivity) hB1
  have hbucket : ∀ u : XiZeros, ‖u.val‖ ≤ (2 : ℝ) ^ (σf u + 1) := by
    intro u
    have h1 : ‖u.val‖ < ⌊‖u.val‖⌋₊ + 1 := Nat.lt_floor_add_one _
    have h2 : ⌊‖u.val‖⌋₊ + 1 ≤ 2 ^ (Nat.log 2 ⌊‖u.val‖⌋₊ + 1) := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊‖u.val‖⌋₊
      omega
    calc ‖u.val‖ ≤ ((⌊‖u.val‖⌋₊ + 1 : ℕ) : ℝ) := by push_cast; linarith
      _ ≤ ((2 ^ (Nat.log 2 ⌊‖u.val‖⌋₊ + 1) : ℕ) : ℝ) := by exact_mod_cast h2
      _ = (2 : ℝ) ^ (σf u + 1) := by push_cast; rfl
  refine ⟨40 * B * C * Real.log 2, by positivity, ?_⟩
  intro r hr F hF
  have hrpos : (0:ℝ) < r := by linarith
  have hlogr : (0:ℝ) < Real.log r := Real.log_pos (by linarith)
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · rw [Finset.sum_empty]
    positivity
  set n₀ : ℕ := Nat.log 2 ⌊3*r⌋₊ with hn₀def
  -- every far zero lands in a bucket ≥ n₀
  have hfar_bucket : ∀ u ∈ F, n₀ ≤ σf u := by
    intro u hu
    apply Nat.log_mono_right
    apply Nat.floor_mono
    linarith [hF u hu]
  -- 2^n₀ > r  (so (1/2)^n₀ ≤ 1/r)
  have hfl3r : (6:ℕ) ≤ ⌊3*r⌋₊ := by
    apply Nat.le_floor
    push_cast
    linarith
  have h2n₀_gt : r < (2:ℝ) ^ n₀ := by
    have h1 : (⌊3*r⌋₊ : ℝ) < 2 ^ (n₀ + 1) := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊3*r⌋₊
      exact_mod_cast this
    have h2 : 3*r - 1 < (⌊3*r⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one (3*r)
      have hfl := Nat.floor_le (by positivity : (0:ℝ) ≤ 3*r)
      linarith [Nat.lt_floor_add_one (3*r)]
    rw [pow_succ] at h1
    nlinarith
  have hhalf : ((1:ℝ)/2) ^ n₀ ≤ 1 / r := by
    rw [one_div_pow]
    apply one_div_le_one_div_of_le hrpos h2n₀_gt.le
  -- n₀ ≤ 6 log r
  have hn₀_le : (n₀ : ℝ) ≤ 6 * Real.log r := by
    have h2n₀ : (2:ℝ) ^ n₀ ≤ 3 * r := by
      have h1 : (2:ℕ) ^ n₀ ≤ ⌊3*r⌋₊ := Nat.pow_log_le_self 2 (by omega)
      calc (2:ℝ) ^ n₀ = ((2^n₀ : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ (⌊3*r⌋₊ : ℝ) := by exact_mod_cast h1
        _ ≤ 3*r := Nat.floor_le (by positivity)
    have hlog : (n₀:ℝ) * Real.log 2 ≤ Real.log (3*r) := by
      calc (n₀:ℝ) * Real.log 2 = Real.log ((2:ℝ)^n₀) := (Real.log_pow 2 n₀).symm
        _ ≤ Real.log (3*r) := Real.log_le_log (by positivity) h2n₀
    have hlog3r : Real.log (3*r) = Real.log 3 + Real.log r :=
      Real.log_mul (by norm_num) hrpos.ne'
    have hlog3 : Real.log 3 ≤ 2 * Real.log 2 := by
      calc Real.log 3 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
        _ = 2 * Real.log 2 := by
            rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
            push_cast; ring
    have hlog2r : Real.log 2 ≤ Real.log r := Real.log_le_log (by norm_num) hr
    have hlog2half : (1:ℝ)/2 < Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    nlinarith [hlog, hlog3r, hlog3, hlog2r, hlog2half, hlogr]
  -- the mass bound per bucket (mirror of the summability proof)
  have hmass : ∀ n : ℕ,
      (∑ u ∈ F.filter (fun u => σf u = n), (xiDivisor u.val : ℝ))
        ≤ C * (2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * Real.log 2 := by
    intro n
    have hR2 : (2 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hnorm_mem : ∀ u ∈ F.filter (fun u => σf u = n), ‖u.val‖ ≤ (2 : ℝ) ^ (n + 1) := by
      intro u hu
      have hb := hbucket u
      rw [(Finset.mem_filter.mp hu).2] at hb
      exact hb
    have himg : (∑ u ∈ F.filter (fun u => σf u = n), (xiDivisor u.val : ℝ))
        = ∑ z ∈ (F.filter (fun u => σf u = n)).image Subtype.val,
            ((MeromorphicOn.divisor xi (Metric.closedBall 0 ((2 : ℝ) ^ (n + 1)))) z : ℝ) := by
      refine Eq.trans ?_ (Finset.sum_image (fun a _ b _ h => Subtype.val_injective h)).symm
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [xiDivisor_eq_ball_divisor (hnorm_mem u hu)]
    rw [himg]
    calc (∑ z ∈ (F.filter (fun u => σf u = n)).image Subtype.val,
            ((MeromorphicOn.divisor xi (Metric.closedBall 0 ((2 : ℝ) ^ (n + 1)))) z : ℝ))
        ≤ C * (2 : ℝ) ^ (n + 1) * Real.log ((2 : ℝ) ^ (n + 1)) := by
          apply divisorSum_le_of_zeros_in_ball hCount hR2
          · intro z hz
            obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hz
            exact u.property
          · intro z hz
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
            exact hnorm_mem u hu
      _ = C * (2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * Real.log 2 := by
          rw [Real.log_pow]; push_cast; ring
  -- N: the top occupied bucket
  set N : ℕ := (F.image σf).max' (hFne.image σf) with hNdef
  have himg_sub : F.image σf ⊆ Finset.Icc n₀ N := by
    intro n hn
    rw [Finset.mem_Icc]
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hn
    exact ⟨hfar_bucket u hu, Finset.le_max' _ _ hn⟩
  -- assemble
  calc ∑ u ∈ F, (xiDivisor u.val : ℝ) / ‖u.val‖ ^ 2
      ≤ ∑ u ∈ F, (xiDivisor u.val : ℝ) * (B * (1/4 : ℝ) ^ σf u) := by
        refine Finset.sum_le_sum fun u _ => ?_
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left (hpoint u) (xiDivisor_nonneg u.val)
    _ = ∑ n ∈ F.image σf, ∑ u ∈ F.filter (fun u => σf u = n),
          (xiDivisor u.val : ℝ) * (B * (1/4 : ℝ) ^ σf u) :=
        (Finset.sum_fiberwise_of_maps_to (fun u hu => Finset.mem_image_of_mem σf hu) _).symm
    _ = ∑ n ∈ F.image σf, (B * (1/4 : ℝ) ^ n) *
          ∑ u ∈ F.filter (fun u => σf u = n), (xiDivisor u.val : ℝ) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [(Finset.mem_filter.mp hu).2]
        ring
    _ ≤ ∑ n ∈ F.image σf, (B * (1/4 : ℝ) ^ n) *
          (C * (2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * Real.log 2) := by
        refine Finset.sum_le_sum fun n _ => ?_
        exact mul_le_mul_of_nonneg_left (hmass n) (by positivity)
    _ = ∑ n ∈ F.image σf, (2 * B * C * Real.log 2) * (((n:ℝ) + 1) * (1/2)^n) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        have hpow : ((1:ℝ)/4)^n * 2^(n+1) = 2 * (1/2)^n := by
          rw [pow_succ, show ((1:ℝ)/4) = (1/2)*(1/2) by norm_num, mul_pow]
          have hone : ((1:ℝ)/2)^n * 2^n = 1 := by
            rw [← mul_pow]; norm_num
          calc ((1:ℝ)/2)^n * (1/2)^n * (2^n * 2)
              = ((1/2:ℝ)^n * 2^n) * ((1/2)^n * 2) := by ring
            _ = 2 * (1/2)^n := by rw [hone]; ring
        linear_combination (B * C * ((n:ℝ)+1) * Real.log 2) * hpow
    _ = (2 * B * C * Real.log 2) * ∑ n ∈ F.image σf, (((n:ℝ) + 1) * (1/2)^n) := by
        rw [Finset.mul_sum]
    _ ≤ (2 * B * C * Real.log 2) * ∑ n ∈ Finset.Icc n₀ N, (((n:ℝ) + 1) * (1/2)^n) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum_of_subset_of_nonneg himg_sub
        intro n _ _
        positivity
    _ ≤ (2 * B * C * Real.log 2) * ((2*(n₀:ℝ) + 4) * (1/2)^n₀) := by
        apply mul_le_mul_of_nonneg_left (tail_geom_sum_le n₀ N) (by positivity)
    _ ≤ (2 * B * C * Real.log 2) * ((20 * Real.log r) * (1/r)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h1 : (2*(n₀:ℝ) + 4) ≤ 20 * Real.log r := by
          have h4 : (4:ℝ) ≤ 8 * Real.log r := by
            have := Real.log_two_gt_d9
            have hlog2r : Real.log 2 ≤ Real.log r := Real.log_le_log (by norm_num) hr
            nlinarith
          linarith [hn₀_le]
        have hhalfpos : (0:ℝ) ≤ ((1:ℝ)/2)^n₀ := by positivity
        calc (2*(n₀:ℝ) + 4) * (1/2)^n₀ ≤ (20 * Real.log r) * (1/2)^n₀ := by
              apply mul_le_mul_of_nonneg_right h1 hhalfpos
          _ ≤ (20 * Real.log r) * (1/r) := by
              apply mul_le_mul_of_nonneg_left hhalf (by positivity)
    _ = 40 * B * C * Real.log 2 * Real.log r / r := by
        field_simp
        ring

/-- The general finite split: `P(s) = (∏ over F) · (∏' over Fᶜ)`. -/
private lemma xiProduct_split_finset (F : Finset XiZeros) (s : ℂ) :
    xiProduct s = (∏ v ∈ F, xiFactor v s)
      * ∏' v : ((↑F : Set XiZeros)ᶜ : Set XiZeros), xiFactor v.val s := by
  have hms : Multipliable ((fun u : XiZeros => xiFactor u s) ∘ (↑) :
      (↑F : Set XiZeros) → ℂ) := by
    haveI : Finite (↑F : Set XiZeros) := F.finite_toSet.to_subtype
    exact Multipliable.of_finite
  have hmc : Multipliable ((fun u : XiZeros => xiFactor u s) ∘ (↑) :
      ((↑F : Set XiZeros)ᶜ : Set XiZeros) → ℂ) := by
    have hnorm := (xiFactor_sub_one_summable s).subtype ((↑F : Set XiZeros)ᶜ)
    have h2 : Summable (fun v : ((↑F : Set XiZeros)ᶜ : Set XiZeros) =>
        xiFactor v.val s - 1) := hnorm.of_norm
    have h := Complex.multipliable_one_add_of_summable h2
    exact h.congr fun v => by simp only [Function.comp_apply]; ring
  have h := Multipliable.tprod_mul_tprod_compl
    (f := fun u : XiZeros => xiFactor u s) hms hmc
  calc xiProduct s = ∏' u : XiZeros, xiFactor u s := rfl
    _ = (∏' u : (↑F : Set XiZeros), xiFactor u.val s)
        * ∏' u : ((↑F : Set XiZeros)ᶜ : Set XiZeros), xiFactor u.val s := h.symm
    _ = (∏ v ∈ F, xiFactor v s)
        * ∏' u : ((↑F : Set XiZeros)ᶜ : Set XiZeros), xiFactor u.val s := by
        congr 1
        exact Finset.tprod_subtype F (fun u : XiZeros => xiFactor u s)

/-- **(d3) Stage A3 — the far-product lower bound**: for `‖s‖ ≤ r`, the product over
the zeros beyond `3r` is at least `exp(−C₄·r·log r)`. Every finite partial product
carries the uniform bound (the per-factor bound + the tail sum), and the `HasProd`
limit inherits it. -/
private lemma norm_tprod_far_ge :
    ∃ C₄ : ℝ, 0 < C₄ ∧ ∀ r : ℝ, 2 ≤ r → ∀ s : ℂ, ‖s‖ ≤ r →
      ∀ F : Finset XiZeros, (∀ v : XiZeros, v ∉ F → 3*r < ‖v.val‖) →
      Real.exp (-(C₄ * r * Real.log r))
        ≤ ‖∏' v : ((↑F : Set XiZeros)ᶜ : Set XiZeros), xiFactor v.val s‖ := by
  classical
  obtain ⟨C₃, hC₃pos, hC₃⟩ := xiZeros_tail_sum_le
  refine ⟨6 * C₃, by positivity, ?_⟩
  intro r hr s hs F hF
  have hrpos : (0:ℝ) < r := by linarith
  have hmc : Multipliable (fun v : ((↑F : Set XiZeros)ᶜ : Set XiZeros) =>
      xiFactor v.val s) := by
    have hnorm := (xiFactor_sub_one_summable s).subtype ((↑F : Set XiZeros)ᶜ)
    have h2 : Summable (fun v : ((↑F : Set XiZeros)ᶜ : Set XiZeros) =>
        xiFactor v.val s - 1) := hnorm.of_norm
    have h := Complex.multipliable_one_add_of_summable h2
    exact h.congr fun v => by ring
  obtain ⟨L, hL⟩ := hmc
  rw [hL.tprod_eq]
  have hT : Filter.Tendsto
      (fun G : Finset ((↑F : Set XiZeros)ᶜ : Set XiZeros) =>
        ∏ v ∈ G, xiFactor v.val s) Filter.atTop (nhds L) := hL
  apply ge_of_tendsto hT.norm
  filter_upwards with G
  -- the far property for members of G
  have hGfar : ∀ v : ((↑F : Set XiZeros)ᶜ : Set XiZeros), 3*r < ‖(v.val.val : ℂ)‖ := by
    intro v
    exact hF v.val v.property
  -- the tail-sum bound over G's image
  have himgfar : ∀ w ∈ G.image Subtype.val, 3*r < ‖(w : XiZeros).val‖ := by
    intro w hw
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hw
    exact hGfar g
  have htail := hC₃ r hr (G.image Subtype.val) himgfar
  have hnatcast : ∀ w : XiZeros, ((xiDivisor w.val).toNat : ℝ) = (xiDivisor w.val : ℝ) := by
    intro w
    exact_mod_cast Int.toNat_of_nonneg
      (by exact_mod_cast xiDivisor_nonneg w.val : (0:ℤ) ≤ xiDivisor w.val)
  have htail' : ∑ w ∈ G.image Subtype.val, ((xiDivisor w.val).toNat : ℝ) / ‖w.val‖^2
      ≤ C₃ * Real.log r / r := by
    have heq : (∑ w ∈ G.image Subtype.val, ((xiDivisor w.val).toNat : ℝ) / ‖w.val‖^2)
        = ∑ w ∈ G.image Subtype.val, (xiDivisor w.val : ℝ) / ‖w.val‖^2 :=
      Finset.sum_congr rfl fun w _ => by rw [hnatcast w]
    rw [heq]; exact htail
  -- Σ over G of the weighted squares ≤ 6C₃·r·log r
  have hsum : ∑ v ∈ G, 6 * ((xiDivisor v.val.val).toNat : ℝ) * ‖s / (v.val.val : ℂ)‖^2
      ≤ 6 * C₃ * r * Real.log r := by
    have hstep : ∀ v ∈ G, 6 * ((xiDivisor v.val.val).toNat : ℝ) * ‖s / (v.val.val : ℂ)‖^2
        ≤ 6 * r^2 * (((xiDivisor v.val.val).toNat : ℝ) / ‖(v.val.val : ℂ)‖^2) := by
      intro v _
      have hvpos : (0:ℝ) < ‖(v.val.val : ℂ)‖ := by linarith [hGfar v]
      have hs2 : ‖s‖^2 ≤ r^2 := pow_le_pow_left₀ (norm_nonneg _) hs 2
      rw [norm_div, div_pow]
      rw [show 6 * ((xiDivisor v.val.val).toNat : ℝ) * (‖s‖^2 / ‖(v.val.val : ℂ)‖^2)
            = 6 * (((xiDivisor v.val.val).toNat : ℝ) / ‖(v.val.val : ℂ)‖^2) * ‖s‖^2 by ring,
          show 6 * r^2 * (((xiDivisor v.val.val).toNat : ℝ) / ‖(v.val.val : ℂ)‖^2)
            = 6 * (((xiDivisor v.val.val).toNat : ℝ) / ‖(v.val.val : ℂ)‖^2) * r^2 by ring]
      apply mul_le_mul_of_nonneg_left hs2 (by positivity)
    have himg : ∑ w ∈ G.image Subtype.val, ((xiDivisor w.val).toNat : ℝ) / ‖w.val‖^2
        = ∑ v ∈ G, ((xiDivisor v.val.val).toNat : ℝ) / ‖(v.val.val : ℂ)‖^2 :=
      Finset.sum_image (fun a _ b _ h => Subtype.val_injective h)
    calc ∑ v ∈ G, 6 * ((xiDivisor v.val.val).toNat : ℝ) * ‖s / (v.val.val : ℂ)‖^2
        ≤ ∑ v ∈ G, 6 * r^2 * (((xiDivisor v.val.val).toNat : ℝ) / ‖(v.val.val : ℂ)‖^2) :=
          Finset.sum_le_sum hstep
      _ = 6 * r^2 * ∑ v ∈ G, (((xiDivisor v.val.val).toNat : ℝ) / ‖(v.val.val : ℂ)‖^2) := by
          rw [Finset.mul_sum]
      _ = 6 * r^2 * ∑ w ∈ G.image Subtype.val,
            ((xiDivisor w.val).toNat : ℝ) / ‖w.val‖^2 := by rw [himg]
      _ ≤ 6 * r^2 * (C₃ * Real.log r / r) := by
          apply mul_le_mul_of_nonneg_left htail' (by positivity)
      _ = 6 * C₃ * r * Real.log r := by field_simp
  -- the per-factor bound applies (‖s/v‖ ≤ 1/3)
  have hfactor : ∀ v ∈ G,
      Real.exp (-(6 * ((xiDivisor v.val.val).toNat : ℝ) * ‖s / (v.val.val : ℂ)‖^2))
        ≤ ‖xiFactor v.val s‖ := by
    intro v _
    apply norm_xiFactor_ge
    rw [norm_div, div_le_iff₀ (by linarith [hGfar v] : (0:ℝ) < ‖(v.val.val : ℂ)‖)]
    calc ‖s‖ ≤ r := hs
      _ = (1/3) * (3*r) := by ring
      _ ≤ (1/3) * ‖(v.val.val : ℂ)‖ := by
          apply mul_le_mul_of_nonneg_left (hGfar v).le (by norm_num)
  -- assemble: uniform bound on every partial product
  calc Real.exp (-(6 * C₃ * r * Real.log r))
      ≤ Real.exp (-(∑ v ∈ G, 6 * ((xiDivisor v.val.val).toNat : ℝ)
          * ‖s / (v.val.val : ℂ)‖^2)) := by
        apply Real.exp_le_exp.mpr
        exact neg_le_neg hsum
    _ = ∏ v ∈ G, Real.exp (-(6 * ((xiDivisor v.val.val).toNat : ℝ)
          * ‖s / (v.val.val : ℂ)‖^2)) := by
        rw [← Real.exp_sum, Finset.sum_neg_distrib]
    _ ≤ ∏ v ∈ G, ‖xiFactor v.val s‖ := by
        apply Finset.prod_le_prod
        · intro v _; positivity
        · exact hfactor
    _ = ‖∏ v ∈ G, xiFactor v.val s‖ := (norm_prod _ _).symm

/-- **(d3) Stage C prerequisite — the near-sum bound**: the divisor-weighted
inverse-first-power sum over zeros within `6r` grows like `log² r` — the bucket
comparison where the geometric factors cancel per shell. -/
private lemma xiZeros_near_sum_le :
    ∃ C₆ : ℝ, 0 < C₆ ∧ ∀ r : ℝ, 2 ≤ r → ∀ F : Finset XiZeros,
      (∀ v ∈ F, ‖v.val‖ ≤ 6*r) →
      ∑ v ∈ F, (xiDivisor v.val : ℝ) / ‖v.val‖ ≤ C₆ * (Real.log r)^2 := by
  classical
  obtain ⟨C, hCpos, hCount⟩ := xi_zeroCount
  obtain ⟨r₀, hr₀pos, hr₀⟩ := exists_xi_zeroFree_ball
  have hnorm_ge : ∀ u : XiZeros, r₀ ≤ ‖u.val‖ := by
    intro u
    by_contra h
    push_neg at h
    exact hr₀ u.val h u.property
  set B : ℝ := 1 + 1 / r₀ with hBdef
  have hB1 : (1 : ℝ) ≤ B := by
    have : (0 : ℝ) ≤ 1 / r₀ := by positivity
    rw [hBdef]; linarith
  have hBpos : (0 : ℝ) < B := lt_of_lt_of_le one_pos hB1
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  set σf : XiZeros → ℕ := fun u => Nat.log 2 ⌊‖u.val‖⌋₊ with hσdef
  -- 2^σf ≤ ‖u‖ for occupied buckets (σf ≥ 1); shared by hpoint and himg_sub
  have h2sig : ∀ u : XiZeros, 0 < σf u → (2 : ℝ) ^ σf u ≤ ‖u.val‖ := by
    intro u h1
    have h1' : 0 < Nat.log 2 ⌊‖u.val‖⌋₊ := h1
    have hfl_ne : ⌊‖u.val‖⌋₊ ≠ 0 := by
      intro hfl
      rw [hfl, Nat.log_zero_right] at h1'
      exact absurd h1' (lt_irrefl 0)
    have hnat : (2 : ℕ) ^ Nat.log 2 ⌊‖u.val‖⌋₊ ≤ ⌊‖u.val‖⌋₊ := Nat.pow_log_le_self 2 hfl_ne
    calc (2 : ℝ) ^ σf u = ((2 ^ Nat.log 2 ⌊‖u.val‖⌋₊ : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (⌊‖u.val‖⌋₊ : ℝ) := by exact_mod_cast hnat
      _ ≤ ‖u.val‖ := Nat.floor_le (norm_nonneg _)
  -- pointwise domination at FIRST power: 1/‖u‖ ≤ B·(1/2)^σf
  have hpoint : ∀ u : XiZeros, 1 / ‖u.val‖ ≤ B * (1/2 : ℝ) ^ σf u := by
    intro u
    rcases Nat.eq_zero_or_pos (σf u) with h0 | h1
    · rw [h0, pow_zero, mul_one]
      calc 1 / ‖u.val‖ ≤ 1 / r₀ := one_div_le_one_div_of_le hr₀pos (hnorm_ge u)
        _ ≤ B := by rw [hBdef]; linarith
    · calc 1 / ‖u.val‖ ≤ 1 / (2 : ℝ) ^ σf u :=
            one_div_le_one_div_of_le (by positivity) (h2sig u h1)
        _ = (1/2 : ℝ) ^ σf u := by rw [one_div_pow]
        _ ≤ B * (1/2 : ℝ) ^ σf u := le_mul_of_one_le_left (by positivity) hB1
  have hbucket : ∀ u : XiZeros, ‖u.val‖ ≤ (2 : ℝ) ^ (σf u + 1) := by
    intro u
    have h1 : ‖u.val‖ < ⌊‖u.val‖⌋₊ + 1 := Nat.lt_floor_add_one _
    have h2 : ⌊‖u.val‖⌋₊ + 1 ≤ 2 ^ (Nat.log 2 ⌊‖u.val‖⌋₊ + 1) := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊‖u.val‖⌋₊
      omega
    calc ‖u.val‖ ≤ ((⌊‖u.val‖⌋₊ + 1 : ℕ) : ℝ) := by push_cast; linarith
      _ ≤ ((2 ^ (Nat.log 2 ⌊‖u.val‖⌋₊ + 1) : ℕ) : ℝ) := by exact_mod_cast h2
      _ = (2 : ℝ) ^ (σf u + 1) := by push_cast; rfl
  refine ⟨288 * B * C * Real.log 2, by positivity, ?_⟩
  intro r hr F hF
  have hrpos : (0 : ℝ) < r := by linarith
  have hlogr : (0 : ℝ) < Real.log r := Real.log_pos (by linarith)
  set M : ℕ := ⌊8 * Real.log r⌋₊ with hMdef
  have hM_le : (M : ℝ) ≤ 8 * Real.log r := by
    rw [hMdef]; exact Nat.floor_le (by positivity)
  have hM1_le : (M : ℝ) + 1 ≤ 12 * Real.log r := by
    have hlog2r : Real.log 2 ≤ Real.log r := Real.log_le_log (by norm_num) hr
    linarith [hM_le, hlog2r, Real.log_two_gt_d9]
  -- the mass bound per bucket (verbatim from the summability proof, weight-independent)
  have hmass : ∀ n : ℕ,
      (∑ u ∈ F.filter (fun u => σf u = n), (xiDivisor u.val : ℝ))
        ≤ C * (2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * Real.log 2 := by
    intro n
    have hR2 : (2 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hnorm_mem : ∀ u ∈ F.filter (fun u => σf u = n), ‖u.val‖ ≤ (2 : ℝ) ^ (n + 1) := by
      intro u hu
      have hb := hbucket u
      rw [(Finset.mem_filter.mp hu).2] at hb
      exact hb
    have himg : (∑ u ∈ F.filter (fun u => σf u = n), (xiDivisor u.val : ℝ))
        = ∑ z ∈ (F.filter (fun u => σf u = n)).image Subtype.val,
            ((MeromorphicOn.divisor xi (Metric.closedBall 0 ((2 : ℝ) ^ (n + 1)))) z : ℝ) := by
      refine Eq.trans ?_ (Finset.sum_image (fun a _ b _ h => Subtype.val_injective h)).symm
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [xiDivisor_eq_ball_divisor (hnorm_mem u hu)]
    rw [himg]
    calc (∑ z ∈ (F.filter (fun u => σf u = n)).image Subtype.val,
            ((MeromorphicOn.divisor xi (Metric.closedBall 0 ((2 : ℝ) ^ (n + 1)))) z : ℝ))
        ≤ C * (2 : ℝ) ^ (n + 1) * Real.log ((2 : ℝ) ^ (n + 1)) := by
          apply divisorSum_le_of_zeros_in_ball hCount hR2
          · intro z hz
            obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hz
            exact u.property
          · intro z hz
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
            exact hnorm_mem u hu
      _ = C * (2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * Real.log 2 := by
          rw [Real.log_pow]; push_cast; ring
  -- occupied buckets sit in range (M+1) with M = ⌊8 log r⌋₊
  have himg_sub : F.image σf ⊆ Finset.range (M + 1) := by
    intro n hn
    rw [Finset.mem_range]
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hn
    suffices h : σf u ≤ M by omega
    rw [hMdef]
    apply Nat.le_floor
    rcases Nat.eq_zero_or_pos (σf u) with h0 | h1
    · rw [h0, Nat.cast_zero]; positivity
    · have h6r : ‖u.val‖ ≤ 6 * r := hF u hu
      have hlog : (σf u : ℝ) * Real.log 2 ≤ Real.log (6 * r) := by
        calc (σf u : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (σf u)) :=
              (Real.log_pow 2 (σf u)).symm
          _ ≤ Real.log (6 * r) := Real.log_le_log (by positivity) (le_trans (h2sig u h1) h6r)
      have hlog6r : Real.log (6 * r) = Real.log 6 + Real.log r :=
        Real.log_mul (by norm_num) hrpos.ne'
      have hlog6 : Real.log 6 ≤ 3 * Real.log r := by
        have hlog2r : Real.log 2 ≤ Real.log r := Real.log_le_log (by norm_num) hr
        have h68 : Real.log 6 ≤ Real.log 8 := Real.log_le_log (by norm_num) (by norm_num)
        have h8 : Real.log 8 = 3 * Real.log 2 := by
          rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; ring
        linarith
      have hσnn : (0 : ℝ) ≤ (σf u : ℝ) := Nat.cast_nonneg _
      have hlog2half : (1 : ℝ) / 2 < Real.log 2 := by
        have := Real.log_two_gt_d9
        linarith
      have hkey : (σf u : ℝ) * Real.log 2 ≤ 4 * Real.log r := by
        rw [hlog6r] at hlog
        linarith [hlog, hlog6]
      nlinarith [hkey, hlog2half, hσnn]
  -- the linear-in-n bucket series over range (M+1) is ≤ 144 (log r)²
  have hsum_le : ∑ n ∈ Finset.range (M + 1), ((n : ℝ) + 1) ≤ 144 * (Real.log r) ^ 2 := by
    calc ∑ n ∈ Finset.range (M + 1), ((n : ℝ) + 1)
        ≤ ∑ n ∈ Finset.range (M + 1), ((M : ℝ) + 1) := by
          apply Finset.sum_le_sum
          intro n hn
          rw [Finset.mem_range] at hn
          have hnM : (n : ℝ) ≤ (M : ℝ) := by
            have : n ≤ M := by omega
            exact_mod_cast this
          linarith
      _ = ((M : ℝ) + 1) * ((M : ℝ) + 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ (12 * Real.log r) * (12 * Real.log r) :=
          mul_le_mul hM1_le hM1_le (by positivity) (by positivity)
      _ = 144 * (Real.log r) ^ 2 := by ring
  -- assemble: bucket comparison, geometric factors cancel per shell
  calc ∑ u ∈ F, (xiDivisor u.val : ℝ) / ‖u.val‖
      ≤ ∑ u ∈ F, (xiDivisor u.val : ℝ) * (B * (1/2 : ℝ) ^ σf u) := by
        refine Finset.sum_le_sum fun u _ => ?_
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left (hpoint u) (xiDivisor_nonneg u.val)
    _ = ∑ n ∈ F.image σf, ∑ u ∈ F.filter (fun u => σf u = n),
          (xiDivisor u.val : ℝ) * (B * (1/2 : ℝ) ^ σf u) :=
        (Finset.sum_fiberwise_of_maps_to (fun u hu => Finset.mem_image_of_mem σf hu) _).symm
    _ = ∑ n ∈ F.image σf, (B * (1/2 : ℝ) ^ n) *
          ∑ u ∈ F.filter (fun u => σf u = n), (xiDivisor u.val : ℝ) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [(Finset.mem_filter.mp hu).2]
        ring
    _ ≤ ∑ n ∈ F.image σf, (B * (1/2 : ℝ) ^ n) *
          (C * (2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * Real.log 2) := by
        refine Finset.sum_le_sum fun n _ => ?_
        exact mul_le_mul_of_nonneg_left (hmass n) (by positivity)
    _ = ∑ n ∈ F.image σf, (2 * B * C * Real.log 2) * ((n : ℝ) + 1) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        have hpow : ((1 : ℝ) / 2) ^ n * 2 ^ (n + 1) = 2 := by
          rw [pow_succ]
          have hone : ((1 : ℝ) / 2) ^ n * 2 ^ n = 1 := by
            rw [← mul_pow]; norm_num
          calc ((1 : ℝ) / 2) ^ n * (2 ^ n * 2) = (((1 : ℝ) / 2) ^ n * 2 ^ n) * 2 := by ring
            _ = 2 := by rw [hone]; ring
        linear_combination (B * C * ((n : ℝ) + 1) * Real.log 2) * hpow
    _ ≤ ∑ n ∈ Finset.range (M + 1), (2 * B * C * Real.log 2) * ((n : ℝ) + 1) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg himg_sub
        intro n _ _
        positivity
    _ = (2 * B * C * Real.log 2) * ∑ n ∈ Finset.range (M + 1), ((n : ℝ) + 1) := by
        rw [Finset.mul_sum]
    _ ≤ (2 * B * C * Real.log 2) * (144 * (Real.log r) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 288 * B * C * Real.log 2 * (Real.log r) ^ 2 := by ring

/-- The count of ξ-zeros collected in a finite set of modulus `≤ R` (with `R ≥ 2`)
is at most `C·R·log R`: the count bridge `card_le_of_zeros_in_ball`, transported
along the injection `Subtype.val : XiZeros → ℂ`. -/
private lemma card_xiZeros_le {C : ℝ}
    (hCount : ∀ R : ℝ, 2 ≤ R →
      (∑ᶠ u, ((MeromorphicOn.divisor xi (Metric.closedBall 0 R)) u : ℝ))
        ≤ C * R * Real.log R)
    {R : ℝ} (hR : 2 ≤ R) (Z : Finset XiZeros)
    (hZ : ∀ v ∈ Z, ‖v.val‖ ≤ R) :
    (Z.card : ℝ) ≤ C * R * Real.log R := by
  classical
  have hGz : ∀ z ∈ Z.image Subtype.val, xi z = 0 := by
    intro z hz
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hz
    exact v.property
  have hGR : ∀ z ∈ Z.image Subtype.val, ‖z‖ ≤ R := by
    intro z hz
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
    exact hZ v hv
  have hG := card_le_of_zeros_in_ball hCount hR (Z.image Subtype.val) hGz hGR
  exact (congrArg Nat.cast (Finset.card_image_of_injective Z Subtype.val_injective).symm).trans_le hG

/-- **(d3) Stage B — the good radius**: every dyadic window `[r, 2r]` contains a
radius `R` whose distance to EVERY zero's modulus is at least `c₅/log r` — the
pigeonhole on the zero count. -/
private lemma exists_good_radius :
    ∃ c₅ : ℝ, 0 < c₅ ∧ ∀ r : ℝ, 2 ≤ r →
      ∃ R : ℝ, r ≤ R ∧ R ≤ 2*r ∧
        ∀ v : XiZeros, c₅ / Real.log r ≤ |‖v.val‖ - R| := by
  classical
  obtain ⟨C, hCpos, hCount⟩ := xi_zeroCount
  set c5 : ℝ := 1 / (2 * (4 * C + 1)) with hc5def
  have h4C1 : (0:ℝ) < 2 * (4 * C + 1) := by nlinarith [hCpos]
  have hc5pos : 0 < c5 := by rw [hc5def]; exact div_pos one_pos h4C1
  refine ⟨c5, hc5pos, ?_⟩
  intro r hr
  have hrpos : (0:ℝ) < r := by linarith
  have hr1 : (1:ℝ) < r := by linarith
  have hlogr : 0 < Real.log r := Real.log_pos hr1
  -- `1 ≤ r · log r` (since `r ≥ 2` and `log 2 > 0.69`)
  have hrlogr : (1:ℝ) ≤ r * Real.log r := by
    have hl2 : Real.log 2 ≤ Real.log r := Real.log_le_log (by norm_num) hr
    have hgt : (0.6931471803:ℝ) < Real.log 2 := Real.log_two_gt_d9
    nlinarith [hlogr, hr, hl2, hgt]
  -- finite zero set of modulus `≤ 2r`, its cardinality `N`
  have hZfin := xiZeros_finite_norm_le (2*r)
  set Z : Finset XiZeros := hZfin.toFinset with hZset
  have hZmem : ∀ v : XiZeros, v ∈ Z ↔ ‖v.val‖ ≤ 2*r := by
    intro v
    rw [hZset]
    simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq]
  set N : ℕ := Z.card with hNdef
  -- count bound `N ≤ 4 C r log r`
  have hNbound : (N:ℝ) ≤ 4 * C * r * Real.log r := by
    have h1 : (N:ℝ) ≤ C * (2*r) * Real.log (2*r) := by
      rw [hNdef]
      exact card_xiZeros_le hCount (by linarith) Z (fun v hv => (hZmem v).mp hv)
    have h2r : Real.log (2*r) ≤ 2 * Real.log r := by
      rw [Real.log_mul (by norm_num) hrpos.ne']
      have := Real.log_le_log (by norm_num : (0:ℝ) < 2) hr
      linarith
    have hCr : 0 ≤ C * (2*r) := by positivity
    calc (N:ℝ) ≤ C * (2*r) * Real.log (2*r) := h1
      _ ≤ C * (2*r) * (2 * Real.log r) := mul_le_mul_of_nonneg_left h2r hCr
      _ = 4 * C * r * Real.log r := by ring
  have hNp1 : (N:ℝ) + 1 ≤ (4*C+1) * r * Real.log r := by
    have hexp : (4*C+1)*r*Real.log r = 4*C*r*Real.log r + r*Real.log r := by ring
    rw [hexp]; linarith [hNbound, hrlogr]
  -- `K` buckets of width `w` over `[r, 2r]`
  set K : ℕ := N + 1 with hKdef
  have hKpos : 0 < K := Nat.succ_pos N
  have hKRpos : (0:ℝ) < (K:ℝ) := by exact_mod_cast hKpos
  have hKcast : (K:ℝ) = (N:ℝ) + 1 := by rw [hKdef]; push_cast; ring
  set w : ℝ := r / (K:ℝ) with hwdef
  have hwpos : 0 < w := by rw [hwdef]; exact div_pos hrpos hKRpos
  have hKw : (K:ℝ) * w = r := by
    rw [hwdef, mul_comm, div_mul_cancel₀ r hKRpos.ne']
  have hw2 : w / 2 = r / (2 * (K:ℝ)) := by rw [hwdef]; ring
  have h2K : (0:ℝ) < 2 * (K:ℝ) := mul_pos (by norm_num) hKRpos
  -- `c₅ / log r ≤ w/2`
  have hc5w : c5 / Real.log r ≤ w / 2 := by
    rw [hw2, hc5def, div_le_div_iff₀ hlogr h2K]
    rw [hKcast, div_mul_eq_mul_div, one_mul, div_le_iff₀ h4C1]
    nlinarith [hNp1]
  -- pigeonhole: an unhit bucket `js`
  have hlt : (Z.image (fun v => ⌊(‖v.val‖ - r) / w⌋₊)).card
      < (Finset.range K).card := by
    rw [Finset.card_range]
    have h1 : (Z.image (fun v => ⌊(‖v.val‖ - r) / w⌋₊)).card ≤ N := by
      rw [hNdef]; exact Finset.card_image_le
    omega
  obtain ⟨js, hjsrange, hjsnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  rw [Finset.mem_range] at hjsrange
  have hjsN : (js:ℝ) ≤ (N:ℝ) := by
    have : js ≤ N := by omega
    exact_mod_cast this
  have hnothit : ∀ v : XiZeros, v ∈ Z → ⌊(‖v.val‖ - r) / w⌋₊ ≠ js := by
    intro v hv heq
    exact hjsnot (Finset.mem_image.mpr ⟨v, hv, heq⟩)
  -- the good radius `R` = center of bucket `js`
  set R : ℝ := r + (js:ℝ) * w + w / 2 with hRdef
  have hjw_nonneg : 0 ≤ (js:ℝ) * w := mul_nonneg (Nat.cast_nonneg js) hwpos.le
  have hj1K : (js:ℝ) + 1 ≤ (K:ℝ) := by rw [hKcast]; linarith [hjsN]
  have hjw_ub : (js:ℝ)*w + w ≤ r := by
    have h := mul_le_mul_of_nonneg_right hj1K hwpos.le
    rw [hKw] at h
    calc (js:ℝ)*w + w = ((js:ℝ)+1)*w := by ring
      _ ≤ r := h
  have hRub2 : R ≤ 2*r - w/2 := by rw [hRdef]; linarith [hjw_ub]
  have hRub : R ≤ 2*r := by linarith [hRub2, hwpos]
  have hRlb2 : r + w/2 ≤ R := by rw [hRdef]; linarith [hjw_nonneg]
  have hRlb : r ≤ R := by linarith [hRlb2, hwpos]
  refine ⟨R, hRlb, hRub, ?_⟩
  intro v
  refine le_trans hc5w ?_
  by_cases hlo_r : ‖v.val‖ < r
  · -- Case B: modulus below the window
    rw [abs_of_nonpos (by linarith [hRlb] : ‖v.val‖ - R ≤ 0)]
    linarith [hRlb2]
  · push_neg at hlo_r
    by_cases hhi_r : ‖v.val‖ ≤ 2*r
    · -- Case C: modulus inside the window, lands in a bucket `≠ js`
      have hvZ : v ∈ Z := (hZmem v).mpr hhi_r
      set j : ℕ := ⌊(‖v.val‖ - r) / w⌋₊ with hjdef
      have hjne : j ≠ js := by rw [hjdef]; exact hnothit v hvZ
      have ht0 : 0 ≤ (‖v.val‖ - r) / w := div_nonneg (by linarith) hwpos.le
      have hlo : r + (j : ℝ) * w ≤ ‖v.val‖ := by
        have h2 : (j : ℝ) ≤ (‖v.val‖ - r)/w := by rw [hjdef]; exact Nat.floor_le ht0
        have h4 : (j : ℝ) * w ≤ ((‖v.val‖ - r)/w) * w :=
          mul_le_mul_of_nonneg_right h2 hwpos.le
        rw [div_mul_cancel₀ (‖v.val‖ - r) hwpos.ne'] at h4
        linarith [h4]
      have hhi : ‖v.val‖ ≤ r + ((j : ℝ) + 1) * w := by
        have h2 : (‖v.val‖ - r)/w < (j : ℝ) + 1 := by
          rw [hjdef]; exact Nat.lt_floor_add_one _
        have h4 : ((‖v.val‖ - r)/w) * w < ((j : ℝ)+1) * w :=
          mul_lt_mul_of_pos_right h2 hwpos
        rw [div_mul_cancel₀ (‖v.val‖ - r) hwpos.ne'] at h4
        linarith [h4]
      rcases lt_trichotomy j js with hlt' | heq' | hgt'
      · -- `j < js`: modulus sits to the left of the center
        have hc : (j : ℝ) + 1 ≤ (js : ℝ) := by
          have h : j + 1 ≤ js := hlt'
          exact_mod_cast h
        have hprod : ((j:ℝ)+1)*w ≤ (js:ℝ)*w :=
          mul_le_mul_of_nonneg_right hc hwpos.le
        rw [abs_of_nonpos (by linarith [hhi, hprod, hRdef, hwpos] : ‖v.val‖ - R ≤ 0)]
        linarith [hhi, hprod, hRdef, hwpos]
      · exact absurd heq' hjne
      · -- `j > js`: modulus sits to the right of the center
        have hc : (js : ℝ) + 1 ≤ (j : ℝ) := by
          have h : js + 1 ≤ j := hgt'
          exact_mod_cast h
        have hprod : ((js:ℝ)+1)*w ≤ (j:ℝ)*w :=
          mul_le_mul_of_nonneg_right hc hwpos.le
        have hEB : ((js:ℝ)+1)*w = (js:ℝ)*w + w := by ring
        rw [abs_of_nonneg (by linarith [hlo, hprod, hRdef, hwpos, hEB] : 0 ≤ ‖v.val‖ - R)]
        linarith [hlo, hprod, hRdef, hwpos, hEB]
    · push_neg at hhi_r
      -- Case A: modulus above the window
      rw [abs_of_nonneg (by linarith [hRub] : 0 ≤ ‖v.val‖ - R)]
      linarith [hRub2]

/-- **(d3) Stage D — the assembly**: on good balls the Hadamard quotient obeys
`exp(C₈·r·log²r)`. The sphere estimate splits P at the `6r` boundary (far: A3;
near: B's gap + C's sum + the S3a mass), divides ξ's growth by it, and the
maximum principle carries the sphere bound into the ball. -/
private lemma xiQuotient_growth_on_good_balls :
    ∃ C₈ : ℝ, 0 < C₈ ∧ ∀ r : ℝ, 2 ≤ r → ∃ R : ℝ, r ≤ R ∧ R ≤ 2*r ∧
      ∀ z : ℂ, ‖z‖ ≤ R → ‖xiQuotient z‖ ≤ Real.exp (C₈ * r * (Real.log r)^2) := by
  classical
  obtain ⟨Cξ, hCξpos, hCξ⟩ := xi_growth
  obtain ⟨C₄, hC₄pos, hC₄⟩ := norm_tprod_far_ge
  obtain ⟨C₆, hC₆pos, hC₆⟩ := xiZeros_near_sum_le
  obtain ⟨c₅o, hc₅poso, hc₅o⟩ := exists_good_radius
  obtain ⟨CN, hCNpos, hCN⟩ := xi_zeroCount
  -- normalize the gap constant into (0, 1]
  set c₅ : ℝ := min c₅o 1 with hc₅def
  have hc₅pos : (0:ℝ) < c₅ := lt_min hc₅poso one_pos
  have hc₅le1 : c₅ ≤ 1 := min_le_right _ _
  set L : ℝ := Real.log (1 / c₅) with hLdef
  have hL0 : (0:ℝ) ≤ L := by
    rw [hLdef]
    apply Real.log_nonneg
    rw [le_div_iff₀ hc₅pos, one_mul]
    exact hc₅le1
  set C₈ : ℝ := 8*Cξ + 8*C₄ + 2*C₆ + 120*CN + 48*CN*L + 1 with hC₈def
  have hC₈pos : (0:ℝ) < C₈ := by rw [hC₈def]; positivity
  refine ⟨C₈, hC₈pos, ?_⟩
  intro r hr
  obtain ⟨R, hRr, hR2r, hgapo⟩ := hc₅o r hr
  have hrpos : (0:ℝ) < r := by linarith
  have hRpos : (0:ℝ) < R := by linarith
  have hlogr : (0:ℝ) < Real.log r := Real.log_pos (by linarith)
  have hlogr_half : (1:ℝ)/2 < Real.log r := by
    have h2 := Real.log_two_gt_d9
    have := Real.log_le_log (by norm_num : (0:ℝ) < 2) hr
    linarith
  have hgap : ∀ v : XiZeros, c₅ / Real.log r ≤ |‖v.val‖ - R| := by
    intro v
    refine le_trans ?_ (hgapo v)
    gcongr
    exact min_le_left _ _
  have hlog2r : Real.log (2*r) ≤ 2 * Real.log r := by
    rw [Real.log_mul (by norm_num) hrpos.ne']
    have := Real.log_le_log (by norm_num : (0:ℝ) < 2) hr
    linarith
  have hlog6r : Real.log (6*r) ≤ 4 * Real.log r := by
    rw [Real.log_mul (by norm_num) hrpos.ne']
    have h6 : Real.log 6 ≤ 3 * Real.log 2 := by
      calc Real.log 6 ≤ Real.log 8 := Real.log_le_log (by norm_num) (by norm_num)
        _ = 3 * Real.log 2 := by
            rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow]
            push_cast; ring
    have h2r : Real.log 2 ≤ Real.log r := Real.log_le_log (by norm_num) hr
    linarith
  refine ⟨R, hRr, hR2r, ?_⟩
  -- the near cutoff
  set Fn : Finset XiZeros := (xiZeros_finite_norm_le (6*r)).toFinset with hFndef
  have hFn_mem : ∀ v : XiZeros, v ∈ Fn ↔ ‖v.val‖ ≤ 6*r := by
    intro v
    rw [hFndef, Set.Finite.mem_toFinset]
    exact Iff.rfl
  -- the near-factor exponent
  set A : ℝ := Real.log (6 * r * Real.log r / c₅) with hAdef
  have h6rl_pos : (0:ℝ) < 6 * r * Real.log r / c₅ := by positivity
  have hA_le : A ≤ (5 + 2*L) * Real.log r := by
    rw [hAdef, div_eq_mul_inv, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) hlogr.ne', ← one_div, ← hLdef]
    have hloglog : Real.log (Real.log r) ≤ Real.log r := by
      calc Real.log (Real.log r) ≤ Real.log r - 1 :=
            Real.log_le_sub_one_of_pos hlogr
        _ ≤ Real.log r := by linarith
    have hLbound : L ≤ 2*L * Real.log r := by
      calc L = L * 1 := (mul_one L).symm
        _ ≤ L * (2 * Real.log r) := by
            apply mul_le_mul_of_nonneg_left _ hL0
            linarith
        _ = 2*L * Real.log r := by ring
    linarith [hlog6r]
  -- the mass of the near set
  have hmass : (∑ v ∈ Fn, (xiDivisor v.val : ℝ)) ≤ 24 * CN * r * Real.log r := by
    have h6r2 : (2:ℝ) ≤ 6*r := by linarith
    have himg : (∑ v ∈ Fn, (xiDivisor v.val : ℝ))
        = ∑ z ∈ Fn.image Subtype.val,
            ((MeromorphicOn.divisor xi (Metric.closedBall 0 (6*r))) z : ℝ) := by
      refine Eq.trans ?_ (Finset.sum_image (fun a _ b _ h => Subtype.val_injective h)).symm
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [xiDivisor_eq_ball_divisor ((hFn_mem v).mp hv)]
    rw [himg]
    calc (∑ z ∈ Fn.image Subtype.val,
            ((MeromorphicOn.divisor xi (Metric.closedBall 0 (6*r))) z : ℝ))
        ≤ CN * (6*r) * Real.log (6*r) := by
          apply divisorSum_le_of_zeros_in_ball hCN h6r2
          · intro z hz
            obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hz
            exact u.property
          · intro z hz
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
            exact (hFn_mem u).mp hu
      _ ≤ CN * (6*r) * (4 * Real.log r) := by
          apply mul_le_mul_of_nonneg_left hlog6r (by positivity)
      _ = 24 * CN * r * Real.log r := by ring
  -- the sphere bound
  have hsphere : ∀ s : ℂ, ‖s‖ = R →
      ‖xiQuotient s‖ ≤ Real.exp (C₈ * r * (Real.log r)^2) := by
    intro s hsR
    have hxine : xi s ≠ 0 := by
      intro h0
      have hg := hgap ⟨s, h0⟩
      simp only at hg
      rw [hsR, sub_self, abs_zero] at hg
      have : (0:ℝ) < c₅ / Real.log r := by positivity
      linarith
    have hPne : xiProduct s ≠ 0 := xiProduct_ne_zero hxine
    have hs2 : (2:ℝ) ≤ ‖s‖ := by rw [hsR]; linarith
    -- ξ up
    have hxi_up : ‖xi s‖ ≤ Real.exp (4 * Cξ * r * Real.log r) := by
      calc ‖xi s‖ ≤ Real.exp (Cξ * ‖s‖ * Real.log ‖s‖) := hCξ s hs2
        _ ≤ Real.exp (4 * Cξ * r * Real.log r) := by
            apply Real.exp_le_exp.mpr
            have h1 : ‖s‖ ≤ 2*r := by rw [hsR]; linarith
            have h2 : Real.log ‖s‖ ≤ 2 * Real.log r :=
              le_trans (Real.log_le_log (by linarith) h1) hlog2r
            have h3 : (0:ℝ) ≤ Real.log ‖s‖ := Real.log_nonneg (by linarith)
            calc Cξ * ‖s‖ * Real.log ‖s‖
                ≤ Cξ * (2*r) * Real.log ‖s‖ := by
                  apply mul_le_mul_of_nonneg_right _ h3
                  apply mul_le_mul_of_nonneg_left h1 hCξpos.le
              _ ≤ Cξ * (2*r) * (2 * Real.log r) := by
                  apply mul_le_mul_of_nonneg_left h2 (by positivity)
              _ = 4 * Cξ * r * Real.log r := by ring
    -- near down: per-factor exp(−m(A + 2r/‖v‖))
    have hfactor : ∀ v ∈ Fn,
        Real.exp (-(((xiDivisor v.val).toNat : ℝ) * (A + 2*r / ‖(v.val : ℂ)‖)))
          ≤ ‖xiFactor v s‖ := by
      intro v hv
      have hvne : (v.val : ℂ) ≠ 0 := xiZero_ne_zero v
      have hvpos : (0:ℝ) < ‖(v.val : ℂ)‖ := norm_pos_iff.mpr hvne
      have hv6r : ‖(v.val : ℂ)‖ ≤ 6*r := (hFn_mem v).mp hv
      -- base part 1: |1 − s/v| ≥ exp(−A)
      have hb1 : Real.exp (-A) ≤ ‖1 - s / (v.val : ℂ)‖ := by
        have h1 : (1:ℂ) - s / v.val = ((v.val : ℂ) - s) / v.val := by
          field_simp
        rw [h1, norm_div]
        have h2 : |‖(v.val : ℂ)‖ - ‖s‖| ≤ ‖(v.val : ℂ) - s‖ :=
          abs_norm_sub_norm_le _ _
        have h3 : c₅ / Real.log r ≤ ‖(v.val : ℂ) - s‖ := by
          have := hgap v
          rw [hsR] at h2
          linarith [this]
        have h4 : Real.exp (-A) = c₅ / (6 * r * Real.log r) := by
          rw [hAdef, Real.exp_neg, Real.exp_log h6rl_pos]
          field_simp
        rw [h4]
        rw [div_le_div_iff₀ (by positivity) hvpos]
        calc c₅ * ‖(v.val : ℂ)‖ ≤ c₅ * (6*r) := by
              apply mul_le_mul_of_nonneg_left hv6r hc₅pos.le
          _ = (c₅ / Real.log r) * (6 * r * Real.log r) := by
              field_simp
          _ ≤ ‖(v.val : ℂ) - s‖ * (6 * r * Real.log r) := by
              apply mul_le_mul_of_nonneg_right h3 (by positivity)
      -- base part 2: |exp(s/v)| ≥ exp(−2r/‖v‖)
      have hb2 : Real.exp (-(2*r / ‖(v.val : ℂ)‖)) ≤ ‖Complex.exp (s / v.val)‖ := by
        rw [Complex.norm_exp]
        apply Real.exp_le_exp.mpr
        have h1 : |(s / (v.val : ℂ)).re| ≤ ‖s / (v.val : ℂ)‖ := Complex.abs_re_le_norm _
        have h2 : ‖s / (v.val : ℂ)‖ = R / ‖(v.val : ℂ)‖ := by
          rw [norm_div, hsR]
        have h3 : R / ‖(v.val : ℂ)‖ ≤ 2*r / ‖(v.val : ℂ)‖ := by
          gcongr
        have h4 := neg_abs_le (s / (v.val : ℂ)).re
        linarith
      -- fold
      rw [xiFactor, norm_pow, norm_mul]
      have hbase : Real.exp (-(A + 2*r / ‖(v.val : ℂ)‖))
          ≤ ‖1 - s / (v.val : ℂ)‖ * ‖Complex.exp (s / v.val)‖ := by
        rw [show -(A + 2*r / ‖(v.val : ℂ)‖) = -A + -(2*r / ‖(v.val : ℂ)‖) by ring,
          Real.exp_add]
        apply mul_le_mul hb1 hb2 (Real.exp_pos _).le (norm_nonneg _)
      calc Real.exp (-(((xiDivisor v.val).toNat : ℝ) * (A + 2*r / ‖(v.val : ℂ)‖)))
          = Real.exp (-(A + 2*r / ‖(v.val : ℂ)‖)) ^ (xiDivisor v.val).toNat := by
            rw [← Real.exp_nat_mul]
            congr 1
            ring
        _ ≤ (‖1 - s / (v.val : ℂ)‖ * ‖Complex.exp (s / v.val)‖)
              ^ (xiDivisor v.val).toNat := by
            apply pow_le_pow_left₀ (Real.exp_pos _).le hbase
    -- the near product
    have hnear : Real.exp (-((120*CN + 48*CN*L) * r * (Real.log r)^2
          + 2*C₆ * r * (Real.log r)^2))
        ≤ ‖∏ v ∈ Fn, xiFactor v s‖ := by
      have hnatcast : ∀ w : XiZeros, ((xiDivisor w.val).toNat : ℝ) = (xiDivisor w.val : ℝ) := by
        intro w
        have hz : (0:ℤ) ≤ xiDivisor w.val := by exact_mod_cast xiDivisor_nonneg w.val
        exact_mod_cast Int.toNat_of_nonneg hz
      have hsum_bound : ∑ v ∈ Fn, ((xiDivisor v.val).toNat : ℝ) * (A + 2*r / ‖(v.val : ℂ)‖)
          ≤ (120*CN + 48*CN*L) * r * (Real.log r)^2 + 2*C₆ * r * (Real.log r)^2 := by
        have hsplit : ∑ v ∈ Fn, ((xiDivisor v.val).toNat : ℝ) * (A + 2*r / ‖(v.val : ℂ)‖)
            = A * (∑ v ∈ Fn, (xiDivisor v.val : ℝ))
              + 2*r * (∑ v ∈ Fn, (xiDivisor v.val : ℝ) / ‖(v.val : ℂ)‖) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [hnatcast v]
          field_simp
        rw [hsplit]
        have hA0 : (0:ℝ) ≤ A := by
          rw [hAdef]
          apply Real.log_nonneg
          rw [le_div_iff₀ hc₅pos, one_mul]
          calc c₅ ≤ 1 := hc₅le1
            _ ≤ 6 * r * Real.log r := by nlinarith
        have h1 : A * (∑ v ∈ Fn, (xiDivisor v.val : ℝ))
            ≤ ((5 + 2*L) * Real.log r) * (24 * CN * r * Real.log r) := by
          apply mul_le_mul hA_le hmass
          · apply Finset.sum_nonneg
            intro v _
            exact xiDivisor_nonneg v.val
          · positivity
        have h2 : 2*r * (∑ v ∈ Fn, (xiDivisor v.val : ℝ) / ‖(v.val : ℂ)‖)
            ≤ 2*r * (C₆ * (Real.log r)^2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact hC₆ r hr Fn (fun v hv => (hFn_mem v).mp hv)
        calc A * (∑ v ∈ Fn, (xiDivisor v.val : ℝ))
              + 2*r * (∑ v ∈ Fn, (xiDivisor v.val : ℝ) / ‖(v.val : ℂ)‖)
            ≤ ((5 + 2*L) * Real.log r) * (24 * CN * r * Real.log r)
              + 2*r * (C₆ * (Real.log r)^2) := add_le_add h1 h2
          _ = (120*CN + 48*CN*L) * r * (Real.log r)^2
              + 2*C₆ * r * (Real.log r)^2 := by ring
      calc Real.exp (-((120*CN + 48*CN*L) * r * (Real.log r)^2
              + 2*C₆ * r * (Real.log r)^2))
          ≤ Real.exp (-(∑ v ∈ Fn, ((xiDivisor v.val).toNat : ℝ)
              * (A + 2*r / ‖(v.val : ℂ)‖))) := by
            apply Real.exp_le_exp.mpr
            exact neg_le_neg hsum_bound
        _ = ∏ v ∈ Fn, Real.exp (-(((xiDivisor v.val).toNat : ℝ)
              * (A + 2*r / ‖(v.val : ℂ)‖))) := by
            rw [← Real.exp_sum, Finset.sum_neg_distrib]
        _ ≤ ∏ v ∈ Fn, ‖xiFactor v s‖ := by
            apply Finset.prod_le_prod
            · intro v _; positivity
            · exact hfactor
        _ = ‖∏ v ∈ Fn, xiFactor v s‖ := (norm_prod _ _).symm
    -- the far product
    have hfar : Real.exp (-(8*C₄ * r * (Real.log r)^2))
        ≤ ‖∏' v : ((↑Fn : Set XiZeros)ᶜ : Set XiZeros), xiFactor v.val s‖ := by
      have h2r2 : (2:ℝ) ≤ 2*r := by linarith
      have hs2r : ‖s‖ ≤ 2*r := by rw [hsR]; linarith
      have hFnfar : ∀ v : XiZeros, v ∉ Fn → 3*(2*r) < ‖v.val‖ := by
        intro v hv
        have := (hFn_mem v).not.mp hv
        push_neg at this
        linarith
      calc Real.exp (-(8*C₄ * r * (Real.log r)^2))
          ≤ Real.exp (-(C₄ * (2*r) * Real.log (2*r))) := by
            apply Real.exp_le_exp.mpr
            apply neg_le_neg
            have hlog2r0 : (0:ℝ) ≤ Real.log (2*r) := Real.log_nonneg (by linarith)
            calc C₄ * (2*r) * Real.log (2*r)
                ≤ C₄ * (2*r) * (2 * Real.log r) := by
                  apply mul_le_mul_of_nonneg_left hlog2r (by positivity)
              _ = 4*C₄ * r * Real.log r := by ring
              _ ≤ 8*C₄ * r * (Real.log r)^2 := by
                  have hkey : (0:ℝ) < (C₄ * r * Real.log r) * (2 * Real.log r - 1) :=
                    mul_pos (mul_pos (mul_pos hC₄pos hrpos) hlogr) (by linarith)
                  nlinarith [hkey]
        _ ≤ ‖∏' v : ((↑Fn : Set XiZeros)ᶜ : Set XiZeros), xiFactor v.val s‖ :=
            hC₄ (2*r) h2r2 s hs2r Fn hFnfar
    -- assemble on the sphere
    have hP_lower : Real.exp (-((120*CN + 48*CN*L) * r * (Real.log r)^2
          + 2*C₆ * r * (Real.log r)^2 + 8*C₄ * r * (Real.log r)^2))
        ≤ ‖xiProduct s‖ := by
      rw [xiProduct_split_finset Fn s, norm_mul]
      calc Real.exp (-((120*CN + 48*CN*L) * r * (Real.log r)^2
              + 2*C₆ * r * (Real.log r)^2 + 8*C₄ * r * (Real.log r)^2))
          = Real.exp (-((120*CN + 48*CN*L) * r * (Real.log r)^2
              + 2*C₆ * r * (Real.log r)^2))
            * Real.exp (-(8*C₄ * r * (Real.log r)^2)) := by
            rw [← Real.exp_add]
            congr 1
            ring
        _ ≤ ‖∏ v ∈ Fn, xiFactor v s‖
            * ‖∏' v : ((↑Fn : Set XiZeros)ᶜ : Set XiZeros), xiFactor v.val s‖ :=
            mul_le_mul hnear hfar (Real.exp_pos _).le (norm_nonneg _)
    -- Q on the sphere
    rw [xiQuotient_eq_off_zeros hxine, norm_div]
    have hPpos : (0:ℝ) < ‖xiProduct s‖ := norm_pos_iff.mpr hPne
    calc ‖xi s‖ / ‖xiProduct s‖
        ≤ Real.exp (4 * Cξ * r * Real.log r)
          / Real.exp (-((120*CN + 48*CN*L) * r * (Real.log r)^2
              + 2*C₆ * r * (Real.log r)^2 + 8*C₄ * r * (Real.log r)^2)) := by
          apply div_le_div₀ (Real.exp_pos _).le hxi_up (Real.exp_pos _) hP_lower
      _ = Real.exp (4 * Cξ * r * Real.log r
            + ((120*CN + 48*CN*L) * r * (Real.log r)^2
              + 2*C₆ * r * (Real.log r)^2 + 8*C₄ * r * (Real.log r)^2)) := by
          rw [Real.exp_neg, div_inv_eq_mul, ← Real.exp_add]
      _ ≤ Real.exp (C₈ * r * (Real.log r)^2) := by
          apply Real.exp_le_exp.mpr
          have h1 : 4 * Cξ * r * Real.log r ≤ 8 * Cξ * r * (Real.log r)^2 := by
            have hkey : (0:ℝ) < (Cξ * r * Real.log r) * (2 * Real.log r - 1) :=
              mul_pos (mul_pos (mul_pos hCξpos hrpos) hlogr) (by linarith)
            nlinarith [hkey]
          rw [hC₈def]
          nlinarith
  -- max modulus into the ball
  intro z hz
  have hQd : Differentiable ℂ xiQuotient := fun w => (xiQuotient_analyticAt w).differentiableAt
  have hfr : frontier (Metric.ball (0:ℂ) R) = Metric.sphere 0 R :=
    frontier_ball 0 hRpos.ne'
  have hcl : closure (Metric.ball (0:ℂ) R) = Metric.closedBall 0 R :=
    closure_ball 0 hRpos.ne'
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    Metric.isBounded_ball (hQd.diffContOnCl)
  · intro w hw
    rw [hfr] at hw
    apply hsphere
    simpa [Metric.mem_sphere, dist_zero_right] using hw
  · rw [hcl]
    simpa [Metric.mem_closedBall, dist_zero_right] using hz

/-- **(d3) Stage E — the constancy machine at log²**: the good-ball growth bound
forces the entire extension to be constant. Mirror of the proved machine, radii
recomposed: primitive on `ball(0,R)`, Borel–Carathéodory to `R/2`, Cauchy at
radius `r/4` around points with `‖s₀‖ ≤ r/4`, and the limit along `r → ∞` via
`log²r/r → 0`. -/
private lemma logDerivDiff_const_of_good_growth
    (hgrowth : ∃ C₈ : ℝ, 0 < C₈ ∧ ∀ r : ℝ, 2 ≤ r → ∃ R : ℝ, r ≤ R ∧ R ≤ 2*r ∧
      ∀ z : ℂ, ‖z‖ ≤ R → ‖xiQuotient z‖ ≤ Real.exp (C₈ * r * (Real.log r)^2)) :
    ∃ B : ℂ, ∀ s : ℂ, logDerivDiff s = B := by
  classical
  obtain ⟨C₈, hC₈pos, hC₈⟩ := hgrowth
  have hHan : ∀ z : ℂ, AnalyticAt ℂ logDerivDiff z :=
    fun z => logDerivDiff_analyticOnNhd z (Set.mem_univ z)
  have hHd : Differentiable ℂ logDerivDiff := fun z => (hHan z).differentiableAt
  have hQd : Differentiable ℂ xiQuotient := fun z => (xiQuotient_analyticAt z).differentiableAt
  set K : ℝ := |Real.log ‖xiQuotient 0‖| + 1 with hKdef
  have hK1 : (1:ℝ) ≤ K := by
    rw [hKdef]
    have : (0:ℝ) ≤ |Real.log ‖xiQuotient 0‖| := abs_nonneg _
    linarith
  -- the per-radius derivative bound
  have hcore : ∀ s₀ : ℂ, ∀ r : ℝ, 2 ≤ r → ‖s₀‖ ≤ r/4 →
      ‖deriv logDerivDiff s₀‖ ≤ 64 * (C₈ * r * (Real.log r)^2 + K) / r^2 := by
    intro s₀ r hr2 hs₀r
    obtain ⟨R, hRr, hR2r, hRQ⟩ := hC₈ r hr2
    have hrpos : (0:ℝ) < r := by linarith
    have hRpos : (0:ℝ) < R := by linarith
    have hlogr : (0:ℝ) < Real.log r := Real.log_pos (by linarith)
    set M : ℝ := C₈ * r * (Real.log r)^2 + K with hMdef
    have hMpos : (0:ℝ) < M := by
      rw [hMdef]
      have h1 : (0:ℝ) ≤ C₈ * r * (Real.log r)^2 := by positivity
      linarith
    -- Morera's primitive, normalized at 0
    obtain ⟨g₀, hg₀⟩ := (hHd.differentiableOn :
      DifferentiableOn ℂ logDerivDiff (ball (0:ℂ) R)).isExactOn_ball
    set g : ℂ → ℂ := fun z => g₀ z - g₀ 0 with hgdef
    have hg : ∀ z ∈ ball (0:ℂ) R, HasDerivAt g (logDerivDiff z) z := by
      intro z hz
      simpa [hgdef] using (hg₀ z hz).sub_const (g₀ 0)
    have hg0 : g 0 = 0 := by simp [hgdef]
    have h0mem : (0:ℂ) ∈ ball (0:ℂ) R := by
      simp only [Metric.mem_ball, dist_zero_right, norm_zero]
      linarith
    have hgd : DifferentiableOn ℂ g (ball (0:ℂ) R) :=
      fun z hz => ((hg z hz).differentiableAt).differentiableWithinAt
    have hexpgd : DifferentiableOn ℂ (fun z => Complex.exp (g z)) (ball (0:ℂ) R) :=
      fun z hz => (((hg z hz).cexp).differentiableAt).differentiableWithinAt
    have hEqLog : Set.EqOn (logDeriv fun z => Complex.exp (g z)) (logDeriv xiQuotient)
        (ball (0:ℂ) R) := by
      intro z hz
      have hd := (hg z hz).cexp
      have h1 : logDeriv (fun w => Complex.exp (g w)) z = logDerivDiff z := by
        rw [logDeriv_apply, hd.deriv]
        field_simp
      have h2 : logDeriv xiQuotient z = logDerivDiff z := congrFun logDeriv_xiQuotient_eq z
      rw [h1, h2]
    obtain ⟨c, hc0, hceq⟩ := (logDeriv_eqOn_iff hexpgd hQd.differentiableOn
      isOpen_ball (convex_ball (0:ℂ) R).isPreconnected
      (fun z _ => xiQuotient_ne_zero z)
      (fun z _ => Complex.exp_ne_zero _)).mp hEqLog
    -- Re g < M on the ball
    have hReg : Set.MapsTo g (ball (0:ℂ) R) {z : ℂ | z.re < M} := by
      intro z hz
      simp only [Set.mem_setOf_eq]
      have hzeq := hceq hz
      have h0eq := hceq h0mem
      simp only [Pi.smul_apply, smul_eq_mul] at hzeq h0eq
      rw [hg0, Complex.exp_zero] at h0eq
      have hnc : ‖c‖ = ‖xiQuotient 0‖⁻¹ := by
        have hQ0 : ‖xiQuotient 0‖ ≠ 0 := norm_ne_zero_iff.mpr (xiQuotient_ne_zero 0)
        have h1 : ‖c‖ * ‖xiQuotient 0‖ = 1 := by
          rw [← norm_mul, ← h0eq, norm_one]
        field_simp
        linear_combination h1
      have hexpre : Real.exp ((g z).re) = ‖c‖ * ‖xiQuotient z‖ := by
        rw [← Complex.norm_exp, hzeq, norm_mul]
      have hlog : (g z).re = Real.log ‖c‖ + Real.log ‖xiQuotient z‖ := by
        have hcpos : (0:ℝ) < ‖c‖ := norm_pos_iff.mpr hc0
        have hQpos : (0:ℝ) < ‖xiQuotient z‖ := norm_pos_iff.mpr (xiQuotient_ne_zero z)
        have := congrArg Real.log hexpre
        rwa [Real.log_exp, Real.log_mul hcpos.ne' hQpos.ne'] at this
      have hlogc : Real.log ‖c‖ = - Real.log ‖xiQuotient 0‖ := by
        rw [hnc, Real.log_inv]
      have hzR : ‖z‖ ≤ R := by
        have := mem_ball.mp hz
        rw [dist_zero_right] at this
        linarith
      have hQb : Real.log ‖xiQuotient z‖ ≤ C₈ * r * (Real.log r)^2 := by
        have hQpos : (0:ℝ) < ‖xiQuotient z‖ := norm_pos_iff.mpr (xiQuotient_ne_zero z)
        calc Real.log ‖xiQuotient z‖
            ≤ Real.log (Real.exp (C₈ * r * (Real.log r)^2)) :=
              Real.log_le_log hQpos (hRQ z hzR)
          _ = C₈ * r * (Real.log r)^2 := Real.log_exp _
      rw [hlog, hlogc, hMdef, hKdef]
      have habs : - Real.log ‖xiQuotient 0‖ ≤ |Real.log ‖xiQuotient 0‖| := neg_le_abs _
      linarith
    -- BC then the sphere bound around s₀
    have hgball : ∀ z ∈ sphere s₀ (r/4), ‖g z‖ ≤ 2 * M := by
      intro z hz
      have hzn : ‖z‖ ≤ r/2 := by
        have h1 : dist z s₀ = r/4 := mem_sphere.mp hz
        calc ‖z‖ = ‖(z - s₀) + s₀‖ := by ring_nf
          _ ≤ ‖z - s₀‖ + ‖s₀‖ := norm_add_le _ _
          _ = dist z s₀ + ‖s₀‖ := by rw [dist_eq_norm]
          _ ≤ r/4 + r/4 := by rw [h1]; linarith
          _ = r/2 := by ring
      have hzmem : z ∈ ball (0:ℂ) R := by
        simp only [Metric.mem_ball, dist_zero_right]
        linarith
      have hBC := borelCaratheodory hMpos hgd (hReg.mono_right fun w (hw : w.re < M) => hw.le) hRpos hzmem
      rw [hg0] at hBC
      simp only [norm_zero, zero_mul, zero_div, add_zero] at hBC
      calc ‖g z‖ ≤ 2 * M * ‖z‖ / (R - ‖z‖) := hBC
        _ ≤ 2 * M := by
            rw [div_le_iff₀ (by linarith : (0:ℝ) < R - ‖z‖)]
            nlinarith [hMpos.le, norm_nonneg z]
    -- Cauchy at s₀
    have hρpos : (0:ℝ) < r/4 := by linarith
    have hdcc : DiffContOnCl ℂ g (ball s₀ (r/4)) := by
      have hsub : closedBall s₀ (r/4) ⊆ ball (0:ℂ) R := by
        intro z hz
        have h1 : dist z s₀ ≤ r/4 := mem_closedBall.mp hz
        have h3 : ‖z - s₀‖ ≤ r/4 := by rw [← dist_eq_norm]; exact h1
        have h4 : ‖z‖ ≤ r/2 := by
          calc ‖z‖ = ‖(z - s₀) + s₀‖ := by ring_nf
            _ ≤ ‖z - s₀‖ + ‖s₀‖ := norm_add_le _ _
            _ ≤ r/4 + r/4 := add_le_add h3 hs₀r
            _ = r/2 := by ring
        simp only [Metric.mem_ball, dist_zero_right]
        linarith
      constructor
      · intro z hz
        exact ((hg z (hsub (ball_subset_closedBall hz))).differentiableAt).differentiableWithinAt
      · apply ContinuousOn.mono (s := closedBall s₀ (r/4)) _ closure_ball_subset_closedBall
        intro z hz
        exact ((hg z (hsub hz)).differentiableAt).continuousAt.continuousWithinAt
    have hCauchy := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hρpos hdcc hgball
    have hs₀mem : s₀ ∈ ball (0:ℂ) R := by
      simp only [Metric.mem_ball, dist_zero_right]
      have : ‖s₀‖ ≤ r/4 := hs₀r
      linarith
    have hIter : iteratedDeriv 2 g s₀ = deriv logDerivDiff s₀ := by
      rw [show (2:ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
      apply Filter.EventuallyEq.deriv_eq
      filter_upwards [isOpen_ball.mem_nhds hs₀mem] with z hz
      exact (hg z hz).deriv
    rw [← hIter]
    calc ‖iteratedDeriv 2 g s₀‖ ≤ (2:ℕ).factorial * (2*M) / (r/4)^2 := hCauchy
      _ = 64 * M / r^2 := by
          have h2fac : (((2:ℕ).factorial : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
          rw [h2fac]
          field_simp
          ring
      _ = 64 * (C₈ * r * (Real.log r)^2 + K) / r^2 := by rw [hMdef]
  -- the limit
  have hderiv0 : ∀ s₀ : ℂ, deriv logDerivDiff s₀ = 0 := by
    intro s₀
    have hlim : Filter.Tendsto
        (fun r : ℝ => 64 * (C₈ * r * (Real.log r)^2 + K) / r^2)
        Filter.atTop (nhds 0) := by
      have hlog2 : Filter.Tendsto (fun r : ℝ => (Real.log r)^2 / r) Filter.atTop (nhds 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
      have hinv : Filter.Tendsto (fun r : ℝ => 1 / r) Filter.atTop (nhds 0) := by
        simpa [one_div] using tendsto_inv_atTop_zero
      have hinv2 : Filter.Tendsto (fun r : ℝ => 1 / r^2) Filter.atTop (nhds 0) := by
        have h2 := hinv.mul hinv
        rw [mul_zero] at h2
        apply h2.congr
        intro R
        ring
      have hsum : Filter.Tendsto
          (fun r : ℝ => (64*C₈) * ((Real.log r)^2 / r) + (64*K) * (1/r^2))
          Filter.atTop (nhds 0) := by
        have h1 := hlog2.const_mul (64*C₈)
        have h2 := hinv2.const_mul (64*K)
        have := h1.add h2
        simpa using this
      apply hsum.congr'
      filter_upwards [Filter.eventually_ge_atTop (1:ℝ)] with r hr
      have hrpos : (0:ℝ) < r := by linarith
      field_simp
    have hev : ∀ᶠ r : ℝ in Filter.atTop,
        ‖deriv logDerivDiff s₀‖ ≤ 64 * (C₈ * r * (Real.log r)^2 + K) / r^2 := by
      filter_upwards [Filter.eventually_ge_atTop (max 2 (4*‖s₀‖))] with r hr
      have h1 : (2:ℝ) ≤ r := le_trans (le_max_left _ _) hr
      have h2 : ‖s₀‖ ≤ r/4 := by
        have := le_trans (le_max_right _ _) hr
        linarith
      exact hcore s₀ r h1 h2
    have hge := ge_of_tendsto hlim hev
    have hn := norm_nonneg (deriv logDerivDiff s₀)
    have : ‖deriv logDerivDiff s₀‖ = 0 := le_antisymm hge hn
    exact norm_eq_zero.mp this
  -- constancy
  refine ⟨logDerivDiff 0, fun s => ?_⟩
  have hfd : ∀ x : ℂ, fderiv ℂ logDerivDiff x = 0 := by
    intro x
    have h0 : HasDerivAt logDerivDiff 0 x := by
      have := (hHd x).hasDerivAt
      rwa [hderiv0 x] at this
    have := h0.hasFDerivAt.fderiv
    simpa using this
  exact is_const_of_fderiv_eq_zero hHd hfd s 0

/-- **Step 4 — the Hadamard factorization of ξ.** Fill route: ξ/xiProduct
is entire and zero-free (the orders cancel by construction), so it has a
global logarithm (ℂ is simply connected); Borel–Carathéodory (imported
with `Xi.lean`) + `xi_growth` bound the log by `O(‖s‖ log ‖s‖)`, and
Liouville forces it to be a polynomial of degree ≤ 1. -/
private theorem xi_eq_exp_mul_xiProduct :
    ∃ A B : ℂ, ∀ s : ℂ, xi s = cexp (A + B * s) * xiProduct s :=
  xi_eq_exp_mul_xiProduct_of_const
    (logDerivDiff_const_of_good_growth xiQuotient_growth_on_good_balls)

/-- **S4′ given S4**: the factorization hands the log-derivative form through the
proved engine lemma. -/
private lemma logDeriv_xi_eq_add_tsum_of_factorization
    (hS4 : ∃ A B : ℂ, ∀ s : ℂ, xi s = Complex.exp (A + B * s) * xiProduct s) :
    ∃ B : ℂ, ∀ s : ℂ, xi s ≠ 0 →
      logDeriv xi s
        = B + ∑' u : XiZeros,
            ((xiDivisor u.val : ℂ) * (1 / (s - u.val) + 1 / u.val)) := by
  obtain ⟨A, B, hAB⟩ := hS4
  refine ⟨B, fun s hs => ?_⟩
  have hPne : xiProduct s ≠ 0 := xiProduct_ne_zero hs
  have hfun : xi = fun z => Complex.exp (A + B * z) * xiProduct z := funext hAB
  have h1 : logDeriv xi s = B + logDeriv xiProduct s := by
    conv_lhs => rw [hfun]
    rw [logDeriv_mul (f := fun z => Complex.exp (A + B * z)) (g := xiProduct) s
      (Complex.exp_ne_zero _) hPne (by fun_prop) (xiProduct_differentiable s)]
    congr 1
    have hcomp : (fun z : ℂ => Complex.exp (A + B * z))
        = fun z => Complex.exp A * Complex.exp (B * z) := by
      funext z
      rw [← Complex.exp_add]
    rw [hcomp, logDeriv_const_mul s (Complex.exp A) (Complex.exp_ne_zero A),
      logDeriv_exp_mul]
  rw [h1, logDeriv_xiProduct hs]

/-- **Step 4′ — the log-derivative form** (what the explicit formula on
windows consumes): away from the zeros,
`ξ′/ξ(s) = B + Σ_ρ m_ρ·(1/(s−ρ) + 1/ρ)`. Fill route: Mathlib's
`logDeriv_tprod_eq_tsum` at S3b, plus the per-factor computation
`logDeriv (E₁(·/ρ)^m) s = m·(1/(s−ρ) + 1/ρ)`. -/
private theorem logDeriv_xi_eq_add_tsum :
    ∃ B : ℂ, ∀ s : ℂ, xi s ≠ 0 →
      logDeriv xi s
        = B + ∑' u : XiZeros,
            ((xiDivisor u.val : ℂ) * (1 / (s - u.val) + 1 / u.val)) :=
  logDeriv_xi_eq_add_tsum_of_factorization xi_eq_exp_mul_xiProduct

end RH.Thesis.Xi

end

section

namespace RH.Thesis

open Complex ExplicitFormulaWindows Xi

/-- **ξ's functional equation**: `ξ(1 − s) = ξ(s)`. Mathlib's
`completedRiemannZeta₀_one_sub` carries the reflection on `Λ₀`; the prefactor
matches because `(1 − s)((1 − s) − 1) = s(s − 1)`. -/
private theorem xi_one_sub (s : ℂ) : xi (1 - s) = xi s := by
  unfold xi
  rw [completedRiemannZeta₀_one_sub s]
  ring

/-- **The log-derivative flips sign under `s ↦ 1 − s`**:
`logDeriv ξ(1 − s) = −logDeriv ξ(s)`. From `ξ(1 − s) = ξ(s)`, the chain rule gives
`ξ′(1 − s) = −ξ′(s)`, and dividing by the equal values transfers the sign. -/
private theorem logDeriv_xi_one_sub (s : ℂ) : logDeriv xi (1 - s) = - logDeriv xi s := by
  have hderiv : deriv xi (1 - s) = - deriv xi s := by
    have h1 : HasDerivAt xi (deriv xi (1 - s)) (1 - s) :=
      (xi_differentiable (1 - s)).hasDerivAt
    have hcomp : HasDerivAt (fun z : ℂ => (1 : ℂ) - z) (-1) s := by
      exact ((hasDerivAt_const s (1 : ℂ)).sub (hasDerivAt_id s)).congr_deriv (by simp)
    have h2 : HasDerivAt (fun z : ℂ => xi (1 - z)) (deriv xi (1 - s) * (-1)) s :=
      h1.comp s hcomp
    have hfun : (fun z : ℂ => xi (1 - z)) = xi := funext (fun z => xi_one_sub z)
    rw [hfun] at h2
    have h3 : HasDerivAt xi (deriv xi s) s := (xi_differentiable s).hasDerivAt
    have heq := h2.unique h3
    linear_combination -heq
  rw [logDeriv_apply, logDeriv_apply, hderiv, xi_one_sub s]
  ring

end RH.Thesis

end

section

namespace RH.Thesis.ArchWeld

open Complex

/-- The Γℝ-factor is differentiable where `Re s > 0`. -/
private lemma differentiableAt_Gammaℝ {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ Gammaℝ s := by
  have h2 : ∀ m : ℕ, s / 2 ≠ -m := by
    intro m h
    have : (s / 2).re = (-(m : ℂ)).re := by rw [h]
    simp only [div_ofNat_re, neg_re, natCast_re] at this
    have : s.re / 2 > 0 := by positivity
    simp_all
    linarith
  have hpow : DifferentiableAt ℂ (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) s :=
    DifferentiableAt.const_cpow (by fun_prop)
      (Or.inl (by exact_mod_cast Real.pi_ne_zero))
  have hgamma : DifferentiableAt ℂ (fun z : ℂ => Gamma (z / 2)) s := by
    have := Complex.differentiableAt_Gamma (s / 2) h2
    exact this.comp s (by fun_prop)
  have : DifferentiableAt ℂ
      (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2) * Gamma (z / 2)) s := hpow.mul hgamma
  exact this.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z => (Gammaℝ_def z))

/-- **The log-derivative of the completed-zeta Γ-factor**:
`logDeriv Γℝ(s) = −(log π)/2 + ψ(s/2)/2` for `Re s > 0`. -/
private theorem logDeriv_Gammaℝ {s : ℂ} (hs : 0 < s.re) :
    logDeriv Gammaℝ s = -(Real.log Real.pi) / 2 + digamma (s / 2) / 2 := by
  have h2 : ∀ m : ℕ, s / 2 ≠ -m := by
    intro m h
    have : (s / 2).re = (-(m : ℂ)).re := by rw [h]
    simp only [div_ofNat_re, neg_re, natCast_re] at this
    have : s.re / 2 > 0 := by positivity
    simp_all
    linarith
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  -- logDeriv of the power factor: π^(−s/2) = exp((−s/2)·log π).
  have hpow_eq : (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2))
      = fun z : ℂ => cexp ((-z / 2) * Complex.log Real.pi) := by
    funext z
    rw [cpow_def_of_ne_zero hπ]
    ring_nf
  have hpow_logDeriv : logDeriv (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) s
      = -(Complex.log Real.pi) / 2 := by
    rw [hpow_eq, logDeriv_apply]
    have hlin : HasDerivAt (fun z : ℂ => -z / 2 * Complex.log Real.pi)
        (-1 / 2 * Complex.log Real.pi) s := by
      simpa using (((hasDerivAt_id s).neg.div_const 2).mul_const (Complex.log Real.pi))
    rw [hlin.cexp.deriv]
    have hne : cexp (-s / 2 * Complex.log Real.pi) ≠ 0 := Complex.exp_ne_zero _
    field_simp
  -- logDeriv of the Gamma factor via the chain rule.
  have hgamma_logDeriv : logDeriv (fun z : ℂ => Gamma (z / 2)) s
      = digamma (s / 2) / 2 := by
    have hcomp : (fun z : ℂ => Gamma (z / 2)) = Gamma ∘ (fun z : ℂ => z / 2) := rfl
    have hstep := logDeriv_comp (f := Gamma) (g := fun z : ℂ => z / 2) (x := s)
      (Complex.differentiableAt_Gamma _ h2) (by fun_prop)
    rw [hcomp, hstep, ← Complex.digamma_def]
    have hderiv : deriv (fun z : ℂ => z / 2) s = 1 / 2 := by
      simp
    rw [hderiv]
    ring
  -- Assemble via logDeriv_mul.
  have hGne : Gamma (s / 2) ≠ 0 := Complex.Gamma_ne_zero h2
  have hPne : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := by
    rw [cpow_def_of_ne_zero hπ]
    exact Complex.exp_ne_zero _
  have hGdiff : DifferentiableAt ℂ (fun z : ℂ => Gamma (z / 2)) s :=
    (Complex.differentiableAt_Gamma _ h2).comp s (by fun_prop)
  have hPdiff : DifferentiableAt ℂ (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) s :=
    DifferentiableAt.const_cpow (by fun_prop) (Or.inl hπ)
  have hfun : Gammaℝ = fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2) * Gamma (z / 2) :=
    funext Gammaℝ_def
  rw [hfun, logDeriv_mul s hPne hGne hPdiff hGdiff, hpow_logDeriv, hgamma_logDeriv]
  have hlog : Complex.log Real.pi = (Real.log Real.pi : ℂ) := by
    rw [Complex.ofReal_log Real.pi_pos.le]
  rw [hlog]

/-- **THE ARCH WELD**: the window form's archimedean kernel is twice the
real part of the Γ-factor's log-derivative on the critical line —
`archKernel τ = 2·Re(logDeriv Γℝ(½ + iτ))`. -/
private theorem archKernel_eq_two_re_logDeriv_Gammaℝ (τ : ℝ) :
    archKernel τ = 2 * (logDeriv Gammaℝ (1 / 2 + τ * I)).re := by
  have hre : (0 : ℝ) < (1 / 2 + (τ : ℂ) * I).re := by
    simp [Complex.add_re, Complex.mul_re]
  rw [logDeriv_Gammaℝ hre]
  have harg : (1 / 2 + (τ : ℂ) * I) / 2 = 1 / 4 + (τ : ℂ) / 2 * I := by ring
  rw [harg]
  unfold archKernel
  simp only [Complex.add_re, Complex.neg_re, Complex.div_ofNat_re, Complex.ofReal_re]
  ring_nf

end RH.Thesis.ArchWeld

end

section

namespace RH.Thesis.GuinandWeil

open RH.Thesis MeasureTheory Filter
open RH.Thesis.ExplicitFormulaWindows

/-- One integration-by-parts step against the oscillatory kernel `e^{iτw}`:
for a `C¹`, compactly supported `F` with derivative `F'` (also continuous and
compactly supported) and `τ ≠ 0`, the oscillatory integral of `F` equals
`-(1/(iτ))` times that of `F'`. Boundary terms vanish since `F` is compactly
supported (the `_of_integrable` IBP: three compact-support integrabilities in
place of the boundary limits). -/
private lemma ibp_step (F F' : ℝ → ℂ) (τ : ℝ) (hτ : τ ≠ 0)
    (hF : ∀ w, HasDerivAt F (F' w) w)
    (hFco : Continuous F) (hF'co : Continuous F')
    (hFcs : HasCompactSupport F) (hF'cs : HasCompactSupport F') :
    (∫ w : ℝ, F w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I))
      = -(1 / ((τ : ℂ) * Complex.I)) *
          ∫ w : ℝ, F' w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I) := by
  have hτI : (τ : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hτ) Complex.I_ne_zero
  have hexpcont : Continuous (fun w : ℝ => Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)) := by
    apply Complex.continuous_exp.comp; fun_prop
  set v : ℝ → ℂ := fun w => Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I) / ((τ : ℂ) * Complex.I)
    with hvdef
  have hvcont : Continuous v := hexpcont.div_const _
  have hv : ∀ w : ℝ, HasDerivAt v (Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)) w := by
    intro w
    have hinner : HasDerivAt (fun w : ℝ => (τ : ℂ) * (w : ℂ) * Complex.I)
        ((τ : ℂ) * Complex.I) w := by
      have h1 : HasDerivAt (fun w : ℝ => (w : ℂ)) (1 : ℂ) w := (hasDerivAt_id w).ofReal_comp
      simpa using (h1.const_mul (τ : ℂ)).mul_const Complex.I
    have hdiv := (hinner.cexp).div_const ((τ : ℂ) * Complex.I)
    rwa [mul_div_assoc, div_self hτI, mul_one] at hdiv
  have int1 : Integrable (fun w : ℝ => F w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)) :=
    (hFco.mul hexpcont).integrable_of_hasCompactSupport hFcs.mul_right
  have int2 : Integrable (fun w : ℝ => F' w * v w) :=
    (hF'co.mul hvcont).integrable_of_hasCompactSupport hF'cs.mul_right
  have int3 : Integrable (fun w : ℝ => F w * v w) :=
    (hFco.mul hvcont).integrable_of_hasCompactSupport hFcs.mul_right
  have key : (∫ w : ℝ, F' w * v w)
      = (1 / ((τ : ℂ) * Complex.I)) *
          ∫ w : ℝ, F' w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I) := by
    have hpt : (fun w : ℝ => F' w * v w)
        = fun w => (1 / ((τ : ℂ) * Complex.I)) *
            (F' w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)) := by
      funext w; simp only [hvdef]; ring
    rw [hpt, MeasureTheory.integral_const_mul]
  rw [integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ => hF x) (fun x _ => hv x) int1 int2 int3, key]
  ring

/-- Product rule for `P(w)·e^{cw}`: the derivative is `(P'(w) + c·P(w))·e^{cw}`.
The building block for the `C²` derivative ladder of `h = (g:ℂ)·e^{(σ-½)w}`. -/
private lemma deriv_Pcexp (c : ℂ) (P P' : ℝ → ℂ) (hP : ∀ w, HasDerivAt P (P' w) w) (w : ℝ) :
    HasDerivAt (fun w : ℝ => P w * Complex.exp (c * (w : ℂ)))
      ((P' w + c * P w) * Complex.exp (c * (w : ℂ))) w := by
  have e2 : HasDerivAt (fun w : ℝ => Complex.exp (c * (w : ℂ)))
      (Complex.exp (c * (w : ℂ)) * c) w := by
    have hinner : HasDerivAt (fun w : ℝ => c * (w : ℂ)) c w := by
      simpa using ((hasDerivAt_id w).ofReal_comp).const_mul c
    exact hinner.cexp
  have hm := (hP w).mul e2
  have hcalc : P' w * Complex.exp (c * (w : ℂ)) + P w * (Complex.exp (c * (w : ℂ)) * c)
      = (P' w + c * P w) * Complex.exp (c * (w : ℂ)) := by ring
  rwa [hcalc] at hm

/-- **W3 stage 1 — vertical-line decay**: on every vertical line the window
transform decays quadratically, by double integration by parts (windows are
smooth with compact support, so boundary terms die and two derivatives buy
`τ⁻²`). -/
private lemma mellinWindow_decay (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) (σ : ℝ) :
    ∃ C : ℝ, ∀ τ : ℝ,
      ‖mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ C / (1 + τ^2) := by
  -- Smoothness ladder: g is `C^∞`, so `g`, `deriv g` are differentiable and
  -- `g`, `deriv g`, `deriv (deriv g)` are continuous.
  obtain ⟨hg_diff, hdg_C⟩ := contDiff_infty_iff_deriv.mp hg.smooth
  obtain ⟨hdg_diff, hddg_C⟩ := contDiff_infty_iff_deriv.mp hdg_C
  have hg_cont : Continuous g := hg.smooth.continuous
  have hdg_cont : Continuous (deriv g) := hdg_C.continuous
  have hddg_cont : Continuous (deriv (deriv g)) := hddg_C.continuous
  have hg_hasDeriv : ∀ w : ℝ, HasDerivAt g (deriv g w) w := fun w => (hg_diff w).hasDerivAt
  have hdg_hasDeriv : ∀ w : ℝ, HasDerivAt (deriv g) (deriv (deriv g) w) w :=
    fun w => (hdg_diff w).hasDerivAt
  -- Compact support of g (window support ⊆ a compact box).
  have hgcs : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact
      (K := Set.Icc (-(Real.log x / 2)) (Real.log x / 2)) isCompact_Icc
    intro w hw
    rw [Set.mem_Icc]
    exact abs_le.mp (not_lt.mp fun h => (Function.mem_support.mp hw) (hg.support w h))
  set c : ℂ := (σ : ℂ) - 1 / 2 with hcdef
  -- The dressed window `h = (g:ℂ)·e^{cw}` and its first two derivatives.
  set h : ℝ → ℂ := fun w => (g w : ℂ) * Complex.exp (c * (w : ℂ)) with hh
  set h1 : ℝ → ℂ := fun w => (((deriv g w : ℝ) : ℂ) + c * (g w : ℂ)) * Complex.exp (c * (w : ℂ))
    with hh1
  set h2 : ℝ → ℂ := fun w =>
      ((((deriv (deriv g) w : ℝ) : ℂ) + c * ((deriv g w : ℝ) : ℂ)) + c * (((deriv g w : ℝ) : ℂ) + c * (g w : ℂ)))
        * Complex.exp (c * (w : ℂ)) with hh2
  have hcexpc : Continuous (fun w : ℝ => Complex.exp (c * (w : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  -- Continuity of h, h1, h2.
  have hh_cont : Continuous h := by
    rw [hh]; exact (Complex.continuous_ofReal.comp hg_cont).mul hcexpc
  have hh1_cont : Continuous h1 := by
    rw [hh1]
    exact ((Complex.continuous_ofReal.comp hdg_cont).add
      (continuous_const.mul (Complex.continuous_ofReal.comp hg_cont))).mul hcexpc
  have hh2_cont : Continuous h2 := by
    rw [hh2]
    have cA : Continuous (fun w : ℝ => ((deriv (deriv g) w : ℝ) : ℂ) + c * ((deriv g w : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.comp hddg_cont).add
        (continuous_const.mul (Complex.continuous_ofReal.comp hdg_cont))
    have cB : Continuous (fun w : ℝ => ((deriv g w : ℝ) : ℂ) + c * (g w : ℂ)) :=
      (Complex.continuous_ofReal.comp hdg_cont).add
        (continuous_const.mul (Complex.continuous_ofReal.comp hg_cont))
    exact (cA.add (continuous_const.mul cB)).mul hcexpc
  -- Derivative chain: h' = h1, h1' = h2.
  have hderiv_h : ∀ w : ℝ, HasDerivAt h (h1 w) w := by
    intro w
    rw [hh, hh1]
    exact deriv_Pcexp c (fun w => (g w : ℂ)) (fun w => ((deriv g w : ℝ) : ℂ))
      (fun w => (hg_hasDeriv w).ofReal_comp) w
  have hderiv_h1 : ∀ w : ℝ, HasDerivAt h1 (h2 w) w := by
    intro w
    rw [hh1, hh2]
    exact deriv_Pcexp c (fun w => ((deriv g w : ℝ) : ℂ) + c * (g w : ℂ))
      (fun w => ((deriv (deriv g) w : ℝ) : ℂ) + c * ((deriv g w : ℝ) : ℂ))
      (fun w => ((hdg_hasDeriv w).ofReal_comp).add (((hg_hasDeriv w).ofReal_comp).const_mul c)) w
  -- Compact support of h, h1, h2, all supported inside `tsupport g`.
  have hzero : ∀ w : ℝ, w ∉ tsupport g →
      g w = 0 ∧ deriv g w = 0 ∧ deriv (deriv g) w = 0 := by
    have htdg : tsupport (deriv g) ⊆ tsupport g :=
      closure_minimal support_deriv_subset isClosed_closure
    intro w hw
    refine ⟨image_eq_zero_of_notMem_tsupport hw, ?_, ?_⟩
    · by_contra hne
      exact hw (support_deriv_subset (Function.mem_support.mpr hne))
    · by_contra hne
      exact hw (htdg (support_deriv_subset (Function.mem_support.mpr hne)))
  have hh_cs : HasCompactSupport h := by
    apply HasCompactSupport.of_support_subset_isCompact hgcs
    intro w hw
    by_contra hc
    obtain ⟨hg0, _, _⟩ := hzero w hc
    exact hw (by rw [hh]; simp [hg0])
  have hh1_cs : HasCompactSupport h1 := by
    apply HasCompactSupport.of_support_subset_isCompact hgcs
    intro w hw
    by_contra hc
    obtain ⟨hg0, hdg0, _⟩ := hzero w hc
    exact hw (by rw [hh1]; simp [hg0, hdg0])
  have hh2_cs : HasCompactSupport h2 := by
    apply HasCompactSupport.of_support_subset_isCompact hgcs
    intro w hw
    by_contra hc
    obtain ⟨hg0, hdg0, hddg0⟩ := hzero w hc
    exact hw (by rw [hh2]; simp [hg0, hdg0, hddg0])
  -- The window transform on the vertical line is the oscillatory integral of h.
  have hmw : ∀ τ : ℝ, mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I)
      = ∫ w : ℝ, h w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I) := by
    intro τ
    unfold mellinWindow
    congr 1
    funext w
    simp only [hh]
    have hexp : ((σ : ℂ) + (τ : ℂ) * Complex.I - 1 / 2) * (w : ℂ)
        = c * (w : ℂ) + (τ : ℂ) * (w : ℂ) * Complex.I := by rw [hcdef]; ring
    rw [hexp, Complex.exp_add]
    ring
  refine ⟨2 * (∫ w : ℝ, ‖h w‖) + 2 * (∫ w : ℝ, ‖h2 w‖), fun τ => ?_⟩
  rw [hmw τ]
  -- Per-τ analytic facts.
  have hnorm1 : ∀ w : ℝ, ‖Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖ = 1 := by
    intro w
    rw [show (τ : ℂ) * (w : ℂ) * Complex.I = ((τ * w : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (τ * w)
  have hnormτI : ‖(τ : ℂ) * Complex.I‖ = |τ| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hconst : ∀ X : ℂ,
      ‖-(1 / ((τ : ℂ) * Complex.I)) * (-(1 / ((τ : ℂ) * Complex.I)) * X)‖ = (1 / τ ^ 2) * ‖X‖ := by
    intro X
    have h1n : ‖(1 : ℂ) / ((τ : ℂ) * Complex.I)‖ = 1 / |τ| := by
      rw [norm_div, norm_one, hnormτI]
    rw [norm_mul, norm_neg, norm_mul, norm_neg, h1n, ← mul_assoc]
    congr 1
    rw [div_mul_div_comm, one_mul, ← sq, sq_abs]
  have hIh_nonneg : 0 ≤ ∫ w : ℝ, ‖h w‖ := integral_nonneg (fun w => norm_nonneg _)
  have hIh2_nonneg : 0 ≤ ∫ w : ℝ, ‖h2 w‖ := integral_nonneg (fun w => norm_nonneg _)
  -- Flat bound (all τ) and the τ⁻² bound (τ ≠ 0).
  have hflat : ‖∫ w : ℝ, h w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖
      ≤ ∫ w : ℝ, ‖h w‖ := by
    calc ‖∫ w : ℝ, h w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖
        ≤ ∫ w : ℝ, ‖h w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ w : ℝ, ‖h w‖ := by congr 1; funext w; rw [norm_mul, hnorm1 w, mul_one]
  have htau2 : τ ≠ 0 → ‖∫ w : ℝ, h w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖
      ≤ (1 / τ ^ 2) * ∫ w : ℝ, ‖h2 w‖ := by
    intro hτ
    rw [ibp_step h h1 τ hτ hderiv_h hh_cont hh1_cont hh_cs hh1_cs,
      ibp_step h1 h2 τ hτ hderiv_h1 hh1_cont hh2_cont hh1_cs hh2_cs, hconst]
    have hb : ‖∫ w : ℝ, h2 w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖ ≤ ∫ w : ℝ, ‖h2 w‖ := by
      calc ‖∫ w : ℝ, h2 w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖
          ≤ ∫ w : ℝ, ‖h2 w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖ :=
            norm_integral_le_integral_norm _
        _ = ∫ w : ℝ, ‖h2 w‖ := by congr 1; funext w; rw [norm_mul, hnorm1 w, mul_one]
    gcongr
  -- Assemble: `‖I‖·(1+τ²) = ‖I‖ + ‖I‖·τ² ≤ 2∫‖h‖ + 2∫‖h₂‖ = C`.
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + τ ^ 2)]
  have e1 : ‖∫ w : ℝ, h w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖
      ≤ 2 * ∫ w : ℝ, ‖h w‖ := by linarith [hflat, hIh_nonneg]
  have e2 : ‖∫ w : ℝ, h w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖ * τ ^ 2
      ≤ 2 * ∫ w : ℝ, ‖h2 w‖ := by
    rcases eq_or_ne τ 0 with h0 | h0
    · rw [h0, show (0 : ℝ) ^ 2 = 0 by norm_num, mul_zero]; linarith [hIh2_nonneg]
    · have hb := htau2 h0
      calc ‖∫ w : ℝ, h w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖ * τ ^ 2
          ≤ ((1 / τ ^ 2) * ∫ w : ℝ, ‖h2 w‖) * τ ^ 2 :=
            mul_le_mul_of_nonneg_right hb (by positivity)
        _ = ∫ w : ℝ, ‖h2 w‖ := by
            rw [mul_comm, ← mul_assoc, mul_one_div, div_self (pow_ne_zero 2 h0), one_mul]
        _ ≤ 2 * ∫ w : ℝ, ‖h2 w‖ := by linarith [hIh2_nonneg]
  have expand : ‖∫ w : ℝ, h w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖ * (1 + τ ^ 2)
      = ‖∫ w : ℝ, h w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖
        + ‖∫ w : ℝ, h w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖ * τ ^ 2 := by ring
  rw [expand]
  linarith [e1, e2]

open RH.Thesis MeasureTheory Filter
open RH.Thesis.ExplicitFormulaWindows

/-- Local re-derivation of the private `ibp_step`: one integration-by-parts step
against `e^{iτw}`. -/
private lemma ibp_step2 (F F' : ℝ → ℂ) (τ : ℝ) (hτ : τ ≠ 0)
    (hF : ∀ w, HasDerivAt F (F' w) w)
    (hFco : Continuous F) (hF'co : Continuous F')
    (hFcs : HasCompactSupport F) (hF'cs : HasCompactSupport F') :
    (∫ w : ℝ, F w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I))
      = -(1 / ((τ : ℂ) * Complex.I)) *
          ∫ w : ℝ, F' w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I) := by
  have hτI : (τ : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hτ) Complex.I_ne_zero
  have hexpcont : Continuous (fun w : ℝ => Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)) := by
    apply Complex.continuous_exp.comp; fun_prop
  set v : ℝ → ℂ := fun w => Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I) / ((τ : ℂ) * Complex.I)
    with hvdef
  have hvcont : Continuous v := hexpcont.div_const _
  have hv : ∀ w : ℝ, HasDerivAt v (Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)) w := by
    intro w
    have hinner : HasDerivAt (fun w : ℝ => (τ : ℂ) * (w : ℂ) * Complex.I)
        ((τ : ℂ) * Complex.I) w := by
      have h1 : HasDerivAt (fun w : ℝ => (w : ℂ)) (1 : ℂ) w := (hasDerivAt_id w).ofReal_comp
      simpa using (h1.const_mul (τ : ℂ)).mul_const Complex.I
    have hdiv := (hinner.cexp).div_const ((τ : ℂ) * Complex.I)
    rwa [mul_div_assoc, div_self hτI, mul_one] at hdiv
  have int1 : Integrable (fun w : ℝ => F w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)) :=
    (hFco.mul hexpcont).integrable_of_hasCompactSupport hFcs.mul_right
  have int2 : Integrable (fun w : ℝ => F' w * v w) :=
    (hF'co.mul hvcont).integrable_of_hasCompactSupport hF'cs.mul_right
  have int3 : Integrable (fun w : ℝ => F w * v w) :=
    (hFco.mul hvcont).integrable_of_hasCompactSupport hFcs.mul_right
  have key : (∫ w : ℝ, F' w * v w)
      = (1 / ((τ : ℂ) * Complex.I)) *
          ∫ w : ℝ, F' w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I) := by
    have hpt : (fun w : ℝ => F' w * v w)
        = fun w => (1 / ((τ : ℂ) * Complex.I)) *
            (F' w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)) := by
      funext w; simp only [hvdef]; ring
    rw [hpt, MeasureTheory.integral_const_mul]
  rw [integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ => hF x) (fun x _ => hv x) int1 int2 int3, key]
  ring

/-- Abstract `C²` decay: for `F` with continuous compactly supported derivative
ladder `F → F1 → F2`, the oscillatory integral decays like `1/(1+τ²)` with the
explicit constant `2∫‖F‖ + 2∫‖F2‖`. -/
private lemma osc_decay_C2 (F F1 F2 : ℝ → ℂ)
    (hFco : Continuous F) (hF1co : Continuous F1) (hF2co : Continuous F2)
    (hFcs : HasCompactSupport F) (hF1cs : HasCompactSupport F1) (hF2cs : HasCompactSupport F2)
    (hd1 : ∀ w, HasDerivAt F (F1 w) w) (hd2 : ∀ w, HasDerivAt F1 (F2 w) w) (τ : ℝ) :
    ‖∫ w : ℝ, F w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖
      ≤ (2 * (∫ w : ℝ, ‖F w‖) + 2 * (∫ w : ℝ, ‖F2 w‖)) / (1 + τ ^ 2) := by
  have hnorm1 : ∀ w : ℝ, ‖Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖ = 1 := by
    intro w
    rw [show (τ : ℂ) * (w : ℂ) * Complex.I = ((τ * w : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (τ * w)
  have hnormτI : ‖(τ : ℂ) * Complex.I‖ = |τ| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hconst : ∀ X : ℂ,
      ‖-(1 / ((τ : ℂ) * Complex.I)) * (-(1 / ((τ : ℂ) * Complex.I)) * X)‖ = (1 / τ ^ 2) * ‖X‖ := by
    intro X
    have h1n : ‖(1 : ℂ) / ((τ : ℂ) * Complex.I)‖ = 1 / |τ| := by
      rw [norm_div, norm_one, hnormτI]
    rw [norm_mul, norm_neg, norm_mul, norm_neg, h1n, ← mul_assoc]
    congr 1
    rw [div_mul_div_comm, one_mul, ← sq, sq_abs]
  have hIh_nonneg : 0 ≤ ∫ w : ℝ, ‖F w‖ := integral_nonneg (fun w => norm_nonneg _)
  have hIh2_nonneg : 0 ≤ ∫ w : ℝ, ‖F2 w‖ := integral_nonneg (fun w => norm_nonneg _)
  have hflat : ‖∫ w : ℝ, F w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖
      ≤ ∫ w : ℝ, ‖F w‖ := by
    calc ‖∫ w : ℝ, F w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖
        ≤ ∫ w : ℝ, ‖F w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ w : ℝ, ‖F w‖ := by congr 1; funext w; rw [norm_mul, hnorm1 w, mul_one]
  have htau2 : τ ≠ 0 → ‖∫ w : ℝ, F w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖
      ≤ (1 / τ ^ 2) * ∫ w : ℝ, ‖F2 w‖ := by
    intro hτ
    rw [ibp_step2 F F1 τ hτ hd1 hFco hF1co hFcs hF1cs,
      ibp_step2 F1 F2 τ hτ hd2 hF1co hF2co hF1cs hF2cs, hconst]
    have hb : ‖∫ w : ℝ, F2 w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖ ≤ ∫ w : ℝ, ‖F2 w‖ := by
      calc ‖∫ w : ℝ, F2 w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖
          ≤ ∫ w : ℝ, ‖F2 w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖ :=
            norm_integral_le_integral_norm _
        _ = ∫ w : ℝ, ‖F2 w‖ := by congr 1; funext w; rw [norm_mul, hnorm1 w, mul_one]
    gcongr
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + τ ^ 2)]
  have e1 : ‖∫ w : ℝ, F w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖
      ≤ 2 * ∫ w : ℝ, ‖F w‖ := by linarith [hflat, hIh_nonneg]
  have e2 : ‖∫ w : ℝ, F w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖ * τ ^ 2
      ≤ 2 * ∫ w : ℝ, ‖F2 w‖ := by
    rcases eq_or_ne τ 0 with h0 | h0
    · rw [h0, show (0 : ℝ) ^ 2 = 0 by norm_num, mul_zero]; linarith [hIh2_nonneg]
    · have hb := htau2 h0
      calc ‖∫ w : ℝ, F w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖ * τ ^ 2
          ≤ ((1 / τ ^ 2) * ∫ w : ℝ, ‖F2 w‖) * τ ^ 2 :=
            mul_le_mul_of_nonneg_right hb (by positivity)
        _ = ∫ w : ℝ, ‖F2 w‖ := by
            rw [mul_comm, ← mul_assoc, mul_one_div, div_self (pow_ne_zero 2 h0), one_mul]
        _ ≤ 2 * ∫ w : ℝ, ‖F2 w‖ := by linarith [hIh2_nonneg]
  have expand : ‖∫ w : ℝ, F w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖ * (1 + τ ^ 2)
      = ‖∫ w : ℝ, F w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖
        + ‖∫ w : ℝ, F w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖ * τ ^ 2 := by ring
  rw [expand]
  linarith [e1, e2]

/-- Local re-derivation of the private `deriv_Pcexp`: product rule for `P(w)·e^{cw}`. -/
private lemma deriv_Pcexp2 (c : ℂ) (P P' : ℝ → ℂ) (hP : ∀ w, HasDerivAt P (P' w) w) (w : ℝ) :
    HasDerivAt (fun w : ℝ => P w * Complex.exp (c * (w : ℂ)))
      ((P' w + c * P w) * Complex.exp (c * (w : ℂ))) w := by
  have e2 : HasDerivAt (fun w : ℝ => Complex.exp (c * (w : ℂ)))
      (Complex.exp (c * (w : ℂ)) * c) w := by
    have hinner : HasDerivAt (fun w : ℝ => c * (w : ℂ)) c w := by
      simpa using ((hasDerivAt_id w).ofReal_comp).const_mul c
    exact hinner.cexp
  have hm := (hP w).mul e2
  have hcalc : P' w * Complex.exp (c * (w : ℂ)) + P w * (Complex.exp (c * (w : ℂ)) * c)
      = (P' w + c * P w) * Complex.exp (c * (w : ℂ)) := by ring
  rwa [hcalc] at hm

/-- On the window support, the real exponential weight `e^{c·w}` is dominated by
`E := e^{K·L}` whenever `|c| ≤ K` and the support radius is `≤ L`. -/
private lemma exp_supp_bound (φ : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hsupp : ∀ w, L < |w| → φ w = 0)
    (c K E : ℝ) (hK : 0 ≤ K) (hc : |c| ≤ K) (hE : Real.exp (K * L) ≤ E) :
    ∀ w, ‖φ w‖ * Real.exp (c * w) ≤ E * ‖φ w‖ := by
  intro w
  rcases le_or_gt (|w|) L with hw | hw
  · have hcw : c * w ≤ K * L := by
      calc c * w ≤ |c * w| := le_abs_self _
        _ = |c| * |w| := abs_mul c w
        _ ≤ K * L := mul_le_mul hc hw (abs_nonneg _) hK
    have hexp : Real.exp (c * w) ≤ E := le_trans (Real.exp_le_exp.mpr hcw) hE
    calc ‖φ w‖ * Real.exp (c * w) ≤ ‖φ w‖ * E :=
          mul_le_mul_of_nonneg_left hexp (norm_nonneg _)
      _ = E * ‖φ w‖ := mul_comm _ _
  · rw [hsupp w hw]; simp

/-- **W3 stage 1b — decay uniform over a compact σ-interval**: one constant
serves every vertical line with real part in `[a, b]`. -/
private lemma mellinWindow_decay_uniform (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ)
    (hg : IsWindow x g) (a b : ℝ) :
    ∃ C : ℝ, ∀ σ ∈ Set.Icc a b, ∀ τ : ℝ,
      ‖mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ C / (1 + τ^2) := by
  -- σ-independent smoothness ladder of g.
  obtain ⟨hg_diff, hdg_C⟩ := contDiff_infty_iff_deriv.mp hg.smooth
  obtain ⟨hdg_diff, hddg_C⟩ := contDiff_infty_iff_deriv.mp hdg_C
  have hg_cont : Continuous g := hg.smooth.continuous
  have hdg_cont : Continuous (deriv g) := hdg_C.continuous
  have hddg_cont : Continuous (deriv (deriv g)) := hddg_C.continuous
  have hg_hasDeriv : ∀ w : ℝ, HasDerivAt g (deriv g w) w := fun w => (hg_diff w).hasDerivAt
  have hdg_hasDeriv : ∀ w : ℝ, HasDerivAt (deriv g) (deriv (deriv g) w) w :=
    fun w => (hdg_diff w).hasDerivAt
  -- Compact support ladder for g, g', g''.
  have hgcs : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact
      (K := Set.Icc (-(Real.log x / 2)) (Real.log x / 2)) isCompact_Icc
    intro w hw
    rw [Set.mem_Icc]
    exact abs_le.mp (not_lt.mp fun h => (Function.mem_support.mp hw) (hg.support w h))
  have hdgcs : HasCompactSupport (deriv g) := hgcs.deriv
  have hddgcs : HasCompactSupport (deriv (deriv g)) := hgcs.deriv.deriv
  -- Support radius facts.
  set L : ℝ := Real.log x / 2 with hLdef
  have hLnonneg : 0 ≤ L := by
    have : 0 ≤ Real.log x := Real.log_nonneg hx.le
    rw [hLdef]; linarith
  have hsupp_g : ∀ w, L < |w| → g w = 0 := hg.support
  have htsupp_g : tsupport g ⊆ Set.Icc (-L) L := by
    apply closure_minimal _ isClosed_Icc
    intro w hw
    rw [Set.mem_Icc]
    exact abs_le.mp (not_lt.mp fun h => (Function.mem_support.mp hw) (hg.support w h))
  have htdg : tsupport (deriv g) ⊆ tsupport g :=
    closure_minimal support_deriv_subset isClosed_closure
  have htddg : tsupport (deriv (deriv g)) ⊆ tsupport g :=
    (closure_minimal support_deriv_subset isClosed_closure).trans htdg
  have hsupp_dg : ∀ w, L < |w| → deriv g w = 0 := fun w hw =>
    image_eq_zero_of_notMem_tsupport (fun hmem => by
      have hin : w ∈ Set.Icc (-L) L := htsupp_g (htdg hmem)
      rw [Set.mem_Icc] at hin
      exact (not_le.mpr hw) (abs_le.mpr hin))
  have hsupp_ddg : ∀ w, L < |w| → deriv (deriv g) w = 0 := fun w hw =>
    image_eq_zero_of_notMem_tsupport (fun hmem => by
      have hin : w ∈ Set.Icc (-L) L := htsupp_g (htddg hmem)
      rw [Set.mem_Icc] at hin
      exact (not_le.mpr hw) (abs_le.mpr hin))
  have hzero : ∀ w : ℝ, w ∉ tsupport g →
      g w = 0 ∧ deriv g w = 0 ∧ deriv (deriv g) w = 0 := by
    intro w hw
    exact ⟨image_eq_zero_of_notMem_tsupport hw,
      image_eq_zero_of_notMem_tsupport (fun h => hw (htdg h)),
      image_eq_zero_of_notMem_tsupport (fun h => hw (htddg h))⟩
  -- Uniform constants over `[a, b]`.
  set K : ℝ := |a - 1/2| + |b - 1/2| with hKdef
  have hKnonneg : 0 ≤ K := by rw [hKdef]; positivity
  set E : ℝ := Real.exp (K * L) with hEdef
  -- The uniform envelope `ψ` for the second-derivative window.
  set ψ : ℝ → ℝ := fun w => ‖deriv (deriv g) w‖ + 2 * K * ‖deriv g w‖ + K ^ 2 * ‖g w‖ with hψdef
  have hψnonneg : ∀ w, 0 ≤ ψ w := by intro w; rw [hψdef]; positivity
  have hsupp_ψ : ∀ w, L < |w| → ψ w = 0 := by
    intro w hw
    simp only [hψdef]
    rw [hsupp_g w hw, hsupp_dg w hw, hsupp_ddg w hw]
    simp
  have hψcont : Continuous ψ := by
    rw [hψdef]
    exact ((hddg_cont.norm).add (continuous_const.mul hdg_cont.norm)).add
      (continuous_const.mul hg_cont.norm)
  have hψcs : HasCompactSupport ψ := by
    apply HasCompactSupport.of_support_subset_isCompact
      (K := Set.Icc (-L) L) isCompact_Icc
    intro w hw
    rw [Set.mem_Icc]
    exact abs_le.mp (not_lt.mp fun h => (Function.mem_support.mp hw) (hsupp_ψ w h))
  -- Integrability of the two real envelopes.
  have hint_gn : Integrable (fun w => ‖g w‖) :=
    (hg_cont.norm).integrable_of_hasCompactSupport hgcs.norm
  have hint_ψ : Integrable ψ := hψcont.integrable_of_hasCompactSupport hψcs
  -- The uniform constant.
  refine ⟨2 * (E * ∫ w, ‖g w‖) + 2 * (E * ∫ w, ψ w), ?_⟩
  intro σ hσ τ
  rw [Set.mem_Icc] at hσ
  obtain ⟨hσa, hσb⟩ := hσ
  have hσc : |σ - 1/2| ≤ K := by
    rw [hKdef, abs_le]
    refine ⟨?_, ?_⟩
    · nlinarith [neg_abs_le (a - 1/2), abs_nonneg (b - 1/2), hσa]
    · nlinarith [le_abs_self (b - 1/2), abs_nonneg (a - 1/2), hσb]
  -- The dressed window `h = (g:ℂ)·e^{cw}` and its first two derivatives at this `σ`.
  set c : ℂ := (σ : ℂ) - 1 / 2 with hcdef
  set h : ℝ → ℂ := fun w => (g w : ℂ) * Complex.exp (c * (w : ℂ)) with hh
  set h1 : ℝ → ℂ := fun w => (((deriv g w : ℝ) : ℂ) + c * (g w : ℂ)) * Complex.exp (c * (w : ℂ))
    with hh1
  set h2 : ℝ → ℂ := fun w =>
      ((((deriv (deriv g) w : ℝ) : ℂ) + c * ((deriv g w : ℝ) : ℂ)) +
          c * (((deriv g w : ℝ) : ℂ) + c * (g w : ℂ)))
        * Complex.exp (c * (w : ℂ)) with hh2
  have hcexpc : Continuous (fun w : ℝ => Complex.exp (c * (w : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hh_cont : Continuous h := by
    rw [hh]; exact (Complex.continuous_ofReal.comp hg_cont).mul hcexpc
  have hh1_cont : Continuous h1 := by
    rw [hh1]
    exact ((Complex.continuous_ofReal.comp hdg_cont).add
      (continuous_const.mul (Complex.continuous_ofReal.comp hg_cont))).mul hcexpc
  have hh2_cont : Continuous h2 := by
    rw [hh2]
    have cA : Continuous (fun w : ℝ => ((deriv (deriv g) w : ℝ) : ℂ) + c * ((deriv g w : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.comp hddg_cont).add
        (continuous_const.mul (Complex.continuous_ofReal.comp hdg_cont))
    have cB : Continuous (fun w : ℝ => ((deriv g w : ℝ) : ℂ) + c * (g w : ℂ)) :=
      (Complex.continuous_ofReal.comp hdg_cont).add
        (continuous_const.mul (Complex.continuous_ofReal.comp hg_cont))
    exact (cA.add (continuous_const.mul cB)).mul hcexpc
  have hderiv_h : ∀ w : ℝ, HasDerivAt h (h1 w) w := by
    intro w
    rw [hh, hh1]
    exact deriv_Pcexp2 c (fun w => (g w : ℂ)) (fun w => ((deriv g w : ℝ) : ℂ))
      (fun w => (hg_hasDeriv w).ofReal_comp) w
  have hderiv_h1 : ∀ w : ℝ, HasDerivAt h1 (h2 w) w := by
    intro w
    rw [hh1, hh2]
    exact deriv_Pcexp2 c (fun w => ((deriv g w : ℝ) : ℂ) + c * (g w : ℂ))
      (fun w => ((deriv (deriv g) w : ℝ) : ℂ) + c * ((deriv g w : ℝ) : ℂ))
      (fun w => ((hdg_hasDeriv w).ofReal_comp).add (((hg_hasDeriv w).ofReal_comp).const_mul c)) w
  have hh_cs : HasCompactSupport h := by
    apply HasCompactSupport.of_support_subset_isCompact hgcs
    intro w hw
    by_contra hc
    obtain ⟨hg0, _, _⟩ := hzero w hc
    exact hw (by rw [hh]; simp [hg0])
  have hh1_cs : HasCompactSupport h1 := by
    apply HasCompactSupport.of_support_subset_isCompact hgcs
    intro w hw
    by_contra hc
    obtain ⟨hg0, hdg0, _⟩ := hzero w hc
    exact hw (by rw [hh1]; simp [hg0, hdg0])
  have hh2_cs : HasCompactSupport h2 := by
    apply HasCompactSupport.of_support_subset_isCompact hgcs
    intro w hw
    by_contra hc
    obtain ⟨hg0, hdg0, hddg0⟩ := hzero w hc
    exact hw (by rw [hh2]; simp [hg0, hdg0, hddg0])
  have hmw : mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I)
      = ∫ w : ℝ, h w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I) := by
    unfold mellinWindow
    congr 1
    funext w
    simp only [hh]
    have hexp : ((σ : ℂ) + (τ : ℂ) * Complex.I - 1 / 2) * (w : ℂ)
        = c * (w : ℂ) + (τ : ℂ) * (w : ℂ) * Complex.I := by rw [hcdef]; ring
    rw [hexp, Complex.exp_add]
    ring
  -- Uniform pointwise domination of the norms.
  have hnexp : ∀ w : ℝ, ‖Complex.exp (c * (w : ℂ))‖ = Real.exp ((σ - 1/2) * w) := by
    intro w
    rw [show c * (w : ℂ) = (((σ - 1/2) * w : ℝ) : ℂ) by rw [hcdef]; push_cast; ring,
      Complex.norm_exp, Complex.ofReal_re]
  have hcnorm : ‖c‖ ≤ K := by
    have : ‖c‖ = |σ - 1/2| := by
      rw [show c = (((σ - 1/2 : ℝ)) : ℂ) by rw [hcdef]; push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs]
    rw [this]; exact hσc
  have hh_bd : ∀ w, ‖h w‖ ≤ E * ‖g w‖ := by
    intro w
    have : ‖h w‖ = ‖g w‖ * Real.exp ((σ - 1/2) * w) := by
      simp only [hh, norm_mul, Complex.norm_real, hnexp w]
    rw [this]
    exact exp_supp_bound g L hLnonneg hsupp_g (σ - 1/2) K E hKnonneg hσc hEdef.ge w
  have hh2_bd : ∀ w, ‖h2 w‖ ≤ E * ψ w := by
    intro w
    have hnorm2 : ‖h2 w‖ ≤ ψ w * Real.exp ((σ - 1/2) * w) := by
      simp only [hh2, norm_mul, hnexp w]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have nA := Complex.norm_real (deriv (deriv g) w)
      have nB := Complex.norm_real (deriv g w)
      have nG := Complex.norm_real (g w)
      have hcnn : 0 ≤ ‖c‖ := norm_nonneg _
      show ‖(((deriv (deriv g) w : ℝ) : ℂ) + c * ((deriv g w : ℝ) : ℂ)) +
          c * (((deriv g w : ℝ) : ℂ) + c * (g w : ℂ))‖
          ≤ ‖deriv (deriv g) w‖ + 2 * K * ‖deriv g w‖ + K ^ 2 * ‖g w‖
      calc ‖(((deriv (deriv g) w : ℝ) : ℂ) + c * ((deriv g w : ℝ) : ℂ)) +
              c * (((deriv g w : ℝ) : ℂ) + c * (g w : ℂ))‖
          ≤ ‖((deriv (deriv g) w : ℝ) : ℂ) + c * ((deriv g w : ℝ) : ℂ)‖ +
              ‖c * (((deriv g w : ℝ) : ℂ) + c * (g w : ℂ))‖ := norm_add_le _ _
        _ ≤ (‖deriv (deriv g) w‖ + ‖c‖ * ‖deriv g w‖) +
              ‖c‖ * (‖deriv g w‖ + ‖c‖ * ‖g w‖) := by
            apply add_le_add
            · calc ‖((deriv (deriv g) w : ℝ) : ℂ) + c * ((deriv g w : ℝ) : ℂ)‖
                  ≤ ‖((deriv (deriv g) w : ℝ) : ℂ)‖ + ‖c * ((deriv g w : ℝ) : ℂ)‖ :=
                    norm_add_le _ _
                _ = ‖deriv (deriv g) w‖ + ‖c‖ * ‖deriv g w‖ := by rw [norm_mul, nA, nB]
            · rw [norm_mul]
              apply mul_le_mul_of_nonneg_left _ hcnn
              calc ‖((deriv g w : ℝ) : ℂ) + c * (g w : ℂ)‖
                  ≤ ‖((deriv g w : ℝ) : ℂ)‖ + ‖c * (g w : ℂ)‖ := norm_add_le _ _
                _ = ‖deriv g w‖ + ‖c‖ * ‖g w‖ := by rw [norm_mul, nB, nG]
        _ = ‖deriv (deriv g) w‖ + 2 * (‖c‖ * ‖deriv g w‖) + (‖c‖ * ‖c‖) * ‖g w‖ := by ring
        _ ≤ ‖deriv (deriv g) w‖ + 2 * (K * ‖deriv g w‖) + (K * K) * ‖g w‖ := by
            gcongr
        _ = ‖deriv (deriv g) w‖ + 2 * K * ‖deriv g w‖ + K ^ 2 * ‖g w‖ := by ring
    refine le_trans hnorm2 ?_
    have e := exp_supp_bound ψ L hLnonneg hsupp_ψ (σ - 1/2) K E hKnonneg hσc hEdef.ge w
    rwa [Real.norm_of_nonneg (hψnonneg w)] at e
  -- Integral domination.
  have int_h_le : (∫ w, ‖h w‖) ≤ E * ∫ w, ‖g w‖ := by
    have hb : (∫ w, ‖h w‖) ≤ ∫ w, E * ‖g w‖ := by
      apply integral_mono_of_nonneg
      · filter_upwards with w using norm_nonneg _
      · exact hint_gn.const_mul E
      · filter_upwards with w using hh_bd w
    rwa [integral_const_mul] at hb
  have int_h2_le : (∫ w, ‖h2 w‖) ≤ E * ∫ w, ψ w := by
    have hb : (∫ w, ‖h2 w‖) ≤ ∫ w, E * ψ w := by
      apply integral_mono_of_nonneg
      · filter_upwards with w using norm_nonneg _
      · exact hint_ψ.const_mul E
      · filter_upwards with w using hh2_bd w
    rwa [integral_const_mul] at hb
  -- Assemble.
  rw [hmw]
  refine le_trans
    (osc_decay_C2 h h1 h2 hh_cont hh1_cont hh2_cont hh_cs hh1_cs hh2_cs hderiv_h hderiv_h1 τ) ?_
  gcongr

open RH.Thesis MeasureTheory Filter
open RH.Thesis.ExplicitFormulaWindows

/-- **Brick A1**: the window transform `mellinWindow g` is entire in `ρ`. -/
private theorem mellinWindow_differentiable (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) :
    Differentiable ℂ (mellinWindow g) := by
  have hg_cont : Continuous g := hg.smooth.continuous
  set L : ℝ := Real.log x / 2 with hLdef
  have hLnonneg : 0 ≤ L := by
    have : 0 ≤ Real.log x := Real.log_nonneg hx.le
    rw [hLdef]; linarith
  have hsupp_g : ∀ w, L < |w| → g w = 0 := hg.support
  intro s₀
  set F : ℂ → ℝ → ℂ := fun s w => (g w : ℂ) * Complex.exp ((s - 1 / 2) * (w : ℂ)) with hFdef
  set F' : ℂ → ℝ → ℂ := fun s w => (g w : ℂ) * (w : ℂ) * Complex.exp ((s - 1 / 2) * (w : ℂ))
    with hF'def
  set φ : ℝ → ℝ := fun w => w * g w with hφdef
  have hsupp_φ : ∀ w, L < |w| → φ w = 0 := by
    intro w hw; rw [hφdef]; simp [hsupp_g w hw]
  have hφcont : Continuous φ := by rw [hφdef]; exact continuous_id.mul hg_cont
  have hφcs : HasCompactSupport φ := by
    apply HasCompactSupport.of_support_subset_isCompact (K := Set.Icc (-L) L) isCompact_Icc
    intro w hw
    rw [Set.mem_Icc]
    exact abs_le.mp (not_lt.mp fun h => (Function.mem_support.mp hw) (hsupp_φ w h))
  have hFcont : ∀ s : ℂ, Continuous (F s) := by
    intro s
    rw [hFdef]
    exact (Complex.continuous_ofReal.comp hg_cont).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hF'cont : ∀ s : ℂ, Continuous (F' s) := by
    intro s
    rw [hF'def]
    exact ((Complex.continuous_ofReal.comp hg_cont).mul Complex.continuous_ofReal).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hFs0_cs : HasCompactSupport (F s₀) := by
    apply HasCompactSupport.of_support_subset_isCompact (K := Set.Icc (-L) L) isCompact_Icc
    intro w hw
    rw [Set.mem_Icc]
    refine abs_le.mp (not_lt.mp fun h => (Function.mem_support.mp hw) ?_)
    rw [hFdef]; simp [hsupp_g w h]
  have hF_int : Integrable (F s₀) := (hFcont s₀).integrable_of_hasCompactSupport hFs0_cs
  have hF_meas : ∀ᶠ s in nhds s₀, AEStronglyMeasurable (F s) volume :=
    Filter.Eventually.of_forall (fun s => (hFcont s).aestronglyMeasurable)
  have hF'_meas : AEStronglyMeasurable (F' s₀) volume := (hF'cont s₀).aestronglyMeasurable
  have hFnorm : ∀ (s : ℂ) (w : ℝ), ‖F' s w‖ = ‖φ w‖ * Real.exp ((s.re - 1 / 2) * w) := by
    intro s w
    have hre : ((s - 1 / 2) * (w : ℂ)).re = (s.re - 1 / 2) * w := by
      simp [Complex.mul_re, Complex.sub_re]
    rw [hF'def, hφdef]
    simp only
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_exp, hre, norm_mul]
    ring
  set K : ℝ := 1 + |s₀.re - 1 / 2| with hKdef
  have hKnonneg : 0 ≤ K := by rw [hKdef]; positivity
  set E : ℝ := Real.exp (K * L) with hEdef
  have hbound_integrable : Integrable (fun w => E * ‖φ w‖) :=
    (hφcont.norm.integrable_of_hasCompactSupport hφcs.norm).const_mul E
  have hcbound : ∀ s : ℂ, ‖s - s₀‖ < 1 → |s.re - 1 / 2| ≤ K := by
    intro s hs
    have hre : |s.re - s₀.re| ≤ ‖s - s₀‖ := by
      have := Complex.abs_re_le_norm (s - s₀); simpa [Complex.sub_re] using this
    rw [hKdef]
    calc |s.re - 1 / 2| = |(s.re - s₀.re) + (s₀.re - 1 / 2)| := by ring_nf
      _ ≤ |s.re - s₀.re| + |s₀.re - 1 / 2| := by
          have := norm_add_le (s.re - s₀.re) (s₀.re - 1 / 2)
          simpa [Real.norm_eq_abs] using this
      _ ≤ 1 + |s₀.re - 1 / 2| := by linarith
  have hbound : ∀ᵐ w : ℝ, ∀ s ∈ Metric.ball s₀ (1 : ℝ), ‖F' s w‖ ≤ E * ‖φ w‖ := by
    apply Filter.Eventually.of_forall
    intro w s hs
    have hcw : |s.re - 1 / 2| ≤ K := by
      apply hcbound s
      rwa [Metric.mem_ball, dist_eq_norm] at hs
    have hb := exp_supp_bound φ L hLnonneg hsupp_φ (s.re - 1 / 2) K E hKnonneg hcw hEdef.ge w
    calc ‖F' s w‖ = ‖φ w‖ * Real.exp ((s.re - 1 / 2) * w) := hFnorm s w
      _ ≤ E * ‖φ w‖ := hb
  have hderiv_all : ∀ (w : ℝ) (s : ℂ), HasDerivAt (fun s : ℂ => F s w) (F' s w) s := by
    intro w s
    have h1 : HasDerivAt (fun s : ℂ => (s - 1 / 2) * (w : ℂ)) (w : ℂ) s := by
      simpa using ((hasDerivAt_id s).sub_const (1 / 2 : ℂ)).mul_const (w : ℂ)
    have h3 := (h1.cexp).const_mul ((g w : ℝ) : ℂ)
    rw [hFdef, hF'def]
    exact h3.congr_deriv (by ring)
  have hd : Metric.ball s₀ (1 : ℝ) ∈ nhds s₀ := Metric.ball_mem_nhds s₀ one_pos
  obtain ⟨_, hHasDerivAt⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hd hF_meas hF_int hF'_meas hbound hbound_integrable
    (Filter.Eventually.of_forall (fun w s _ => hderiv_all w s))
  have hmw_eq : mellinWindow g = fun n => ∫ w : ℝ, F n w := by
    funext n; unfold mellinWindow; rw [hFdef]
  rw [hmw_eq]
  exact hHasDerivAt.differentiableAt

/-- **Brick A2**: `(mellinWindow g)² · logDeriv Gammaℝ` is differentiable at
every `s` with `Re s > 0` — `Gammaℝ` is analytic and nonvanishing there
(`ArchWeld.differentiableAt_Gammaℝ`, `Complex.Gammaℝ_ne_zero_of_re_pos`), so
`logDeriv Gammaℝ` is too (analyticity of `deriv` via `AnalyticOnNhd.deriv`),
and `mellinWindow g` is entire by Brick A1. -/
private theorem mellinWindow_mul_logDeriv_Gammaℝ_differentiableAt
    (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) (s : ℂ) (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun s => (mellinWindow g s) ^ 2 * logDeriv Complex.Gammaℝ s) s := by
  have hOpen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hDiffOn : DifferentiableOn ℂ Complex.Gammaℝ {z : ℂ | 0 < z.re} :=
    fun z hz => (RH.Thesis.ArchWeld.differentiableAt_Gammaℝ hz).differentiableWithinAt
  have hAnalytic : AnalyticOnNhd ℂ Complex.Gammaℝ {z : ℂ | 0 < z.re} :=
    hDiffOn.analyticOnNhd hOpen
  have hAnalyticDeriv : AnalyticOnNhd ℂ (deriv Complex.Gammaℝ) {z : ℂ | 0 < z.re} :=
    hAnalytic.deriv
  have hGdiff : DifferentiableAt ℂ Complex.Gammaℝ s :=
    RH.Thesis.ArchWeld.differentiableAt_Gammaℝ hs
  have hderivGdiff : DifferentiableAt ℂ (deriv Complex.Gammaℝ) s :=
    (hAnalyticDeriv s hs).differentiableAt
  have hGne : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hs
  have hlogDerivDiff : DifferentiableAt ℂ (logDeriv Complex.Gammaℝ) s :=
    hderivGdiff.div hGdiff hGne
  have hmwDiff : DifferentiableAt ℂ (mellinWindow g) s :=
    mellinWindow_differentiable x hx g hg s
  exact (hmwDiff.pow 2).mul hlogDerivDiff

end RH.Thesis.GuinandWeil

end

section

namespace RH.Thesis.GuinandWeil

open MeasureTheory Complex Real
open scoped FourierTransform RealInnerProductSpace
open RH.Thesis RH.Thesis.ExplicitFormulaWindows RH.Thesis.GuinandWeil

/-- **W3 stage 3a — the right-line atom.** Vertical Fourier inversion of the window
transform: recovering the dressed window `g(u)·e^{(σ-½)u}` from the vertical integral of
`mellinWindow` against `e^{-iτu}`.  Convention: Mathlib `𝓕 f w = ∫ v, e^{-2πi⟨v,w⟩} f v`,
so `mellinWindow g (σ+iτ) = 𝓕 h (-τ/2π)` with `h w = g(w) e^{(σ-½)w}`, and the change of
variable `ξ = -τ/2π` produces the `1/(2π)` and the `e^{-iτu}` kernel. -/
private theorem mellinWindow_inversion (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g)
    (σ u : ℝ) :
    (1 / (2 * Real.pi)) * ∫ τ : ℝ, mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I) *
        Complex.exp (-(τ : ℂ) * (u : ℂ) * Complex.I)
      = (g u : ℂ) * (Real.exp ((σ - 1 / 2) * u) : ℂ) := by
  classical
  set h : ℝ → ℂ := fun w => (g w : ℂ) * Complex.exp (((σ - 1/2 : ℝ) : ℂ) * (w : ℂ)) with hh
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hg_cont : Continuous g := hg.smooth.continuous
  -- compact support of g
  have hgcs : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact
      (K := Set.Icc (-(Real.log x / 2)) (Real.log x / 2)) isCompact_Icc
    intro w hw
    simp only [Function.mem_support] at hw
    rw [Set.mem_Icc, ← abs_le]
    exact not_lt.mp (fun hlt => hw (hg.support w hlt))
  -- the map identity
  have hmap : ∀ τ : ℝ, mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I) = 𝓕 h (-τ / (2 * π)) := by
    intro τ
    rw [Real.fourier_eq']
    unfold mellinWindow
    congr 1
    funext w
    simp only [hh, RCLike.inner_apply, conj_trivial, smul_eq_mul]
    rw [show cexp (↑(-2 * π * (-τ / (2 * π) * w)) * I) * (↑(g w) * cexp (↑(σ - 1 / 2) * ↑w))
          = ↑(g w) * (cexp (↑(-2 * π * (-τ / (2 * π) * w)) * I) * cexp (↑(σ - 1 / 2) * ↑w)) from by
        ring]
    rw [← Complex.exp_add]
    congr 1
    congr 1
    push_cast
    field_simp
    ring
  -- h continuous
  have h_cont : Continuous h := by
    rw [hh]
    exact (Complex.continuous_ofReal.comp hg_cont).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  -- h compact support
  have h_cs : HasCompactSupport h := by
    rw [hh]
    exact (hgcs.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero).mul_right
  -- h integrable
  have h_int : Integrable h := h_cont.integrable_of_hasCompactSupport h_cs
  -- 𝓕 h continuous
  have Fh_cont : Continuous (𝓕 h) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner h_int
  -- M := mellinWindow along vertical line, continuous
  have M_cont : Continuous (fun τ : ℝ => mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I)) := by
    have : (fun τ : ℝ => mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I))
        = fun τ : ℝ => 𝓕 h (-τ / (2 * π)) := by funext τ; exact hmap τ
    rw [this]
    exact Fh_cont.comp (by fun_prop)
  -- M integrable via decay
  have M_int : Integrable (fun τ : ℝ => mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I)) := by
    obtain ⟨C, hC⟩ := mellinWindow_decay x hx g hg σ
    apply Integrable.mono' (g := fun τ : ℝ => C / (1 + τ^2)) ?_ M_cont.aestronglyMeasurable
      (ae_of_all _ hC)
    have : (fun τ : ℝ => C / (1 + τ^2)) = fun τ : ℝ => C * (1 + τ^2)⁻¹ := by
      funext τ; rw [div_eq_mul_inv]
    rw [this]
    exact integrable_inv_one_add_sq.const_mul C
  -- 𝓕 h integrable via comp with linear map
  have h2pi : (2 * π : ℝ) ≠ 0 := by positivity
  have Fh_int : Integrable (𝓕 h) := by
    have key : (𝓕 h) = fun ξ : ℝ => mellinWindow g ((σ : ℂ) + (((-2 * π) * ξ : ℝ) : ℂ) * I) := by
      funext ξ
      rw [hmap ((-2 * π) * ξ)]
      field_simp
    rw [key]
    exact M_int.comp_mul_left'
      (show (-2 * π : ℝ) ≠ 0 from mul_ne_zero (by norm_num) Real.pi_ne_zero)
  -- apply inversion
  have hinv : 𝓕⁻ (𝓕 h) u = h u := h_int.fourierInv_fourier_eq Fh_int h_cont.continuousAt
  -- RHS target equals `h u`
  have hRHS : (g u : ℂ) * (Real.exp ((σ - 1 / 2) * u) : ℂ) = h u := by
    rw [hh]; simp only; rw [Complex.ofReal_exp]; push_cast; ring
  -- pointwise: the `𝓕⁻` integrand at `-τ/(2π)` is exactly the target integrand
  have hGpt : ∀ τ : ℝ,
      Complex.exp ((↑(2 * π * (u * (-τ / (2 * π)))) : ℂ) * Complex.I) • 𝓕 h (-τ / (2 * π))
        = mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I)
            * Complex.exp (-(τ : ℂ) * (u : ℂ) * Complex.I) := by
    intro τ
    rw [← hmap τ, smul_eq_mul, mul_comm]
    congr 1
    rw [show (↑(2 * π * (u * (-τ / (2 * π)))) : ℂ) * Complex.I
          = -(τ : ℂ) * (u : ℂ) * Complex.I from by
      rw [show (2 * π * (u * (-τ / (2 * π))) : ℝ) = -(τ * u) from by field_simp]
      push_cast; ring]
  -- `𝓕⁻ (𝓕 h) u` as the vertical integral
  have hFI : 𝓕⁻ (𝓕 h) u
      = ∫ ξ : ℝ, Complex.exp ((↑(2 * π * (u * ξ)) : ℂ) * Complex.I) • 𝓕 h ξ := by
    rw [Real.fourierInv_eq']; simp only [RCLike.inner_apply, conj_trivial]
  -- change of variables `ξ = -τ/(2π)`
  have hcov : (∫ ξ : ℝ, Complex.exp ((↑(2 * π * (u * ξ)) : ℂ) * Complex.I) • 𝓕 h ξ)
      = (2 * π)⁻¹ • ∫ τ : ℝ,
          Complex.exp ((↑(2 * π * (u * (-τ / (2 * π)))) : ℂ) * Complex.I) • 𝓕 h (-τ / (2 * π)) := by
    have key := MeasureTheory.Measure.integral_comp_mul_left
      (fun ξ : ℝ => Complex.exp ((↑(2 * π * (u * ξ)) : ℂ) * Complex.I) • 𝓕 h ξ) (-1 / (2 * π))
    have he : (fun x => (fun ξ : ℝ =>
          Complex.exp ((↑(2 * π * (u * ξ)) : ℂ) * Complex.I) • 𝓕 h ξ) ((-1 / (2 * π)) * x))
        = fun τ : ℝ =>
          Complex.exp ((↑(2 * π * (u * (-τ / (2 * π)))) : ℂ) * Complex.I) • 𝓕 h (-τ / (2 * π)) := by
      funext τ; simp only; rw [show ((-1 / (2 * π)) * τ : ℝ) = -τ / (2 * π) from by ring]
    rw [he] at key
    have hval : ((-1 / (2 * π))⁻¹) = -(2 * π) := by field_simp
    rw [hval, abs_neg, abs_of_pos (show (0 : ℝ) < 2 * π by positivity)] at key
    rw [key, smul_smul, inv_mul_cancel₀ h2pi, one_smul]
  -- combine into `𝓕⁻ (𝓕 h) u = (2π)⁻¹ • (target integral)`
  have hpt2 : (∫ τ : ℝ,
        Complex.exp ((↑(2 * π * (u * (-τ / (2 * π)))) : ℂ) * Complex.I) • 𝓕 h (-τ / (2 * π)))
      = ∫ τ : ℝ, mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I)
          * Complex.exp (-(τ : ℂ) * (u : ℂ) * Complex.I) := by
    apply MeasureTheory.integral_congr_ae; filter_upwards with τ; exact hGpt τ
  have hmain : 𝓕⁻ (𝓕 h) u = (2 * π)⁻¹ • ∫ τ : ℝ,
      mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I)
        * Complex.exp (-(τ : ℂ) * (u : ℂ) * Complex.I) := by
    rw [hFI, hcov, hpt2]
  -- final scalar bookkeeping
  rw [hRHS, ← hinv, hmain, Complex.real_smul]
  push_cast
  ring

end RH.Thesis.GuinandWeil

end

section

namespace RH.Thesis.Xi

open MeasureTheory Complex Filter
open RH.Thesis RH.Thesis.ExplicitFormulaWindows RH.Thesis.GuinandWeil

private noncomputable instance : Countable XiZeros := xiZeroSet_countable.to_subtype

private lemma mellinWindow_vertical_continuous (x : ℝ) (g : ℝ → ℝ) (hg : IsWindow x g)
    (σ : ℝ) :
    Continuous (fun τ : ℝ => mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I)) := by
  have hg_cont : Continuous g := hg.smooth.continuous
  have hgcs : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact
      (K := Set.Icc (-(Real.log x / 2)) (Real.log x / 2)) isCompact_Icc
    intro w hw
    rw [Set.mem_Icc]
    exact abs_le.mp (not_lt.mp fun h => (Function.mem_support.mp hw) (hg.support w h))
  unfold mellinWindow
  set bound : ℝ → ℝ := fun w => ‖g w‖ * Real.exp ((σ - 1/2) * w) with hbound
  apply MeasureTheory.continuous_of_dominated (bound := bound)
  · intro τ
    apply Continuous.aestronglyMeasurable
    exact (Complex.continuous_ofReal.comp hg_cont).mul
      (Complex.continuous_exp.comp (by fun_prop))
  · intro τ
    filter_upwards with w
    rw [norm_mul, Complex.norm_real, Complex.norm_exp]
    have hzre : (((σ : ℂ) + (τ : ℂ) * Complex.I - 1/2) * (w : ℂ)).re = (σ - 1/2) * w := by
      simp [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im,
        Complex.mul_im]
    rw [hzre]
  · exact (hg_cont.norm.mul (Real.continuous_exp.comp (by fun_prop))).integrable_of_hasCompactSupport
      (hgcs.norm.mul_right)
  · filter_upwards with w
    exact continuous_const.mul (Complex.continuous_exp.comp (by fun_prop))

/-- The per-zero integrand of the zero-side swap: the window transform on the
vertical line `Re = σ` times the `ρ`-summand of `ξ′/ξ`'s zero series. -/
private noncomputable def zeroTerm (g : ℝ → ℝ) (σ : ℝ) (u : XiZeros) : ℝ → ℂ :=
  fun τ => mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I) *
    ((xiDivisor u.val : ℂ) *
      (1 / (((σ : ℂ) + (τ : ℂ) * Complex.I) - u.val) + 1 / u.val))

/-- Each zero term is integrable in `τ`: the window's `C/(1+τ²)` decay against
the bounded factor `1/(s−ρ)+1/ρ` (bounded because the line `Re = σ` avoids the
zero, so `‖s−ρ‖ ≥ |σ−ρ.re| > 0`). -/
private lemma zeroTerm_integrable
    (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g)
    (σ : ℝ) (hσ : ∀ u : XiZeros, (u.val).re ≠ σ) (u : XiZeros) :
    Integrable (zeroTerm g σ u) := by
  obtain ⟨C, hC⟩ := mellinWindow_decay x hx g hg σ
  set δ : ℝ := |σ - (u.val).re| with hδdef
  have hδpos : 0 < δ := by
    rw [hδdef]; exact abs_pos.mpr (sub_ne_zero.mpr (hσ u).symm)
  have hsu_ne : ∀ τ : ℝ, (σ : ℂ) + (τ : ℂ) * Complex.I - u.val ≠ 0 := by
    intro τ h
    apply hσ u
    have hre := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, mul_zero, mul_one,
      sub_zero, add_zero] at hre
    linarith
  have hden_cont : Continuous (fun τ : ℝ => (xiDivisor u.val : ℂ) *
      (1 / ((σ : ℂ) + (τ : ℂ) * Complex.I - u.val) + 1 / u.val)) := by
    refine continuous_const.mul (Continuous.add ?_ continuous_const)
    exact Continuous.div continuous_const (by fun_prop) hsu_ne
  have hcont : Continuous (zeroTerm g σ u) :=
    (mellinWindow_vertical_continuous x g hg σ).mul hden_cont
  set Bu : ℝ := ‖(xiDivisor u.val : ℂ)‖ * (1 / δ + 1 / ‖u.val‖) with hBudef
  have hbound : ∀ τ : ℝ, ‖zeroTerm g σ u τ‖ ≤ (C * Bu) / (1 + τ ^ 2) := by
    intro τ
    have hδle : δ ≤ ‖(σ : ℂ) + (τ : ℂ) * Complex.I - u.val‖ := by
      have hre : (((σ : ℂ) + (τ : ℂ) * Complex.I - u.val)).re = σ - (u.val).re := by
        simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero]
      calc δ = |(((σ : ℂ) + (τ : ℂ) * Complex.I - u.val)).re| := by rw [hre, hδdef]
        _ ≤ ‖(σ : ℂ) + (τ : ℂ) * Complex.I - u.val‖ := Complex.abs_re_le_norm _
    have hden_bd : ‖(xiDivisor u.val : ℂ) *
        (1 / ((σ : ℂ) + (τ : ℂ) * Complex.I - u.val) + 1 / u.val)‖ ≤ Bu := by
      rw [norm_mul, hBudef]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      calc ‖1 / ((σ : ℂ) + (τ : ℂ) * Complex.I - u.val) + 1 / u.val‖
          ≤ ‖(1 : ℂ) / ((σ : ℂ) + (τ : ℂ) * Complex.I - u.val)‖ + ‖(1 : ℂ) / u.val‖ :=
            norm_add_le _ _
        _ = 1 / ‖(σ : ℂ) + (τ : ℂ) * Complex.I - u.val‖ + 1 / ‖u.val‖ := by
            rw [norm_div, norm_div, norm_one]
        _ ≤ 1 / δ + 1 / ‖u.val‖ :=
            add_le_add (one_div_le_one_div_of_le hδpos hδle) le_rfl
    have hCnn : 0 ≤ C / (1 + τ ^ 2) := le_trans (norm_nonneg _) (hC τ)
    calc ‖zeroTerm g σ u τ‖
        = ‖mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ *
            ‖(xiDivisor u.val : ℂ) *
              (1 / ((σ : ℂ) + (τ : ℂ) * Complex.I - u.val) + 1 / u.val)‖ := by
          simp only [zeroTerm, norm_mul]
      _ ≤ (C / (1 + τ ^ 2)) * Bu :=
          mul_le_mul (hC τ) hden_bd (norm_nonneg _) hCnn
      _ = (C * Bu) / (1 + τ ^ 2) := by ring
  refine Integrable.mono' (g := fun τ => (C * Bu) / (1 + τ ^ 2)) ?_
    hcont.aestronglyMeasurable (ae_of_all _ hbound)
  have hrw : (fun τ : ℝ => (C * Bu) / (1 + τ ^ 2)) = fun τ : ℝ => (C * Bu) * (1 + τ ^ 2)⁻¹ := by
    funext τ; rw [div_eq_mul_inv]
  rw [hrw]
  exact integrable_inv_one_add_sq.const_mul (C * Bu)

/-- **Weighted square-summability with a `log` factor**:
`Σ_ρ m_ρ·log(2+‖ρ‖)/‖ρ‖² < ∞`. The exact dyadic bucket argument of
`xiZeros_summable_divisor_inv_sq`, with the extra `log(2+‖ρ‖) ≤ (σ(ρ)+2)·log 2`
factor per bucket (`σ(ρ) = Nat.log 2 ⌊‖ρ‖⌋₊`), so the comparison series becomes
`Σ (n+2)(n+1)(1/2)ⁿ` (still convergent). This is what the per-zero `L¹`-in-`τ`
estimate of the zero-side swap consumes. -/
private theorem xiZeros_summable_divisor_log_inv_sq :
    Summable (fun u : XiZeros =>
      (xiDivisor u.val : ℝ) * Real.log (2 + ‖u.val‖) / ‖u.val‖ ^ 2) := by
  classical
  obtain ⟨C, hCpos, hCount⟩ := xi_zeroCount
  obtain ⟨r₀, hr₀pos, hr₀⟩ := exists_xi_zeroFree_ball
  have hnorm_ge : ∀ u : XiZeros, r₀ ≤ ‖u.val‖ := by
    intro u
    by_contra h
    push_neg at h
    exact hr₀ u.val h u.property
  set B : ℝ := 1 + 1 / r₀ ^ 2 with hBdef
  have hB1 : (1 : ℝ) ≤ B := by
    have : (0 : ℝ) ≤ 1 / r₀ ^ 2 := by positivity
    rw [hBdef]; linarith
  have hBpos : (0 : ℝ) < B := lt_of_lt_of_le one_pos hB1
  set σf : XiZeros → ℕ := fun u => Nat.log 2 ⌊‖u.val‖⌋₊ with hσdef
  have hpoint : ∀ u : XiZeros, 1 / ‖u.val‖ ^ 2 ≤ B * (1/4 : ℝ) ^ σf u := by
    intro u
    rcases Nat.eq_zero_or_pos (σf u) with h0 | h1
    · rw [h0, pow_zero, mul_one]
      calc 1 / ‖u.val‖ ^ 2 ≤ 1 / r₀ ^ 2 := by
            apply one_div_le_one_div_of_le (by positivity)
            exact pow_le_pow_left₀ hr₀pos.le (hnorm_ge u) 2
        _ ≤ B := by rw [hBdef]; linarith
    · have h1' : 0 < Nat.log 2 ⌊‖u.val‖⌋₊ := h1
      have hfl_ne : ⌊‖u.val‖⌋₊ ≠ 0 := by
        intro hfl
        rw [hfl, Nat.log_zero_right] at h1'
        exact absurd h1' (lt_irrefl 0)
      have h2σ : (2 : ℝ) ^ σf u ≤ ‖u.val‖ := by
        have hnat : (2 : ℕ) ^ Nat.log 2 ⌊‖u.val‖⌋₊ ≤ ⌊‖u.val‖⌋₊ :=
          Nat.pow_log_le_self 2 hfl_ne
        calc (2 : ℝ) ^ σf u = ((2 ^ Nat.log 2 ⌊‖u.val‖⌋₊ : ℕ) : ℝ) := by push_cast; rfl
          _ ≤ (⌊‖u.val‖⌋₊ : ℝ) := by exact_mod_cast hnat
          _ ≤ ‖u.val‖ := Nat.floor_le (norm_nonneg _)
      have h4σ : (4 : ℝ) ^ σf u ≤ ‖u.val‖ ^ 2 := by
        calc (4 : ℝ) ^ σf u = ((2 : ℝ) ^ σf u) ^ 2 := by
              rw [← pow_mul, mul_comm (σf u) 2, pow_mul]; norm_num
          _ ≤ ‖u.val‖ ^ 2 := pow_le_pow_left₀ (by positivity) h2σ 2
      calc 1 / ‖u.val‖ ^ 2 ≤ 1 / (4 : ℝ) ^ σf u :=
            one_div_le_one_div_of_le (by positivity) h4σ
        _ = (1/4 : ℝ) ^ σf u := by rw [one_div_pow]
        _ ≤ B * (1/4 : ℝ) ^ σf u := le_mul_of_one_le_left (by positivity) hB1
  have hbucket : ∀ u : XiZeros, ‖u.val‖ ≤ (2 : ℝ) ^ (σf u + 1) := by
    intro u
    have h1 : ‖u.val‖ < ⌊‖u.val‖⌋₊ + 1 := Nat.lt_floor_add_one _
    have h2 : ⌊‖u.val‖⌋₊ + 1 ≤ 2 ^ (Nat.log 2 ⌊‖u.val‖⌋₊ + 1) := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊‖u.val‖⌋₊
      omega
    calc ‖u.val‖ ≤ ((⌊‖u.val‖⌋₊ + 1 : ℕ) : ℝ) := by push_cast; linarith
      _ ≤ ((2 ^ (Nat.log 2 ⌊‖u.val‖⌋₊ + 1) : ℕ) : ℝ) := by exact_mod_cast h2
      _ = (2 : ℝ) ^ (σf u + 1) := by push_cast; rfl
  -- the extra log factor: bucket-`n` zeros satisfy `log(2+‖u‖) ≤ (n+2)·log 2`
  have hlogbd : ∀ u : XiZeros,
      Real.log (2 + ‖u.val‖) ≤ ((σf u : ℝ) + 2) * Real.log 2 := by
    intro u
    have hb := hbucket u
    have he1 : (2 : ℝ) ^ (σf u + 1) = (2 : ℝ) ^ σf u * 2 := by rw [pow_add]; norm_num
    have he2 : (2 : ℝ) ^ (σf u + 2) = (2 : ℝ) ^ σf u * 4 := by rw [pow_add]; norm_num
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ σf u := one_le_pow₀ (by norm_num)
    have hle : 2 + ‖u.val‖ ≤ (2 : ℝ) ^ (σf u + 2) := by
      rw [he2]; rw [he1] at hb; nlinarith [h1, hb]
    calc Real.log (2 + ‖u.val‖) ≤ Real.log ((2 : ℝ) ^ (σf u + 2)) :=
          Real.log_le_log (by positivity) hle
      _ = ((σf u : ℝ) + 2) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
  have hser : Summable (fun n : ℕ => ((n : ℝ) + 2) * ((n : ℝ) + 1) * (1/2 : ℝ) ^ n) := by
    have hb2 : Summable (fun n : ℕ => (n : ℝ) ^ 2 * (1/2 : ℝ) ^ n) :=
      summable_pow_mul_geometric_of_norm_lt_one 2 (by rw [Real.norm_eq_abs]; norm_num)
    have hb1 : Summable (fun n : ℕ => (n : ℝ) ^ 1 * (1/2 : ℝ) ^ n) :=
      summable_pow_mul_geometric_of_norm_lt_one 1 (by rw [Real.norm_eq_abs]; norm_num)
    have hb0 : Summable (fun n : ℕ => (1/2 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have key := (hb2.add (hb1.mul_left 3)).add (hb0.mul_left 2)
    refine key.congr (fun n => ?_)
    ring
  set T : ℝ := ∑' n : ℕ, ((n : ℝ) + 2) * ((n : ℝ) + 1) * (1/2 : ℝ) ^ n with hTdef
  apply summable_of_sum_le (c := B * (2 * C * (Real.log 2) ^ 2 * T))
    (by
      intro u
      refine div_nonneg (mul_nonneg (xiDivisor_nonneg u.val) ?_) (by positivity)
      exact Real.log_nonneg (by have := norm_nonneg u.val; linarith))
  intro F
  -- the bucket MASS bound at R = 2^(n+1) (identical to the un-logged version)
  have hmass : ∀ n : ℕ,
      (∑ u ∈ F.filter (fun u => σf u = n), (xiDivisor u.val : ℝ))
        ≤ C * (2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * Real.log 2 := by
    intro n
    have hR2 : (2 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hnorm_mem : ∀ u ∈ F.filter (fun u => σf u = n), ‖u.val‖ ≤ (2 : ℝ) ^ (n + 1) := by
      intro u hu
      have hb := hbucket u
      rw [(Finset.mem_filter.mp hu).2] at hb
      exact hb
    have himg : (∑ u ∈ F.filter (fun u => σf u = n), (xiDivisor u.val : ℝ))
        = ∑ z ∈ (F.filter (fun u => σf u = n)).image Subtype.val,
            ((MeromorphicOn.divisor xi (Metric.closedBall 0 ((2 : ℝ) ^ (n + 1)))) z : ℝ) := by
      refine Eq.trans ?_ (Finset.sum_image (fun a _ b _ h => Subtype.val_injective h)).symm
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [xiDivisor_eq_ball_divisor (hnorm_mem u hu)]
    rw [himg]
    calc (∑ z ∈ (F.filter (fun u => σf u = n)).image Subtype.val,
            ((MeromorphicOn.divisor xi (Metric.closedBall 0 ((2 : ℝ) ^ (n + 1)))) z : ℝ))
        ≤ C * (2 : ℝ) ^ (n + 1) * Real.log ((2 : ℝ) ^ (n + 1)) := by
          apply divisorSum_le_of_zeros_in_ball hCount hR2
          · intro z hz
            obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hz
            exact u.property
          · intro z hz
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
            exact hnorm_mem u hu
      _ = C * (2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * Real.log 2 := by
          rw [Real.log_pow]; push_cast; ring
  have hlog2_nonneg : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  calc ∑ u ∈ F, (xiDivisor u.val : ℝ) * Real.log (2 + ‖u.val‖) / ‖u.val‖ ^ 2
      ≤ ∑ u ∈ F, (xiDivisor u.val : ℝ) *
          (((σf u : ℝ) + 2) * Real.log 2 * (B * (1/4 : ℝ) ^ σf u)) := by
        refine Finset.sum_le_sum fun u _ => ?_
        have hm := xiDivisor_nonneg u.val
        have hstep : Real.log (2 + ‖u.val‖) * (1 / ‖u.val‖ ^ 2)
            ≤ (((σf u : ℝ) + 2) * Real.log 2) * (B * (1/4 : ℝ) ^ σf u) :=
          mul_le_mul (hlogbd u) (hpoint u) (by positivity)
            (mul_nonneg (by positivity) hlog2_nonneg)
        calc (xiDivisor u.val : ℝ) * Real.log (2 + ‖u.val‖) / ‖u.val‖ ^ 2
            = (xiDivisor u.val : ℝ) * (Real.log (2 + ‖u.val‖) * (1 / ‖u.val‖ ^ 2)) := by ring
          _ ≤ (xiDivisor u.val : ℝ) *
              ((((σf u : ℝ) + 2) * Real.log 2) * (B * (1/4 : ℝ) ^ σf u)) :=
              mul_le_mul_of_nonneg_left hstep hm
          _ = (xiDivisor u.val : ℝ) *
              (((σf u : ℝ) + 2) * Real.log 2 * (B * (1/4 : ℝ) ^ σf u)) := by ring
    _ = ∑ n ∈ F.image σf, ∑ u ∈ F.filter (fun u => σf u = n),
          (xiDivisor u.val : ℝ) * (((σf u : ℝ) + 2) * Real.log 2 * (B * (1/4 : ℝ) ^ σf u)) :=
        (Finset.sum_fiberwise_of_maps_to (fun u hu => Finset.mem_image_of_mem σf hu) _).symm
    _ = ∑ n ∈ F.image σf, (((n : ℝ) + 2) * Real.log 2 * (B * (1/4 : ℝ) ^ n)) *
          ∑ u ∈ F.filter (fun u => σf u = n), (xiDivisor u.val : ℝ) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [(Finset.mem_filter.mp hu).2]
        ring
    _ ≤ ∑ n ∈ F.image σf, (((n : ℝ) + 2) * Real.log 2 * (B * (1/4 : ℝ) ^ n)) *
          (C * (2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * Real.log 2) := by
        refine Finset.sum_le_sum fun n _ => ?_
        refine mul_le_mul_of_nonneg_left (hmass n) ?_
        exact mul_nonneg (mul_nonneg (by positivity) hlog2_nonneg) (by positivity)
    _ = ∑ n ∈ F.image σf,
          (B * (2 * C * (Real.log 2) ^ 2)) * (((n : ℝ) + 2) * ((n : ℝ) + 1) * (1/2 : ℝ) ^ n) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        have h24 : (2 : ℝ) ^ (n + 1) * (1/4 : ℝ) ^ n = 2 * (1/2 : ℝ) ^ n := by
          rw [pow_succ, show ((1/2 : ℝ)) ^ n = (2 * (1/4 : ℝ)) ^ n by norm_num, mul_pow]
          ring
        calc (((n : ℝ) + 2) * Real.log 2 * (B * (1/4 : ℝ) ^ n)) *
              (C * (2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * Real.log 2)
            = B * C * (Real.log 2) ^ 2 * ((n : ℝ) + 2) * ((n : ℝ) + 1) *
                ((2 : ℝ) ^ (n + 1) * (1/4 : ℝ) ^ n) := by ring
          _ = B * C * (Real.log 2) ^ 2 * ((n : ℝ) + 2) * ((n : ℝ) + 1) * (2 * (1/2 : ℝ) ^ n) := by
              rw [h24]
          _ = (B * (2 * C * (Real.log 2) ^ 2)) *
                (((n : ℝ) + 2) * ((n : ℝ) + 1) * (1/2 : ℝ) ^ n) := by ring
    _ = (B * (2 * C * (Real.log 2) ^ 2)) *
          ∑ n ∈ F.image σf, (((n : ℝ) + 2) * ((n : ℝ) + 1) * (1/2 : ℝ) ^ n) := by
        rw [Finset.mul_sum]
    _ ≤ (B * (2 * C * (Real.log 2) ^ 2)) * T := by
        apply mul_le_mul_of_nonneg_left _
          (mul_nonneg hBpos.le (mul_nonneg (mul_nonneg (by norm_num) hCpos.le) (sq_nonneg _)))
        rw [hTdef]
        exact hser.sum_le_tsum _ (fun n _ => by positivity)
    _ = B * (2 * C * (Real.log 2) ^ 2 * T) := by ring

/-- Pointwise majorization skeleton for the window–pole integrand: a quotient of
norms `M·S/(D·R)` is dominated by the elementary envelope once each factor is
bounded (`M ≤ C/t₂`, `S ≤ σ+|τ|`) and the denominator is bounded below through the
`√2`-diagonal estimate `Dp/√2 ≤ D`. -/
private lemma windowPole_pointwise {M S D R C sig aτ Dp t2 : ℝ}
    (hM : M ≤ C / t2) (hSnn : 0 ≤ S) (hS : S ≤ sig + aτ)
    (hD : Dp / Real.sqrt 2 ≤ D) (hDp : 0 < Dp) (hR : 0 < R) (ht2 : 0 < t2)
    (hCnn : 0 ≤ C) (hsig : 0 ≤ sig + aτ) :
    M * S / (D * R) ≤ Real.sqrt 2 * C * (sig + aτ) / (t2 * Dp * R) := by
  have hDpos : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hnum : 0 ≤ C / t2 * (sig + aτ) := by positivity
  calc M * S / (D * R)
      ≤ (C / t2) * (sig + aτ) / (D * R) := by gcongr
    _ ≤ (C / t2) * (sig + aτ) / ((Dp / Real.sqrt 2) * R) :=
        div_le_div_of_nonneg_left hnum (by positivity) (by nlinarith [hR.le, hD])
    _ = Real.sqrt 2 * C * (sig + aτ) / (t2 * Dp * R) := by field_simp

/-- The explicit elementary envelope dominating the window–pole integrand on the
line `Re = σ`: `√2·C·(σ+|τ|)` over `(1+τ²)·((σ−ρ.re)+|τ−ρ.im|)·‖ρ‖`. It absorbs the
window decay constant `C` (`‖M_g‖ ≤ C/(1+τ²)`), the growth `‖s‖ ≤ σ+|τ|`, and the
`√2`-diagonal lower bound on `‖s−ρ‖`. -/
private noncomputable def windowPoleMajorant (C σ : ℝ) (ρ : ℂ) (τ : ℝ) : ℝ :=
  Real.sqrt 2 * C * (σ + |τ|) /
    ((1 + τ ^ 2) * ((σ - ρ.re) + |τ - ρ.im|) * ‖ρ‖)

/-- `|re z| + |im z| ≤ √2 · ‖z‖` (reverse Cauchy–Schwarz diagonal bound). A standalone
copy of the inline fact already used in `window_pole_integral_bound`'s `hkey`, needed
again for the separation-vs-norm comparisons below. -/
private lemma abs_re_add_abs_im_le_sqrt_two_mul_norm (z : ℂ) :
    |z.re| + |z.im| ≤ Real.sqrt 2 * ‖z‖ := by
  have hL : (0 : ℝ) ≤ |z.re| + |z.im| := by positivity
  have hRnn : (0 : ℝ) ≤ Real.sqrt 2 * ‖z‖ := by positivity
  have hsq : (|z.re| + |z.im|) ^ 2 ≤ (Real.sqrt 2 * ‖z‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Complex.sq_norm,
      Complex.normSq_apply]
    nlinarith [sq_abs z.re, sq_abs z.im, add_sq_le (a := |z.re|) (b := |z.im|)]
  calc |z.re| + |z.im| = Real.sqrt ((|z.re| + |z.im|) ^ 2) := (Real.sqrt_sq hL).symm
    _ ≤ Real.sqrt ((Real.sqrt 2 * ‖z‖) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt 2 * ‖z‖ := Real.sqrt_sq hRnn

/-- **Separation lower bound.** `‖ρ‖ ≤ 2·((σ−ρ.re) + |ρ.im|)`, given `ρ.re < 1 < σ` and
`‖ρ‖ ≥ 2`. Case split on the sign of `ρ.re`: if `ρ.re ≤ 0` then `σ - ρ.re ≥ |ρ.re|`, so
the separation already dominates `‖ρ‖` outright (no factor of 2 needed); if `0 < ρ.re < 1`
then `‖ρ‖ ≥ 2` forces `ρ.im² > 3`, which together with `σ - ρ.re > σ - 1 > 0` swamps the
`ρ.re < 1` deficit. -/
private lemma windowPole_norm_le_two_mul_sep {σ : ℝ} (hσ : 1 < σ) {ρ : ℂ}
    (hρre : ρ.re < 1) (hρnorm : 2 ≤ ‖ρ‖) :
    ‖ρ‖ ≤ 2 * ((σ - ρ.re) + |ρ.im|) := by
  rcases le_total ρ.re 0 with h | h
  · have ha : |ρ.re| ≤ σ - ρ.re := by rw [abs_of_nonpos h]; linarith
    have hle : ‖ρ‖ ≤ |ρ.re| + |ρ.im| := Complex.norm_le_abs_re_add_abs_im ρ
    have hnn : (0 : ℝ) ≤ |ρ.im| := abs_nonneg _
    linarith
  · have hRsq : ‖ρ‖ ^ 2 = ρ.re ^ 2 + ρ.im ^ 2 := by
      rw [← Complex.sq_norm_sub_sq_re ρ]; ring
    have hR2 : (4 : ℝ) ≤ ‖ρ‖ ^ 2 := by nlinarith [hρnorm]
    have hgamma_sq : (3 : ℝ) < ρ.im ^ 2 := by nlinarith [hRsq, hR2, h, hρre]
    have habs : |ρ.im| ^ 2 = ρ.im ^ 2 := sq_abs ρ.im
    have hnorm_nonneg : (0 : ℝ) ≤ ‖ρ‖ := norm_nonneg _
    have hRHS_nonneg : (0 : ℝ) ≤ 2 * ((σ - ρ.re) + |ρ.im|) := by
      have := abs_nonneg ρ.im; linarith
    have hsq_goal : ‖ρ‖ ^ 2 ≤ (2 * ((σ - ρ.re) + |ρ.im|)) ^ 2 := by
      nlinarith [hRsq, hgamma_sq, habs, h, hρre, hσ, abs_nonneg ρ.im,
        mul_nonneg (show (0:ℝ) ≤ σ - ρ.re by linarith) (abs_nonneg ρ.im)]
    calc ‖ρ‖ = Real.sqrt (‖ρ‖ ^ 2) := (Real.sqrt_sq hnorm_nonneg).symm
      _ ≤ Real.sqrt ((2 * ((σ - ρ.re) + |ρ.im|)) ^ 2) := Real.sqrt_le_sqrt hsq_goal
      _ = 2 * ((σ - ρ.re) + |ρ.im|) := Real.sqrt_sq hRHS_nonneg

/-- **Separation upper bound.** `(σ−ρ.re) + |ρ.im| ≤ (σ/2 + √2)·‖ρ‖`, given `‖ρ‖ ≥ 2`
(no hypothesis on `ρ.re`'s sign needed): `σ - ρ.re ≤ σ + |ρ.re|` always, and
`|ρ.re| + |ρ.im| ≤ √2·‖ρ‖`. -/
private lemma windowPole_sep_le_const_mul_norm {σ : ℝ} (hσ : 1 < σ) {ρ : ℂ}
    (hρnorm : 2 ≤ ‖ρ‖) :
    (σ - ρ.re) + |ρ.im| ≤ (σ / 2 + Real.sqrt 2) * ‖ρ‖ := by
  have h1 : (σ - ρ.re) + |ρ.im| ≤ σ + (|ρ.re| + |ρ.im|) := by
    have : -ρ.re ≤ |ρ.re| := neg_le_abs _
    linarith
  have h2 : |ρ.re| + |ρ.im| ≤ Real.sqrt 2 * ‖ρ‖ :=
    abs_re_add_abs_im_le_sqrt_two_mul_norm ρ
  have h3 : σ ≤ (σ / 2) * ‖ρ‖ := by
    have hh := mul_le_mul_of_nonneg_left hρnorm (by linarith : (0 : ℝ) ≤ σ / 2)
    nlinarith [hh]
  nlinarith [h1, h2, h3]

/-- **Collapse inequality**: `(σ+|τ|)/(1+τ²) ≤ 2σ/(1+|τ|)` for `σ ≥ 1`. Cross-multiplied
this is the quadratic `(2σ-1)t² - (σ+1)t + σ ≥ 0` in `t = |τ|`; completing the square,
`4(2σ-1)·[(2σ-1)t²-(σ+1)t+σ] = (2(2σ-1)t-(σ+1))² + (7σ+1)(σ-1) ≥ 0`. -/
private lemma windowPole_collapse_ineq {σ : ℝ} (hσ : 1 ≤ σ) (τ : ℝ) :
    (σ + |τ|) / (1 + τ ^ 2) ≤ 2 * σ / (1 + |τ|) := by
  have ht2 : (0 : ℝ) < 1 + τ ^ 2 := by positivity
  have h1t : (0 : ℝ) < 1 + |τ| := by positivity
  rw [div_le_div_iff₀ ht2 h1t]
  set t : ℝ := |τ| with htdef
  have habs : t ^ 2 = τ ^ 2 := by rw [htdef]; exact sq_abs τ
  have htnn : (0 : ℝ) ≤ t := abs_nonneg τ
  have hpos : (0 : ℝ) < 4 * (2 * σ - 1) := by linarith
  have hkey : 4 * (2 * σ - 1) * ((2 * σ - 1) * t ^ 2 - (σ + 1) * t + σ)
      = (2 * (2 * σ - 1) * t - (σ + 1)) ^ 2 + (7 * σ + 1) * (σ - 1) := by ring
  have hnn : (0 : ℝ) ≤ (2 * (2 * σ - 1) * t - (σ + 1)) ^ 2 + (7 * σ + 1) * (σ - 1) := by
    have h1 : (0 : ℝ) ≤ (2 * (2 * σ - 1) * t - (σ + 1)) ^ 2 := sq_nonneg _
    have h2 : (0 : ℝ) ≤ (7 * σ + 1) * (σ - 1) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hX : (0 : ℝ) ≤ (2 * σ - 1) * t ^ 2 - (σ + 1) * t + σ := by nlinarith [hkey, hnn, hpos]
  nlinarith [hX, habs]

/-- Elementary partial-fraction identity: `1/(xy) = (1/(x+y))·(x⁻¹+y⁻¹)` for `x,y>0`.
The workhorse behind every exact antiderivative computation below (both the middle-piece
partial fraction and the tail majorant). -/
private lemma inv_mul_eq_const_mul_add_inv (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (1 : ℝ) / (x * y) = (1 / (x + y)) * (x⁻¹ + y⁻¹) := by
  have hxn : x ≠ 0 := hx.ne'
  have hyn : y ≠ 0 := hy.ne'
  have hDn : x + y ≠ 0 := by positivity
  field_simp
  ring

/-- **The middle-piece exact value.** On `τ ∈ [min 0 γ, max 0 γ]` (the interval between `0`
and `γ`), `|τ| + |τ-γ| = |γ|` is constant, so `(1+|τ|)+(a+|τ-γ|) = 1+a+|γ|` is constant and
`inv_mul_eq_const_mul_add_inv` collapses the integrand to a sum of two elementary logs.
Both signs of `γ` give the same closed form via `log(1+|γ|)` and `log(1+|γ|/a)`. -/
private lemma windowPole_middle_integral_eq (a γ : ℝ) (ha : 0 < a) :
    IntegrableOn (fun τ => (1 : ℝ) / ((1 + |τ|) * (a + |τ - γ|))) (Set.Ioc (min 0 γ) (max 0 γ)) ∧
    ∫ τ in (min 0 γ)..(max 0 γ), (1 : ℝ) / ((1 + |τ|) * (a + |τ - γ|))
      = (1 / (1 + a + |γ|)) * (Real.log (1 + |γ|) + Real.log (1 + |γ| / a)) := by
  have hval : ∫ τ in (min 0 γ)..(max 0 γ), (1 : ℝ) / ((1 + |τ|) * (a + |τ - γ|))
      = (1 / (1 + a + |γ|)) * (Real.log (1 + |γ|) + Real.log (1 + |γ| / a)) := by
    rcases le_total 0 γ with hγ | hγ
    · rw [min_eq_left hγ, max_eq_right hγ, abs_of_nonneg hγ]
      have heq : ∀ τ ∈ Set.uIcc (0 : ℝ) γ, (1 : ℝ) / ((1 + |τ|) * (a + |τ - γ|))
          = (1 / (1 + a + γ)) * ((1 + τ)⁻¹ + (a + γ - τ)⁻¹) := by
        intro τ hτ
        rw [Set.uIcc_of_le hγ, Set.mem_Icc] at hτ
        rw [abs_of_nonneg hτ.1, abs_of_nonpos (by linarith [hτ.2] : τ - γ ≤ 0), neg_sub,
          show a + (γ - τ) = a + γ - τ by ring]
        have hx : (0 : ℝ) < 1 + τ := by linarith [hτ.1]
        have hy : (0 : ℝ) < a + γ - τ := by linarith [hτ.2]
        rw [inv_mul_eq_const_mul_add_inv _ _ hx hy, show (1 + τ) + (a + γ - τ) = 1 + a + γ by ring]
      rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul]
      have hcont1 : ContinuousOn (fun τ : ℝ => (1 + τ)⁻¹) (Set.uIcc (0 : ℝ) γ) := by
        apply ContinuousOn.inv₀ (by fun_prop)
        intro τ hτ
        rw [Set.uIcc_of_le hγ, Set.mem_Icc] at hτ
        exact ne_of_gt (by linarith [hτ.1])
      have hcont2 : ContinuousOn (fun τ : ℝ => (a + γ - τ)⁻¹) (Set.uIcc (0 : ℝ) γ) := by
        apply ContinuousOn.inv₀ (by fun_prop)
        intro τ hτ
        rw [Set.uIcc_of_le hγ, Set.mem_Icc] at hτ
        exact ne_of_gt (by linarith [hτ.2])
      have hi1 : ∫ τ in (0 : ℝ)..γ, (1 + τ)⁻¹ = Real.log (1 + γ) := by
        have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) γ,
            HasDerivAt (fun x => Real.log (1 + x)) ((1 + τ)⁻¹) τ := by
          intro τ hτ
          rw [Set.uIcc_of_le hγ, Set.mem_Icc] at hτ
          have hpos : (0 : ℝ) < 1 + τ := by linarith [hτ.1]
          have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 τ := (hasDerivAt_id τ).const_add 1
          have h2 : HasDerivAt Real.log (1 + τ)⁻¹ (1 + τ) := Real.hasDerivAt_log hpos.ne'
          exact (h2.comp τ h1).congr_deriv (by simp)
        have := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont1.intervalIntegrable
        simpa using this
      have hi2 : ∫ τ in (0 : ℝ)..γ, (a + γ - τ)⁻¹ = Real.log (1 + γ / a) := by
        have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) γ,
            HasDerivAt (fun x => -Real.log (a + γ - x)) ((a + γ - τ)⁻¹) τ := by
          intro τ hτ
          rw [Set.uIcc_of_le hγ, Set.mem_Icc] at hτ
          have hpos : (0 : ℝ) < a + γ - τ := by linarith [hτ.2]
          have h1 : HasDerivAt (fun x : ℝ => a + γ - x) (-1) τ :=
            (hasDerivAt_id τ).const_sub (a + γ)
          have h2 : HasDerivAt Real.log (a + γ - τ)⁻¹ (a + γ - τ) := Real.hasDerivAt_log hpos.ne'
          have h3 := (h2.comp τ h1).neg
          exact h3.congr_deriv (by ring)
        have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont2.intervalIntegrable
        rw [show a + γ - γ = a by ring, show a + γ - 0 = a + γ by ring] at heval
        rw [heval, show (-Real.log a - -Real.log (a + γ)) = Real.log (a + γ) - Real.log a by ring,
          ← Real.log_div (by positivity) ha.ne', show (a + γ) / a = 1 + γ / a by field_simp]
      rw [intervalIntegral.integral_add hcont1.intervalIntegrable hcont2.intervalIntegrable, hi1, hi2]
    · rw [min_eq_right hγ, max_eq_left hγ, abs_of_nonpos hγ,
        show (1 : ℝ) + -γ = 1 - γ by ring, show (-γ) / a = -(γ / a) by ring,
        show (1 : ℝ) + -(γ / a) = 1 - γ / a by ring, show (1 : ℝ) + a + -γ = 1 + a - γ by ring]
      have heq : ∀ τ ∈ Set.uIcc γ (0 : ℝ), (1 : ℝ) / ((1 + |τ|) * (a + |τ - γ|))
          = (1 / (1 + a - γ)) * ((1 - τ)⁻¹ + (a + τ - γ)⁻¹) := by
        intro τ hτ
        rw [Set.uIcc_of_le hγ, Set.mem_Icc] at hτ
        rw [abs_of_nonpos hτ.2, abs_of_nonneg (by linarith [hτ.1] : (0 : ℝ) ≤ τ - γ),
          show a + (τ - γ) = a + τ - γ by ring, show (1 : ℝ) + -τ = 1 - τ by ring]
        have hx : (0 : ℝ) < 1 - τ := by linarith [hτ.2]
        have hy : (0 : ℝ) < a + τ - γ := by linarith [hτ.1]
        rw [inv_mul_eq_const_mul_add_inv _ _ hx hy, show (1 - τ) + (a + τ - γ) = 1 + a - γ by ring]
      rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul]
      have hcont1 : ContinuousOn (fun τ : ℝ => (1 - τ)⁻¹) (Set.uIcc γ (0 : ℝ)) := by
        apply ContinuousOn.inv₀ (by fun_prop)
        intro τ hτ
        rw [Set.uIcc_of_le hγ, Set.mem_Icc] at hτ
        exact ne_of_gt (by linarith [hτ.2])
      have hcont2 : ContinuousOn (fun τ : ℝ => (a + τ - γ)⁻¹) (Set.uIcc γ (0 : ℝ)) := by
        apply ContinuousOn.inv₀ (by fun_prop)
        intro τ hτ
        rw [Set.uIcc_of_le hγ, Set.mem_Icc] at hτ
        exact ne_of_gt (by linarith [hτ.1])
      have hi1 : ∫ τ in γ..(0 : ℝ), (1 - τ)⁻¹ = Real.log (1 - γ) := by
        have hderiv : ∀ τ ∈ Set.uIcc γ (0 : ℝ),
            HasDerivAt (fun x => -Real.log (1 - x)) ((1 - τ)⁻¹) τ := by
          intro τ hτ
          rw [Set.uIcc_of_le hγ, Set.mem_Icc] at hτ
          have hpos : (0 : ℝ) < 1 - τ := by linarith [hτ.2]
          have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) τ := (hasDerivAt_id τ).const_sub 1
          have h2 : HasDerivAt Real.log (1 - τ)⁻¹ (1 - τ) := Real.hasDerivAt_log hpos.ne'
          have h3 := (h2.comp τ h1).neg
          exact h3.congr_deriv (by ring)
        have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont1.intervalIntegrable
        rw [show (1 : ℝ) - 0 = 1 by ring, Real.log_one] at heval
        rw [heval]; ring
      have hi2 : ∫ τ in γ..(0 : ℝ), (a + τ - γ)⁻¹ = Real.log (1 - γ / a) := by
        have hderiv : ∀ τ ∈ Set.uIcc γ (0 : ℝ),
            HasDerivAt (fun x => Real.log (a + x - γ)) ((a + τ - γ)⁻¹) τ := by
          intro τ hτ
          rw [Set.uIcc_of_le hγ, Set.mem_Icc] at hτ
          have hpos : (0 : ℝ) < a + τ - γ := by linarith [hτ.1]
          have h1 : HasDerivAt (fun x : ℝ => a + x - γ) 1 τ :=
            ((hasDerivAt_id τ).const_add a).sub_const γ
          have h2 : HasDerivAt Real.log (a + τ - γ)⁻¹ (a + τ - γ) := Real.hasDerivAt_log hpos.ne'
          refine (h2.comp τ h1).congr_deriv ?_
          simp
        have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont2.intervalIntegrable
        rw [show a + (0 : ℝ) - γ = a - γ by ring, show a + γ - γ = a by ring] at heval
        rw [heval, ← Real.log_div (by linarith) ha.ne', show (a - γ) / a = 1 - γ / a by field_simp]
      rw [intervalIntegral.integral_add hcont1.intervalIntegrable hcont2.intervalIntegrable, hi1, hi2]
  refine ⟨?_, hval⟩
  have hcont : ContinuousOn (fun τ : ℝ => (1 : ℝ) / ((1 + |τ|) * (a + |τ - γ|)))
      (Set.Icc (min 0 γ) (max 0 γ)) := by
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro τ _
    have hDpos : (0 : ℝ) < a + |τ - γ| := by have := abs_nonneg (τ - γ); linarith
    have h1t : (0 : ℝ) < 1 + |τ| := by positivity
    positivity
  exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

/-- **The tail majorant integral (ordered form).** For `c,p,q` real with `0<p≤q`, the
"double-pole" tail `1/((τ-c+p)(τ-c+q))` on `Set.Ioi c` is integrable with integral
`≤ (1/q)·(log(1+q/p)+1)`: split at `c+q` into the finite piece (dominated by
`1/(q(τ-c+p))`, exact log via `inv_mul_eq_const_mul_add_inv`'s antiderivative) and the
far tail (dominated by `1/(τ-c)²`, exact value `1/q` via FTC on `Ioi`). -/
private lemma windowPole_tail_integral_bound (c p q : ℝ) (hp : 0 < p) (hpq : p ≤ q) :
    IntegrableOn (fun τ => (1 : ℝ) / ((τ - c + p) * (τ - c + q))) (Set.Ioi c) ∧
    ∫ τ in Set.Ioi c, (1 : ℝ) / ((τ - c + p) * (τ - c + q))
      ≤ (1 / q) * (Real.log (1 + q / p) + 1) := by
  have hq : (0 : ℝ) < q := lt_of_lt_of_le hp hpq
  set f : ℝ → ℝ := fun τ => (1 : ℝ) / ((τ - c + p) * (τ - c + q)) with hfdef
  have hden_pos : ∀ τ, c ≤ τ → 0 < (τ - c + p) * (τ - c + q) := by
    intro τ hτ
    have h1 : 0 < τ - c + p := by linarith
    have h2 : 0 < τ - c + q := by linarith
    positivity
  have hcont : ContinuousOn f (Set.Ici c) := by
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro τ hτ
    exact (hden_pos τ hτ).ne'
  have hsplit : Set.Ioc c (c + q) ∪ Set.Ioi (c + q) = Set.Ioi c :=
    Set.Ioc_union_Ioi_eq_Ioi (by linarith)
  -- Piece 1: the finite near piece `[c, c+q]`, dominated by `1/(q(τ-c+p))`.
  have hI1 : IntegrableOn f (Set.Ioc c (c + q)) :=
    ((hcont.mono Set.Icc_subset_Ici_self).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hbound1 : ∀ τ, c ≤ τ → f τ ≤ 1 / (q * (τ - c + p)) := by
    intro τ hτ
    have h1 : 0 < τ - c + p := by linarith
    have h2 : q ≤ τ - c + q := by linarith
    have hle : q * (τ - c + p) ≤ (τ - c + p) * (τ - c + q) := by nlinarith [h1.le]
    show (1 : ℝ) / ((τ - c + p) * (τ - c + q)) ≤ 1 / (q * (τ - c + p))
    exact one_div_le_one_div_of_le (by positivity) hle
  have hmaj1cont : ContinuousOn (fun τ : ℝ => 1 / (q * (τ - c + p))) (Set.Ici c) := by
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro τ hτ
    have : 0 < τ - c + p := by simp only [Set.mem_Ici] at hτ; linarith
    positivity
  have hImaj1 : IntegrableOn (fun τ : ℝ => 1 / (q * (τ - c + p))) (Set.Ioc c (c + q)) :=
    ((hmaj1cont.mono Set.Icc_subset_Ici_self).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hival1 : ∫ τ in c..(c + q), (τ - c + p)⁻¹ = Real.log (1 + q / p) := by
    have heq : (fun τ : ℝ => (τ - c + p)⁻¹) = (fun τ : ℝ => (τ + (p - c))⁻¹) := by
      funext τ; congr 1; ring
    rw [heq, intervalIntegral.integral_comp_add_right (fun x : ℝ => x⁻¹) (p - c)]
    have harg1 : c + (p - c) = p := by ring
    have harg2 : c + q + (p - c) = p + q := by ring
    rw [harg1, harg2]
    have hmem : (0 : ℝ) ∉ Set.uIcc p (p + q) := by
      rw [Set.uIcc_of_le (by linarith : p ≤ p + q), Set.mem_Icc]
      push_neg; intro h; linarith
    rw [integral_inv hmem, show (p + q) / p = 1 + q / p by field_simp]
  have hpiece1_le : ∫ τ in Set.Ioc c (c + q), f τ ≤ (1 / q) * Real.log (1 + q / p) := by
    have hstep : ∫ τ in Set.Ioc c (c + q), f τ ≤ ∫ τ in Set.Ioc c (c + q), 1 / (q * (τ - c + p)) := by
      apply setIntegral_mono_on hI1 hImaj1 measurableSet_Ioc
      intro τ hτ
      exact hbound1 τ hτ.1.le
    refine hstep.trans_eq ?_
    have heqm : (fun τ : ℝ => 1 / (q * (τ - c + p))) = fun τ : ℝ => (1 / q) * (τ - c + p)⁻¹ := by
      funext τ; rw [one_div, mul_inv, one_div]
    rw [heqm, MeasureTheory.integral_const_mul,
      ← intervalIntegral.integral_of_le (by linarith : c ≤ c + q), hival1]
  -- Piece 2: the far tail beyond `c+q`, dominated by `1/(τ-c)²`.
  have hderiv2 : ∀ τ ∈ Set.Ici (c + q), HasDerivAt (fun x => -(x - c)⁻¹) (((τ - c) ^ 2)⁻¹) τ := by
    intro τ hτ
    have hpos : 0 < τ - c := by simp only [Set.mem_Ici] at hτ; linarith
    have hne : τ - c ≠ 0 := hpos.ne'
    have h1 : HasDerivAt (fun x : ℝ => x⁻¹) (-((τ - c) ^ 2)⁻¹) (τ - c) := hasDerivAt_inv hne
    have h2 : HasDerivAt (fun x : ℝ => x - c) 1 τ := (hasDerivAt_id τ).sub_const c
    have h3 := h1.comp τ h2
    have h4 := h3.neg
    exact h4.congr_deriv (by ring)
  have htendsto : Filter.Tendsto (fun x : ℝ => -(x - c)⁻¹) Filter.atTop (nhds 0) := by
    have hh : Filter.Tendsto (fun x : ℝ => (x - c)⁻¹) Filter.atTop (nhds 0) := by
      apply Filter.Tendsto.comp tendsto_inv_atTop_zero
      exact tendsto_atTop_add_const_right Filter.atTop (-c) tendsto_id
    simpa using hh.neg
  have hpos2 : ∀ τ ∈ Set.Ioi (c + q), (0 : ℝ) ≤ ((τ - c) ^ 2)⁻¹ := by
    intro τ _; positivity
  have hival2 := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv2 hpos2 htendsto
  have hImaj2 := MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv2 hpos2 htendsto
  have heq2val : -(c + q - c)⁻¹ = -(q⁻¹) := by rw [show c + q - c = q by ring]
  rw [heq2val] at hival2
  have hval2 : ∫ τ in Set.Ioi (c + q), ((τ - c) ^ 2)⁻¹ = 1 / q := by rw [hival2]; ring
  have hbound2 : ∀ τ, c < τ → f τ ≤ ((τ - c) ^ 2)⁻¹ := by
    intro τ hτ
    have h1 : 0 < τ - c := by linarith
    have h2 : τ - c ≤ τ - c + p := by linarith
    have h3 : τ - c ≤ τ - c + q := by linarith
    have hle : (τ - c) * (τ - c) ≤ (τ - c + p) * (τ - c + q) := mul_le_mul h2 h3 h1.le (by linarith)
    show (1 : ℝ) / ((τ - c + p) * (τ - c + q)) ≤ ((τ - c) ^ 2)⁻¹
    have h := one_div_le_one_div_of_le (mul_pos h1 h1) hle
    simpa [sq, one_div] using h
  have hsub : Set.Ioi (c + q) ⊆ Set.Ici c := by
    intro τ hτ
    simp only [Set.mem_Ioi] at hτ
    simp only [Set.mem_Ici]
    linarith
  have hmeas : AEStronglyMeasurable f (MeasureTheory.volume.restrict (Set.Ioi (c + q))) :=
    (hcont.mono hsub).aestronglyMeasurable measurableSet_Ioi
  have hI2 : IntegrableOn f (Set.Ioi (c + q)) := by
    apply MeasureTheory.Integrable.mono' hImaj2 hmeas
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with τ hτ
    have hcq : c < τ := by simp only [Set.mem_Ioi] at hτ; linarith
    have hfnn : (0 : ℝ) ≤ f τ := by
      show (0 : ℝ) ≤ 1 / ((τ - c + p) * (τ - c + q))
      exact div_nonneg zero_le_one (hden_pos τ hcq.le).le
    rw [Real.norm_eq_abs, abs_of_nonneg hfnn]
    exact hbound2 τ hcq
  have hpiece2_le : ∫ τ in Set.Ioi (c + q), f τ ≤ 1 / q := by
    rw [← hval2]
    apply setIntegral_mono_on hI2 hImaj2 measurableSet_Ioi
    intro τ hτ
    have hcq : c < τ := by simp only [Set.mem_Ioi] at hτ; linarith
    exact hbound2 τ hcq
  refine ⟨?_, ?_⟩
  · rw [← hsplit]; exact hI1.union hI2
  · rw [← hsplit, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hI1 hI2]
    have hfin : (1 / q) * (Real.log (1 + q / p) + 1) = (1 / q) * Real.log (1 + q / p) + 1 / q := by
      ring
    rw [hfin]
    exact add_le_add hpiece1_le hpiece2_le

/-- **The tail majorant integral (symmetric form).** Removes the `p ≤ q` ordering
requirement from `windowPole_tail_integral_bound` by applying it to whichever of `p,q`
is smaller and crudely re-bounding: `1/max(p,q) ≤ 2/(p+q)` and
`log(1+min(p,q)⁻¹·max(p,q)) ≤ log(1+(p+q)/min(p,q))`. -/
private lemma windowPole_tail_integral_bound' (c p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    IntegrableOn (fun τ => (1 : ℝ) / ((τ - c + p) * (τ - c + q))) (Set.Ioi c) ∧
    ∫ τ in Set.Ioi c, (1 : ℝ) / ((τ - c + p) * (τ - c + q))
      ≤ (2 / (p + q)) * (Real.log (1 + (p + q) / (min p q)) + 1) := by
  rcases le_total p q with h | h
  · obtain ⟨hI, hB⟩ := windowPole_tail_integral_bound c p q hp h
    refine ⟨hI, hB.trans ?_⟩
    rw [min_eq_left h]
    have hfrac_le : (1 : ℝ) / q ≤ 2 / (p + q) := by
      rw [div_le_div_iff₀ hq (by linarith)]; linarith
    have hlog_le : Real.log (1 + q / p) ≤ Real.log (1 + (p + q) / p) := by
      apply Real.log_le_log (by positivity)
      have : q / p ≤ (p + q) / p := by rw [div_le_div_iff₀ hp hp]; nlinarith
      linarith
    have hpos1 : (0 : ℝ) ≤ Real.log (1 + q / p) + 1 := by
      have hh : (1 : ℝ) ≤ 1 + q / p := le_add_of_nonneg_right (by positivity)
      have := Real.log_nonneg hh
      linarith
    calc (1 / q) * (Real.log (1 + q / p) + 1) ≤ (2 / (p + q)) * (Real.log (1 + q / p) + 1) :=
          mul_le_mul_of_nonneg_right hfrac_le hpos1
      _ ≤ (2 / (p + q)) * (Real.log (1 + (p + q) / p) + 1) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
  · obtain ⟨hI, hB⟩ := windowPole_tail_integral_bound c q p hq h
    have hIeq : (fun τ : ℝ => (1 : ℝ) / ((τ - c + p) * (τ - c + q)))
        = (fun τ => (1 : ℝ) / ((τ - c + q) * (τ - c + p))) := by
      funext τ; ring_nf
    rw [hIeq]
    refine ⟨hI, ?_⟩
    have hBeq : (∫ τ in Set.Ioi c, (1 : ℝ) / ((τ - c + q) * (τ - c + p)))
        ≤ (1 / p) * (Real.log (1 + p / q) + 1) := hB
    refine hBeq.trans ?_
    rw [min_eq_right h]
    have hfrac_le : (1 : ℝ) / p ≤ 2 / (p + q) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    have hlog_le : Real.log (1 + p / q) ≤ Real.log (1 + (p + q) / q) := by
      apply Real.log_le_log (by positivity)
      have : p / q ≤ (p + q) / q := by rw [div_le_div_iff₀ hq hq]; nlinarith
      linarith
    have hpos1 : (0 : ℝ) ≤ Real.log (1 + p / q) + 1 := by
      have hh : (1 : ℝ) ≤ 1 + p / q := le_add_of_nonneg_right (by positivity)
      have := Real.log_nonneg hh
      linarith
    calc (1 / p) * (Real.log (1 + p / q) + 1) ≤ (2 / (p + q)) * (Real.log (1 + p / q) + 1) :=
          mul_le_mul_of_nonneg_right hfrac_le hpos1
      _ ≤ (2 / (p + q)) * (Real.log (1 + (p + q) / q) + 1) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith

/-- **Reflection transfer of integrability**: if `f∘neg` is integrable on `Ioi (-lo)`
then `f` is integrable on `Iic lo`, via the measure-preserving embedding `x ↦ -x`. -/
private lemma integrableOn_Iic_of_integrableOn_Ioi_comp_neg (lo : ℝ) (f : ℝ → ℝ)
    (h : IntegrableOn (fun x => f (-x)) (Set.Ioi (-lo))) :
    IntegrableOn f (Set.Iic lo) := by
  have hA : MeasurableEmbedding (fun x : ℝ => -x) :=
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  have hmap : (MeasureTheory.volume : MeasureTheory.Measure ℝ).map (fun x => -x)
      = MeasureTheory.volume := MeasureTheory.Measure.map_neg_eq_self MeasureTheory.volume
  have hiff := @MeasurableEmbedding.integrableOn_map_iff ℝ ℝ ℝ _ _ _ _
    (fun x => -x) hA f MeasureTheory.volume (Set.Iic lo)
  rw [hmap] at hiff
  rw [hiff]
  have hpreim : (fun x : ℝ => -x) ⁻¹' (Set.Iic lo) = Set.Ici (-lo) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ici]
    constructor <;> intro h <;> linarith
  rw [hpreim]
  show IntegrableOn (fun x => f (-x)) (Set.Ici (-lo))
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact h

/-- **The window-pole envelope `G`, integrated over the whole line.** Splits `ℝ` at
`lo := min 0 γ` and `hi := max 0 γ` into the left tail (reflected onto `windowPole_tail_
integral_bound'` via `integral_comp_neg_Iic`), the middle piece (`windowPole_middle_
integral_eq`), and the right tail (`windowPole_tail_integral_bound'` directly). Both tails
share the exact identity `(1+hi)+(a+hi-γ) = (1-lo)+(a+γ-lo) = 1+a+|γ|`. -/
private lemma windowPole_G_integral_bound (a γ : ℝ) (ha : 0 < a) :
    Integrable (fun τ => (1 : ℝ) / ((1 + |τ|) * (a + |τ - γ|))) ∧
    (∫ τ : ℝ, (1 : ℝ) / ((1 + |τ|) * (a + |τ - γ|)))
      ≤ (1 / (1 + a + |γ|)) * (Real.log (1 + |γ|) + Real.log (1 + |γ| / a))
        + (2 / ((1 + max 0 γ) + (a + max 0 γ - γ))) *
            (Real.log (1 + ((1 + max 0 γ) + (a + max 0 γ - γ)) / (min (1 + max 0 γ) (a + max 0 γ - γ))) + 1)
        + (2 / ((1 - min 0 γ) + (a + γ - min 0 γ))) *
            (Real.log (1 + ((1 - min 0 γ) + (a + γ - min 0 γ)) / (min (1 - min 0 γ) (a + γ - min 0 γ))) + 1) := by
  set lo : ℝ := min 0 γ with hlodef
  set hi : ℝ := max 0 γ with hidef
  have hlohi : lo ≤ hi := min_le_max
  have hhi0 : (0 : ℝ) ≤ hi := hidef ▸ le_max_left 0 γ
  have hhiγ : γ ≤ hi := hidef ▸ le_max_right 0 γ
  have hlo0 : lo ≤ (0 : ℝ) := hlodef ▸ min_le_left 0 γ
  have hloγ : lo ≤ γ := hlodef ▸ min_le_right 0 γ
  set G : ℝ → ℝ := fun τ => (1 : ℝ) / ((1 + |τ|) * (a + |τ - γ|)) with hGdef
  -- Right tail
  have hRp : (0 : ℝ) < 1 + hi := by linarith
  have hRq : (0 : ℝ) < a + hi - γ := by linarith
  obtain ⟨hRI, hRB⟩ := windowPole_tail_integral_bound' hi (1 + hi) (a + hi - γ) hRp hRq
  have hReq : (fun τ : ℝ => (1 : ℝ) / ((τ - hi + (1 + hi)) * (τ - hi + (a + hi - γ))))
      =ᶠ[MeasureTheory.ae (MeasureTheory.volume.restrict (Set.Ioi hi))] G := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with τ hτ
    simp only [Set.mem_Ioi] at hτ
    have hτ0 : (0 : ℝ) ≤ τ := by linarith
    show (1 : ℝ) / ((τ - hi + (1 + hi)) * (τ - hi + (a + hi - γ))) = 1 / ((1 + |τ|) * (a + |τ - γ|))
    rw [abs_of_nonneg hτ0, abs_of_nonneg (by linarith : (0 : ℝ) ≤ τ - γ)]
    congr 2 <;> ring
  have hGI_right : IntegrableOn G (Set.Ioi hi) := by
    rw [IntegrableOn, ← MeasureTheory.integrable_congr hReq]; exact hRI
  have hGB_right : ∫ τ in Set.Ioi hi, G τ
      ≤ (2 / ((1 + hi) + (a + hi - γ))) * (Real.log (1 + ((1 + hi) + (a + hi - γ)) / (min (1 + hi) (a + hi - γ))) + 1) := by
    rw [← MeasureTheory.integral_congr_ae hReq]; exact hRB
  -- Left tail (via reflection)
  have hLp : (0 : ℝ) < 1 - lo := by linarith
  have hLq : (0 : ℝ) < a + γ - lo := by linarith
  obtain ⟨hLI, hLB⟩ := windowPole_tail_integral_bound' (-lo) (1 - lo) (a + γ - lo) hLp hLq
  have hrefl : ∫ τ in Set.Iic lo, G τ = ∫ x in Set.Ioi (-lo), G (-x) := by
    have h := integral_comp_neg_Iic lo (fun x : ℝ => G (-x))
    simpa using h
  have hGmx_eq : (fun x : ℝ => G (-x))
      =ᶠ[MeasureTheory.ae (MeasureTheory.volume.restrict (Set.Ioi (-lo)))]
      (fun x : ℝ => (1 : ℝ) / ((x - (-lo) + (1 - lo)) * (x - (-lo) + (a + γ - lo)))) := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
    simp only [Set.mem_Ioi] at hx
    have hx0 : (0 : ℝ) ≤ x := by linarith
    have hxγ : (0 : ℝ) ≤ x + γ := by linarith
    show G (-x) = (1 : ℝ) / ((x - (-lo) + (1 - lo)) * (x - (-lo) + (a + γ - lo)))
    show (1 : ℝ) / ((1 + |(-x)|) * (a + |(-x) - γ|))
        = (1 : ℝ) / ((x - (-lo) + (1 - lo)) * (x - (-lo) + (a + γ - lo)))
    rw [abs_neg, abs_of_nonneg hx0, show -x - γ = -(x + γ) by ring, abs_neg, abs_of_nonneg hxγ]
    congr 2 <;> ring
  have hGI_reflected : IntegrableOn (fun x : ℝ => G (-x)) (Set.Ioi (-lo)) := by
    rw [IntegrableOn, MeasureTheory.integrable_congr hGmx_eq]; exact hLI
  have hGI_left : IntegrableOn G (Set.Iic lo) :=
    integrableOn_Iic_of_integrableOn_Ioi_comp_neg lo G hGI_reflected
  have hGB_left : ∫ τ in Set.Iic lo, G τ
      ≤ (2 / ((1 - lo) + (a + γ - lo))) * (Real.log (1 + ((1 - lo) + (a + γ - lo)) / (min (1 - lo) (a + γ - lo))) + 1) := by
    rw [hrefl, MeasureTheory.integral_congr_ae hGmx_eq]; exact hLB
  -- Middle piece
  obtain ⟨hMI, hMV⟩ := windowPole_middle_integral_eq a γ ha
  have hMI' : IntegrableOn G (Set.Ioc lo hi) := hMI
  have hMV' : ∫ τ in Set.Ioc lo hi, G τ
      = (1 / (1 + a + |γ|)) * (Real.log (1 + |γ|) + Real.log (1 + |γ| / a)) := by
    rw [← intervalIntegral.integral_of_le hlohi]; exact hMV
  -- Combine
  have hset1 : Set.Iic lo ∪ Set.Ioc lo hi = Set.Iic hi := Set.Iic_union_Ioc_eq_Iic hlohi
  have hset2 : Set.Iic hi ∪ Set.Ioi hi = Set.univ := Set.Iic_union_Ioi
  have hGI_below : IntegrableOn G (Set.Iic hi) := by rw [← hset1]; exact hGI_left.union hMI'
  have hGI_univ : IntegrableOn G Set.univ := by rw [← hset2]; exact hGI_below.union hGI_right
  have hGintegrable : Integrable G := MeasureTheory.integrableOn_univ.mp hGI_univ
  refine ⟨hGintegrable, ?_⟩
  have hval_below : (∫ τ in Set.Iic hi, G τ)
      = (∫ τ in Set.Iic lo, G τ) + ∫ τ in Set.Ioc lo hi, G τ := by
    rw [← hset1,
      setIntegral_union (Set.Iic_disjoint_Ioc (le_refl lo)) measurableSet_Ioc hGI_left hMI']
  have hval_univ : (∫ τ : ℝ, G τ) = (∫ τ in Set.Iic hi, G τ) + ∫ τ in Set.Ioi hi, G τ := by
    rw [← MeasureTheory.setIntegral_univ, ← hset2,
      setIntegral_union (Set.Iic_disjoint_Ioi (le_refl hi)) measurableSet_Ioi hGI_below hGI_right]
  rw [hval_univ, hval_below, hMV']
  linarith [hGB_left, hGB_right]

/-- **The `log(1+x)` growth bound**: if `0 ≤ x ≤ c(2+R)` then `log(1+x) ≤ (1+log(1+c)/log 2)
·log(2+R)`, uniformly (the constant depends on `c` only). Reused for every log term below
(`log(1+|γ|)`, `log(1+|γ|/a)`, `log(1+D/m₀)`) by exhibiting the right linear-in-`R` bound `c`. -/
private lemma log_one_add_le_of_le (x R c : ℝ) (hx : 0 ≤ x) (hR : 0 ≤ R) (hc : 0 ≤ c)
    (hxle : x ≤ c * (2 + R)) :
    Real.log (1 + x) ≤ (1 + Real.log (1 + c) / Real.log 2) * Real.log (2 + R) := by
  have h2R : (0 : ℝ) < 2 + R := by linarith
  have hstep1 : (1 : ℝ) + x ≤ (1 + c) * (2 + R) := by nlinarith [hxle]
  have hstep2 : Real.log (1 + x) ≤ Real.log ((1 + c) * (2 + R)) :=
    Real.log_le_log (by linarith) hstep1
  have hstep3 : Real.log ((1 + c) * (2 + R)) = Real.log (1 + c) + Real.log (2 + R) :=
    Real.log_mul (by linarith) (by linarith)
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog1c_nonneg : (0 : ℝ) ≤ Real.log (1 + c) := Real.log_nonneg (by linarith)
  have hratio_ge1 : (1 : ℝ) ≤ Real.log (2 + R) / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos, one_mul]
    exact Real.log_le_log (by norm_num) (by linarith)
  have hkey : Real.log (1 + c) ≤ (Real.log (1 + c) / Real.log 2) * Real.log (2 + R) := by
    have heq : (Real.log (1 + c) / Real.log 2) * Real.log (2 + R)
        = Real.log (1 + c) * (Real.log (2 + R) / Real.log 2) := by ring
    rw [heq]
    nlinarith [mul_le_mul_of_nonneg_left hratio_ge1 hlog1c_nonneg]
  calc Real.log (1 + x) ≤ Real.log (1 + c) + Real.log (2 + R) := by rw [← hstep3]; exact hstep2
    _ ≤ (Real.log (1 + c) / Real.log 2) * Real.log (2 + R) + Real.log (2 + R) := by linarith
    _ = (1 + Real.log (1 + c) / Real.log 2) * Real.log (2 + R) := by ring

/-- **The per-tail numeric bound.** `(2/D)·(log(1+D/minval)+1) ≤ Kt·log(2+R)/R`, given
`D ≤ 1+c₂R`, `1/D ≤ 2/R`, and `minval ≥ m₀`: the `log`-growth bound `log_one_add_le_of_le`
absorbs `D/minval`, and `1 ≤ log(2+R)/log 4` (from `R ≥ 2`) absorbs the `+1`. -/
private lemma windowPole_tail_numeric_bound (R c₂ a₀ D m₀ minval : ℝ) (hR2 : 2 ≤ R)
    (hc₂pos : 0 < c₂) (hDR_hi : D ≤ 1 + c₂ * R) (hD_le_R : 1 / D ≤ 2 / R) (hDpos : 0 < D)
    (hm₀pos : 0 < m₀) (hminval_pos : 0 < minval) (hmin_ge : m₀ ≤ minval) :
    let Ktc := 1 + Real.log (1 + (1 + c₂) / m₀) / Real.log 2
    let Kt := 4 * (Ktc + 1 / Real.log 4)
    (2 / D) * (Real.log (1 + D / minval) + 1) ≤ Kt * Real.log (2 + R) / R := by
  intro Ktc Kt
  have hRpos : (0 : ℝ) < R := by linarith
  have hRnn : (0 : ℝ) ≤ R := hRpos.le
  have hlog4pos : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
  have hlog2Rge : Real.log 4 ≤ Real.log (2 + R) := Real.log_le_log (by norm_num) (by linarith)
  have hone_le : (1 : ℝ) ≤ Real.log (2 + R) / Real.log 4 := by
    rw [le_div_iff₀ hlog4pos, one_mul]; exact hlog2Rge
  have hDminval_le : D / minval ≤ ((1 + c₂) / m₀) * (2 + R) := by
    have h1 : D / minval ≤ D / m₀ := div_le_div_of_nonneg_left hDpos.le hm₀pos hmin_ge
    have h2 : D / m₀ ≤ (1 + c₂ * R) / m₀ := div_le_div_of_nonneg_right hDR_hi hm₀pos.le
    have h3 : (1 + c₂ * R) / m₀ ≤ ((1 + c₂) / m₀) * (2 + R) := by
      rw [div_le_iff₀ hm₀pos, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hm₀pos]
      nlinarith
    linarith
  have hlogD : Real.log (1 + D / minval) ≤ Ktc * Real.log (2 + R) :=
    log_one_add_le_of_le (D / minval) R ((1 + c₂) / m₀) (by positivity) hRnn (by positivity)
      hDminval_le
  have h2D_le : 2 / D ≤ 4 / R := by
    have : 2 * (1 / D) ≤ 2 * (2 / R) := mul_le_mul_of_nonneg_left hD_le_R (by norm_num)
    calc (2 : ℝ) / D = 2 * (1 / D) := by ring
      _ ≤ 2 * (2 / R) := this
      _ = 4 / R := by ring
  have hnn : (0 : ℝ) ≤ Real.log (1 + D / minval) + 1 := by
    have := Real.log_nonneg (le_add_of_nonneg_right (by positivity) : (1 : ℝ) ≤ 1 + D / minval)
    linarith
  have hstep1 : (2 / D) * (Real.log (1 + D / minval) + 1) ≤ (4 / R) * (Real.log (1 + D / minval) + 1) :=
    mul_le_mul_of_nonneg_right h2D_le hnn
  have hstep2 : (4 / R) * (Real.log (1 + D / minval) + 1)
      ≤ (4 / R) * (Ktc * Real.log (2 + R) + Real.log (2 + R) / Real.log 4) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [hlogD, hone_le]
  have hfin : (4 / R) * (Ktc * Real.log (2 + R) + Real.log (2 + R) / Real.log 4)
      = Kt * Real.log (2 + R) / R := by
    show (4 / R) * (Ktc * Real.log (2 + R) + Real.log (2 + R) / Real.log 4)
      = 4 * (Ktc + 1 / Real.log 4) * Real.log (2 + R) / R
    field_simp
  linarith [hstep1, hstep2, hfin.le, hfin.ge]

/-- **The middle-piece numeric bound.** `(1/D)·(log(1+|γ|)+log(1+|γ|/a)) ≤ (2/R)(Km1c+Km2c)
·log(2+R)`, given `D=1+a+|γ|`, `a+|γ| ≤ c₂R`, `1/D ≤ 2/R`, and `a > a₀`: both log arguments
are bounded linearly in `R` (`|γ| ≤ c₂(2+R)`, `|γ|/a ≤ (c₂/a₀)(2+R)`) via `a₀ < a`. -/
private lemma windowPole_mid_numeric_bound (a γ R c₂ a₀ D : ℝ) (ha₀pos : 0 < a₀) (ha : a₀ < a)
    (hc₂pos : 0 < c₂) (hFactB : a + |γ| ≤ c₂ * R) (hDdef : D = 1 + a + |γ|)
    (hD_le_R : 1 / D ≤ 2 / R) (hRnn : 0 ≤ R) :
    let Km1c := 1 + Real.log (1 + c₂) / Real.log 2
    let Km2c := 1 + Real.log (1 + c₂ / a₀) / Real.log 2
    (1 / D) * (Real.log (1 + |γ|) + Real.log (1 + |γ| / a)) ≤ (2 / R) * (Km1c + Km2c) * Real.log (2 + R) := by
  intro Km1c Km2c
  have hapos : (0 : ℝ) < a := by linarith
  have hγabs_le : |γ| ≤ c₂ * (2 + R) := by nlinarith [hFactB, abs_nonneg γ]
  have hγdiva_le : |γ| / a ≤ (c₂ / a₀) * (2 + R) := by
    have h1 : |γ| / a ≤ (a + |γ|) / a₀ := by
      rw [div_le_div_iff₀ hapos ha₀pos]
      nlinarith [ha.le, abs_nonneg γ]
    have h2 : (a + |γ|) / a₀ ≤ (c₂ * R) / a₀ := div_le_div_of_nonneg_right hFactB ha₀pos.le
    have h3 : (c₂ * R) / a₀ ≤ (c₂ / a₀) * (2 + R) := by
      have heq : (c₂ * R) / a₀ = (c₂ / a₀) * R := by ring
      rw [heq]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hlog1 : Real.log (1 + |γ|) ≤ Km1c * Real.log (2 + R) :=
    log_one_add_le_of_le |γ| R c₂ (abs_nonneg γ) hRnn hc₂pos.le hγabs_le
  have hlog2 : Real.log (1 + |γ| / a) ≤ Km2c * Real.log (2 + R) :=
    log_one_add_le_of_le (|γ| / a) R (c₂ / a₀) (by positivity) hRnn (by positivity) hγdiva_le
  have hh1 : (0 : ℝ) ≤ Real.log (1 + |γ|) := Real.log_nonneg (le_add_of_nonneg_right (abs_nonneg γ))
  have hh2 : (0 : ℝ) ≤ Real.log (1 + |γ| / a) := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have hstep1 : (1 / D) * (Real.log (1 + |γ|) + Real.log (1 + |γ| / a))
      ≤ (2 / R) * (Real.log (1 + |γ|) + Real.log (1 + |γ| / a)) :=
    mul_le_mul_of_nonneg_right hD_le_R (by linarith)
  have hstep2 : (2 / R) * (Real.log (1 + |γ|) + Real.log (1 + |γ| / a))
      ≤ (2 / R) * (Km1c + Km2c) * Real.log (2 + R) := by
    have : (2 / R) * (Real.log (1 + |γ|) + Real.log (1 + |γ| / a))
        ≤ (2 / R) * ((Km1c + Km2c) * Real.log (2 + R)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith [this]
  linarith [hstep1, hstep2]

/-- **The window-pole envelope, fully quantified.** Converts `windowPole_G_integral_bound`'s
`(a,γ)`-shaped estimate into `K'·log(2+R)/R` via the geometric facts `windowPole_norm_le_
two_mul_sep` / `windowPole_sep_le_const_mul_norm` (giving `R/2 ≤ D ≤ 1+c₂R`) and the two
numeric lemmas above, applied once to the middle piece and twice (same `D`) to the tails. -/
private lemma windowPole_G_numeric_bound (a γ R c₂ a₀ : ℝ) (ha₀pos : 0 < a₀) (ha : a₀ < a)
    (hR2 : 2 ≤ R) (hc₂pos : 0 < c₂) (hFactA : R ≤ 2 * (a + |γ|)) (hFactB : a + |γ| ≤ c₂ * R) :
    let hi := max 0 γ
    let lo := min 0 γ
    let m₀ := min 1 a₀
    let Ktc := 1 + Real.log (1 + (1 + c₂) / m₀) / Real.log 2
    let Kt := 4 * (Ktc + 1 / Real.log 4)
    let Km1c := 1 + Real.log (1 + c₂) / Real.log 2
    let Km2c := 1 + Real.log (1 + c₂ / a₀) / Real.log 2
    let Km := 2 * (Km1c + Km2c)
    (1 / (1 + a + |γ|)) * (Real.log (1 + |γ|) + Real.log (1 + |γ| / a))
        + (2 / ((1 + hi) + (a + hi - γ))) * (Real.log (1 + ((1 + hi) + (a + hi - γ)) / (min (1 + hi) (a + hi - γ))) + 1)
        + (2 / ((1 - lo) + (a + γ - lo))) * (Real.log (1 + ((1 - lo) + (a + γ - lo)) / (min (1 - lo) (a + γ - lo))) + 1)
      ≤ (Km + 2 * Kt) * Real.log (2 + R) / R := by
  intro hi lo m₀ Ktc Kt Km1c Km2c Km
  have hapos : (0 : ℝ) < a := by linarith
  have hRpos : (0 : ℝ) < R := by linarith
  have hRnn : (0 : ℝ) ≤ R := hRpos.le
  have hm₀pos : (0 : ℝ) < m₀ := lt_min one_pos ha₀pos
  have hDdef1 : (1 + hi) + (a + hi - γ) = 1 + a + |γ| := by
    show (1 + max 0 γ) + (a + max 0 γ - γ) = 1 + a + |γ|
    rcases le_total 0 γ with h | h
    · rw [max_eq_right h, abs_of_nonneg h]; ring
    · rw [max_eq_left h, abs_of_nonpos h]; ring
  have hDdef2 : (1 - lo) + (a + γ - lo) = 1 + a + |γ| := by
    show (1 - min 0 γ) + (a + γ - min 0 γ) = 1 + a + |γ|
    rcases le_total 0 γ with h | h
    · rw [min_eq_left h, abs_of_nonneg h]; ring
    · rw [min_eq_right h, abs_of_nonpos h]; ring
  set D : ℝ := 1 + a + |γ| with hDdef
  have hDR_lo : R / 2 ≤ D := by rw [hDdef]; have := abs_nonneg γ; linarith
  have hDR_hi : D ≤ 1 + c₂ * R := by rw [hDdef]; linarith
  have hDpos : (0 : ℝ) < D := by linarith
  have hD_le_R : 1 / D ≤ 2 / R := by rw [div_le_div_iff₀ hDpos hRpos]; linarith
  have hminp1 : min (1 : ℝ) a ≤ 1 + hi := by
    have hhi0 : (0 : ℝ) ≤ hi := le_max_left 0 γ
    calc min (1 : ℝ) a ≤ 1 := min_le_left _ _
      _ ≤ 1 + hi := by linarith
  have hminq1 : min (1 : ℝ) a ≤ a + hi - γ := by
    have hhiγ : γ ≤ hi := le_max_right 0 γ
    calc min (1 : ℝ) a ≤ a := min_le_right _ _
      _ ≤ a + hi - γ := by linarith
  have hminp2 : min (1 : ℝ) a ≤ 1 - lo := by
    have hlo0 : lo ≤ (0 : ℝ) := min_le_left 0 γ
    calc min (1 : ℝ) a ≤ 1 := min_le_left _ _
      _ ≤ 1 - lo := by linarith
  have hminq2 : min (1 : ℝ) a ≤ a + γ - lo := by
    have hloγ : lo ≤ γ := min_le_right 0 γ
    calc min (1 : ℝ) a ≤ a := min_le_right _ _
      _ ≤ a + γ - lo := by linarith
  have hm0_le : m₀ ≤ min (1 : ℝ) a := min_le_min (le_refl 1) ha.le
  have hmin_ge1 : m₀ ≤ min (1 + hi) (a + hi - γ) := hm0_le.trans (le_min hminp1 hminq1)
  have hmin_ge2 : m₀ ≤ min (1 - lo) (a + γ - lo) := hm0_le.trans (le_min hminp2 hminq2)
  have hminval1_pos : (0 : ℝ) < min (1 + hi) (a + hi - γ) := lt_of_lt_of_le hm₀pos hmin_ge1
  have hminval2_pos : (0 : ℝ) < min (1 - lo) (a + γ - lo) := lt_of_lt_of_le hm₀pos hmin_ge2
  have hmid := windowPole_mid_numeric_bound a γ R c₂ a₀ D ha₀pos ha hc₂pos hFactB hDdef hD_le_R hRnn
  have htail1 := windowPole_tail_numeric_bound R c₂ a₀ D m₀ (min (1 + hi) (a + hi - γ)) hR2 hc₂pos
    hDR_hi hD_le_R hDpos hm₀pos hminval1_pos hmin_ge1
  have htail2 := windowPole_tail_numeric_bound R c₂ a₀ D m₀ (min (1 - lo) (a + γ - lo)) hR2 hc₂pos
    hDR_hi hD_le_R hDpos hm₀pos hminval2_pos hmin_ge2
  rw [hDdef1, hDdef2]
  have heq : (Km + 2 * Kt) * Real.log (2 + R) / R
      = (2 / R) * (Km1c + Km2c) * Real.log (2 + R) + Kt * Real.log (2 + R) / R + Kt * Real.log (2 + R) / R := by
    show (2 * (Km1c + Km2c) + 2 * Kt) * Real.log (2 + R) / R
      = (2 / R) * (Km1c + Km2c) * Real.log (2 + R) + Kt * Real.log (2 + R) / R + Kt * Real.log (2 + R) / R
    field_simp
    ring
  rw [heq]
  linarith [hmid, htail1, htail2]

private lemma windowPoleMajorant_integral_bound (C σ : ℝ) (hC : 0 ≤ C) (hσ : 1 < σ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ρ : ℂ, ρ.re < 1 → 2 ≤ ‖ρ‖ →
      Integrable (windowPoleMajorant C σ ρ) ∧
      (∫ τ : ℝ, windowPoleMajorant C σ ρ τ) ≤ K * Real.log (2 + ‖ρ‖) / ‖ρ‖ ^ 2 := by
  set a₀ : ℝ := σ - 1 with ha₀def
  have ha₀pos : 0 < a₀ := by rw [ha₀def]; linarith
  set c₂ : ℝ := σ / 2 + Real.sqrt 2 with hc₂def
  have hc₂pos : 0 < c₂ := by rw [hc₂def]; positivity
  set m₀ : ℝ := min 1 a₀ with hm₀def
  set Ktc : ℝ := 1 + Real.log (1 + (1 + c₂) / m₀) / Real.log 2 with hKtcdef
  set Kt : ℝ := 4 * (Ktc + 1 / Real.log 4) with hKtdef
  set Km1c : ℝ := 1 + Real.log (1 + c₂) / Real.log 2 with hKm1cdef
  set Km2c : ℝ := 1 + Real.log (1 + c₂ / a₀) / Real.log 2 with hKm2cdef
  set Km : ℝ := 2 * (Km1c + Km2c) with hKmdef
  set K : ℝ := 2 * Real.sqrt 2 * C * σ * (Km + 2 * Kt) with hKdef
  have hKnn : 0 ≤ K := by
    have h1 : (0 : ℝ) ≤ Ktc := by
      have := Real.log_nonneg (le_add_of_nonneg_right (by positivity) : (1 : ℝ) ≤ 1 + (1 + c₂) / m₀)
      have h2 := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
      rw [hKtcdef]; positivity
    have h2 : (0 : ℝ) ≤ Km1c := by
      have := Real.log_nonneg (le_add_of_nonneg_right (by positivity) : (1 : ℝ) ≤ 1 + c₂)
      rw [hKm1cdef]; positivity
    have h3 : (0 : ℝ) ≤ Km2c := by
      have := Real.log_nonneg (le_add_of_nonneg_right (by positivity) : (1 : ℝ) ≤ 1 + c₂ / a₀)
      rw [hKm2cdef]; positivity
    have h4 : (0 : ℝ) ≤ Kt := by rw [hKtdef]; positivity
    have h5 : (0 : ℝ) ≤ Km := by rw [hKmdef]; linarith
    rw [hKdef]; positivity
  refine ⟨K, hKnn, fun ρ hρre hρnorm => ?_⟩
  set a : ℝ := σ - ρ.re with hadef
  set γ : ℝ := ρ.im with hγdef
  set R : ℝ := ‖ρ‖ with hRdef
  have hapos : 0 < a := by rw [hadef]; linarith
  have hRpos : 0 < R := by rw [hRdef]; linarith [hρnorm]
  have hFactA : R ≤ 2 * (a + |γ|) := windowPole_norm_le_two_mul_sep hσ hρre hρnorm
  have hFactB : a + |γ| ≤ c₂ * R := windowPole_sep_le_const_mul_norm hσ hρnorm
  obtain ⟨hGI, hGB⟩ := windowPole_G_integral_bound a γ hapos
  have hGnum := windowPole_G_numeric_bound a γ R c₂ a₀ ha₀pos (by rw [hadef]; linarith [hρre])
    hρnorm hc₂pos hFactA hFactB
  have hGtot : (∫ τ : ℝ, (1 : ℝ) / ((1 + |τ|) * (a + |τ - γ|))) ≤ (Km + 2 * Kt) * Real.log (2 + R) / R :=
    hGB.trans hGnum
  have hdom : ∀ τ : ℝ, windowPoleMajorant C σ ρ τ
      ≤ (2 * Real.sqrt 2 * C * σ / R) * (1 / ((1 + |τ|) * (a + |τ - γ|))) := by
    intro τ
    have hcollapse := windowPole_collapse_ineq hσ.le τ
    have ht2 : (0 : ℝ) < 1 + τ ^ 2 := by positivity
    have h1t : (0 : ℝ) < 1 + |τ| := by positivity
    have hDpos : (0 : ℝ) < a + |τ - γ| := by have := abs_nonneg (τ - γ); linarith
    have hkey : (σ + |τ|) * (1 + |τ|) ≤ (2 * σ) * (1 + τ ^ 2) := by
      rw [div_le_div_iff₀ ht2 h1t] at hcollapse; linarith
    have hsqrt2nn : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    show Real.sqrt 2 * C * (σ + |τ|) / ((1 + τ ^ 2) * ((σ - ρ.re) + |τ - ρ.im|) * ‖ρ‖)
      ≤ (2 * Real.sqrt 2 * C * σ / R) * (1 / ((1 + |τ|) * (a + |τ - γ|)))
    rw [← hadef, ← hγdef, ← hRdef, div_mul_div_comm, mul_one,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hkey (mul_nonneg (mul_nonneg hsqrt2nn hC) hDpos.le),
      mul_pos hDpos hRpos]
  have hnn : ∀ τ : ℝ, 0 ≤ windowPoleMajorant C σ ρ τ := by
    intro τ
    show (0 : ℝ) ≤ Real.sqrt 2 * C * (σ + |τ|) / ((1 + τ ^ 2) * ((σ - ρ.re) + |τ - ρ.im|) * ‖ρ‖)
    rw [← hadef, ← hγdef, ← hRdef]
    have hDpos : (0 : ℝ) < a + |τ - γ| := by have := abs_nonneg (τ - γ); linarith
    positivity
  have hmajI : Integrable (fun τ => (2 * Real.sqrt 2 * C * σ / R) * (1 / ((1 + |τ|) * (a + |τ - γ|)))) :=
    hGI.const_mul _
  have hmeas : AEStronglyMeasurable (windowPoleMajorant C σ ρ) MeasureTheory.volume := by
    apply Continuous.aestronglyMeasurable
    unfold windowPoleMajorant
    have hden_cont : Continuous (fun τ : ℝ => (1 + τ ^ 2) * ((σ - ρ.re) + |τ - ρ.im|) * ‖ρ‖) := by
      fun_prop
    have hden_ne : ∀ τ, (1 + τ ^ 2) * ((σ - ρ.re) + |τ - ρ.im|) * ‖ρ‖ ≠ 0 := by
      intro τ
      have hDpos : (0 : ℝ) < (σ - ρ.re) + |τ - ρ.im| := by
        rw [show (σ - ρ.re) = a from hadef.symm, show ρ.im = γ from hγdef.symm]
        have := abs_nonneg (τ - γ); linarith
      have hRnn : (0 : ℝ) < ‖ρ‖ := by rw [← hRdef]; exact hRpos
      positivity
    exact (continuous_const.mul (by fun_prop)).div hden_cont hden_ne
  refine ⟨MeasureTheory.Integrable.mono' hmajI hmeas (Filter.Eventually.of_forall (fun τ => by
    rw [Real.norm_of_nonneg (hnn τ)]; exact hdom τ)), ?_⟩
  calc (∫ τ : ℝ, windowPoleMajorant C σ ρ τ)
      ≤ ∫ τ : ℝ, (2 * Real.sqrt 2 * C * σ / R) * (1 / ((1 + |τ|) * (a + |τ - γ|))) :=
        MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall hnn) hmajI
          (Filter.Eventually.of_forall hdom)
    _ = (2 * Real.sqrt 2 * C * σ / R) * ∫ τ : ℝ, (1 / ((1 + |τ|) * (a + |τ - γ|))) :=
        MeasureTheory.integral_const_mul _ _
    _ ≤ (2 * Real.sqrt 2 * C * σ / R) * ((Km + 2 * Kt) * Real.log (2 + R) / R) := by
        apply mul_le_mul_of_nonneg_left hGtot (by positivity)
    _ = K * Real.log (2 + R) / R ^ 2 := by
        rw [hKdef]; field_simp

/-- **The two-parameter window–pole integral estimate (the isolated residue).**
On a vertical line `Re = σ` with `σ > 1`, the window envelope `‖M_g(σ+iτ)‖`
(`C/(1+τ²)` decay) integrated against the moved pole `‖s‖/(‖s−ρ‖·‖ρ‖)` is bounded
by `K·log(2+‖ρ‖)/‖ρ‖²`, uniformly over zeros `ρ` (`Re ρ < 1`, `‖ρ‖ ≥ 2`).

Mechanism (the honest gap): the cancellation `1/(s−ρ)+1/ρ = s/((s−ρ)ρ)` has
already been applied, so the integrand is `‖M_g‖·‖s‖/(‖s−ρ‖‖ρ‖)`. Split at
`|τ − Im ρ| ≤ 1`: on the *near* piece `‖s−ρ‖ ≥ σ−1` (uniform, from `Re ρ < 1 < σ`)
and the window's `C/(1+τ²)` decay controls the mass; on the *far* piece
`‖s−ρ‖ ≥ |τ − Im ρ|` and the `1/((1+|τ|)|τ−γ|)` convolution produces the `log`.
Mathlib lacks `∫ 1/√(a²+x²)`, so the sharp bound must be built by hand; this is
the single named residue of stage 3b. -/
private lemma window_pole_integral_bound
    (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g)
    (σ : ℝ) (hσ : 1 < σ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ρ : ℂ, ρ.re < 1 → 2 ≤ ‖ρ‖ →
      (∫ τ : ℝ, ‖mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ *
          ‖(σ : ℂ) + (τ : ℂ) * Complex.I‖ /
          (‖((σ : ℂ) + (τ : ℂ) * Complex.I) - ρ‖ * ‖ρ‖))
        ≤ K * Real.log (2 + ‖ρ‖) / ‖ρ‖ ^ 2 := by
  obtain ⟨C, hC⟩ := mellinWindow_decay x hx g hg σ
  have hC0 : 0 ≤ C := by
    have := le_trans (norm_nonneg _) (hC 0); simpa using this
  obtain ⟨K, hK0, hcore⟩ := windowPoleMajorant_integral_bound C σ hC0 hσ
  refine ⟨K, hK0, fun ρ hρre hρnorm => ?_⟩
  obtain ⟨hInt, hBound⟩ := hcore ρ hρre hρnorm
  have hσnn : (0 : ℝ) ≤ σ := by linarith
  have hσρ : ρ.re < σ := lt_trans hρre hσ
  have hRpos : 0 < ‖ρ‖ := lt_of_lt_of_le (by norm_num) hρnorm
  refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun τ => ?_) hInt
    (ae_of_all _ fun τ => ?_)) hBound
  · positivity
  · have ht2 : (0 : ℝ) < 1 + τ ^ 2 := by positivity
    have hDp : (0 : ℝ) < (σ - ρ.re) + |τ - ρ.im| :=
      add_pos_of_pos_of_nonneg (by linarith) (abs_nonneg _)
    have hSbound : ‖(σ : ℂ) + (τ : ℂ) * Complex.I‖ ≤ σ + |τ| := by
      rw [Complex.norm_add_mul_I,
        show σ + |τ| = Real.sqrt ((σ + |τ|) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
      apply Real.sqrt_le_sqrt; nlinarith [abs_nonneg τ, sq_abs τ, hσnn]
    have hDbound : ((σ - ρ.re) + |τ - ρ.im|) / Real.sqrt 2
        ≤ ‖(σ : ℂ) + (τ : ℂ) * Complex.I - ρ‖ := by
      set z : ℂ := (σ : ℂ) + (τ : ℂ) * Complex.I - ρ with hz
      have hre : z.re = σ - ρ.re := by
        rw [hz]; simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re,
          Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero]
      have him : z.im = τ - ρ.im := by
        rw [hz]; simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.I_re,
          Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, mul_one, zero_add, add_zero]
      have hkey : |z.re| + |z.im| ≤ Real.sqrt 2 * ‖z‖ := by
        have hL : (0 : ℝ) ≤ |z.re| + |z.im| := by positivity
        have hRnn : (0 : ℝ) ≤ Real.sqrt 2 * ‖z‖ := by positivity
        have hsq : (|z.re| + |z.im|) ^ 2 ≤ (Real.sqrt 2 * ‖z‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Complex.sq_norm,
            Complex.normSq_apply]
          nlinarith [sq_abs z.re, sq_abs z.im, add_sq_le (a := |z.re|) (b := |z.im|)]
        calc |z.re| + |z.im| = Real.sqrt ((|z.re| + |z.im|) ^ 2) := (Real.sqrt_sq hL).symm
          _ ≤ Real.sqrt ((Real.sqrt 2 * ‖z‖) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = Real.sqrt 2 * ‖z‖ := Real.sqrt_sq hRnn
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < Real.sqrt 2)]
      calc (σ - ρ.re) + |τ - ρ.im| ≤ |z.re| + |z.im| := by
            rw [hre, him]; gcongr; exact le_abs_self _
        _ ≤ Real.sqrt 2 * ‖z‖ := hkey
        _ = ‖z‖ * Real.sqrt 2 := by ring
    have hgeom := windowPole_pointwise (hC τ) (norm_nonneg _) hSbound
      hDbound hDp hRpos ht2 hC0 (add_nonneg hσnn (abs_nonneg τ))
    simpa only [windowPoleMajorant] using hgeom

/-- **The per-zero `L¹`-in-`τ` bound.** From the two-parameter residue, each
zero's integrated mass is controlled by `K·m_ρ·log(2+‖ρ‖)/‖ρ‖²` — reduce
`‖zeroTerm‖` to `m_ρ·(‖M_g‖·‖s‖/(‖s−ρ‖‖ρ‖))` via the cancellation, pull the
real constant `m_ρ` out of the integral, and apply the residue. -/
private lemma zeroTerm_integral_norm_le
    (g : ℝ → ℝ) (σ : ℝ) (hσ : 1 < σ) {K : ℝ}
    (hKbd : ∀ ρ : ℂ, ρ.re < 1 → 2 ≤ ‖ρ‖ →
      (∫ τ : ℝ, ‖mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ *
          ‖(σ : ℂ) + (τ : ℂ) * Complex.I‖ /
          (‖((σ : ℂ) + (τ : ℂ) * Complex.I) - ρ‖ * ‖ρ‖))
        ≤ K * Real.log (2 + ‖ρ‖) / ‖ρ‖ ^ 2)
    (u : XiZeros) (hu : 2 ≤ ‖u.val‖) :
    (∫ τ : ℝ, ‖zeroTerm g σ u τ‖)
      ≤ K * ((xiDivisor u.val : ℝ) * Real.log (2 + ‖u.val‖) / ‖u.val‖ ^ 2) := by
  have hre : (u.val).re < 1 := ((xi_zero_iff u.val).mp u.property).2.2
  have hu_ne : (u.val : ℂ) ≠ 0 := by
    intro h; rw [h, norm_zero] at hu; norm_num at hu
  -- pointwise: ‖zeroTerm‖ = m_ρ · (‖M_g‖·‖s‖ / (‖s−ρ‖·‖ρ‖))
  have hpt : ∀ τ : ℝ, ‖zeroTerm g σ u τ‖
      = (xiDivisor u.val : ℝ) *
        (‖mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ *
          ‖(σ : ℂ) + (τ : ℂ) * Complex.I‖ /
          (‖((σ : ℂ) + (τ : ℂ) * Complex.I) - u.val‖ * ‖u.val‖)) := by
    intro τ
    have hs_ne : (σ : ℂ) + (τ : ℂ) * Complex.I - u.val ≠ 0 := by
      intro h
      have hre2 := congrArg Complex.re h
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero,
        Complex.zero_re] at hre2
      linarith [hre, hσ]
    have hcancel : (1 : ℂ) / ((σ : ℂ) + (τ : ℂ) * Complex.I - u.val) + 1 / u.val
        = ((σ : ℂ) + (τ : ℂ) * Complex.I) /
            (((σ : ℂ) + (τ : ℂ) * Complex.I - u.val) * u.val) := by
      field_simp
      ring
    have hnorm_m : ‖(xiDivisor u.val : ℂ)‖ = (xiDivisor u.val : ℝ) := by
      rw [Complex.norm_intCast]; exact abs_of_nonneg (xiDivisor_nonneg u.val)
    simp only [zeroTerm]
    rw [hcancel, norm_mul, norm_mul, hnorm_m, norm_div, norm_mul]
    ring
  calc (∫ τ : ℝ, ‖zeroTerm g σ u τ‖)
      = ∫ τ : ℝ, (xiDivisor u.val : ℝ) *
          (‖mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ *
            ‖(σ : ℂ) + (τ : ℂ) * Complex.I‖ /
            (‖((σ : ℂ) + (τ : ℂ) * Complex.I) - u.val‖ * ‖u.val‖)) := by
        congr 1; funext τ; exact hpt τ
    _ = (xiDivisor u.val : ℝ) * ∫ τ : ℝ,
          (‖mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ *
            ‖(σ : ℂ) + (τ : ℂ) * Complex.I‖ /
            (‖((σ : ℂ) + (τ : ℂ) * Complex.I) - u.val‖ * ‖u.val‖)) :=
        MeasureTheory.integral_const_mul _ _
    _ ≤ (xiDivisor u.val : ℝ) * (K * Real.log (2 + ‖u.val‖) / ‖u.val‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hKbd u.val hre hu) (xiDivisor_nonneg u.val)
    _ = K * ((xiDivisor u.val : ℝ) * Real.log (2 + ‖u.val‖) / ‖u.val‖ ^ 2) := by ring

/-- **W3 stage 3b, summability input.** The absolute `L¹`-in-`τ` masses of the
zero terms are summable over the zeros: reduce to the two-parameter window–pole
estimate (`window_pole_integral_bound`) per zero and compare against the
log-weighted square-summable series (`xiZeros_summable_divisor_log_inv_sq`),
discarding the finitely many zeros with `‖ρ‖ < 2`. -/
private lemma zeroTerm_summable_integral_norm
    (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g)
    (σ : ℝ) (hσ : 1 < σ) :
    Summable (fun u : XiZeros => ∫ τ : ℝ, ‖zeroTerm g σ u τ‖) := by
  obtain ⟨K, hK0, hKbd⟩ := window_pole_integral_bound x hx g hg σ hσ
  -- zeros with `‖ρ‖ < 2` are finitely many; drop them
  have hs_fin : {u : XiZeros | ‖u.val‖ < 2}.Finite :=
    (xiZeros_finite_norm_le 2).subset (fun u hu => by
      simp only [Set.mem_setOf_eq] at hu ⊢; linarith)
  rw [← Set.Finite.summable_compl_iff hs_fin]
  have hmaj := (Set.Finite.summable_compl_iff hs_fin).mpr
      (xiZeros_summable_divisor_log_inv_sq.mul_left K)
  refine Summable.of_nonneg_of_le
    (fun v => integral_nonneg (fun τ => norm_nonneg _)) (fun v => ?_) hmaj
  have hv2 : 2 ≤ ‖(v.val).val‖ := not_lt.mp v.property
  exact zeroTerm_integral_norm_le g σ hσ hKbd v.val hv2

/-- **W3 stage 3b — the zero-side swap.** On a vertical line `Re = σ` avoiding
every zero of `ξ`, the `τ`-integral of the window transform against the zero
series of `ξ′/ξ` swaps with the sum over zeros. -/
private theorem mellinWindow_zero_tsum_swap
    (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g)
    (σ : ℝ) (hσ : 1 < σ) :
    (∫ τ : ℝ, mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I) *
        (∑' u : XiZeros, (xiDivisor u.val : ℂ) *
          (1 / (((σ : ℂ) + (τ : ℂ) * Complex.I) - u.val) + 1 / u.val)))
      = ∑' u : XiZeros, (xiDivisor u.val : ℂ) *
          ∫ τ : ℝ, mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I) *
            (1 / (((σ : ℂ) + (τ : ℂ) * Complex.I) - u.val) + 1 / u.val) := by
  -- every zero has `re < 1 < σ`, so the line `Re = σ` avoids all of them
  have hσ_ne : ∀ u : XiZeros, (u.val).re ≠ σ := fun u =>
    ne_of_lt (lt_trans ((xi_zero_iff u.val).mp u.property).2.2 hσ)
  have hint := integral_tsum_of_summable_integral_norm
    (F := zeroTerm g σ)
    (fun u => zeroTerm_integrable x hx g hg σ hσ_ne u)
    (zeroTerm_summable_integral_norm x hx g hg σ hσ)
  have hLHS : (∫ τ : ℝ, mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I) *
        (∑' u : XiZeros, (xiDivisor u.val : ℂ) *
          (1 / (((σ : ℂ) + (τ : ℂ) * Complex.I) - u.val) + 1 / u.val)))
      = ∫ τ : ℝ, ∑' u : XiZeros, zeroTerm g σ u τ := by
    congr 1
    funext τ
    simp only [zeroTerm]
    rw [← tsum_mul_left]
  have hRHS : (∑' u : XiZeros, (xiDivisor u.val : ℂ) *
          ∫ τ : ℝ, mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I) *
            (1 / (((σ : ℂ) + (τ : ℂ) * Complex.I) - u.val) + 1 / u.val))
      = ∑' u : XiZeros, ∫ τ : ℝ, zeroTerm g σ u τ := by
    apply tsum_congr
    intro u
    rw [← integral_const_mul]
    congr 1
    funext τ
    simp only [zeroTerm]
    ring
  rw [hLHS, hRHS]
  exact hint.symm

end RH.Thesis.Xi

end

section

open MeasureTheory Complex Real
open scoped ArithmeticFunction
open RH.Thesis RH.Thesis.ExplicitFormulaWindows RH.Thesis.GuinandWeil

namespace RH.Thesis.GuinandWeil

/-- Continuity of the window transform along a vertical line, as a function of the
imaginary part `τ`.  By `continuous_of_dominated`: the integrand is dominated by the
`τ`-independent envelope `‖g w‖·e^{(σ-½)w}` (the `τ` only contributes phase). -/
private lemma mellinWindow_vert_continuous {x : ℝ} (g : ℝ → ℝ) (hg : IsWindow x g) (σ : ℝ) :
    Continuous (fun τ : ℝ => mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I)) := by
  have hg_cont : Continuous g := hg.smooth.continuous
  have hgcs : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact
      (K := Set.Icc (-(Real.log x / 2)) (Real.log x / 2)) isCompact_Icc
    intro w hw
    rw [Set.mem_Icc, ← abs_le]
    exact not_lt.mp (fun hlt => hw (hg.support w hlt))
  set F : ℝ → ℝ → ℂ :=
    fun τ w => (g w : ℂ) * Complex.exp (((σ:ℂ) + (τ:ℂ)*Complex.I - 1/2) * (w:ℂ)) with hF
  have hEq : (fun τ : ℝ => mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I))
      = fun τ => ∫ w : ℝ, F τ w := by
    funext τ; rfl
  rw [hEq]
  set bound : ℝ → ℝ := fun w => ‖g w‖ * Real.exp ((σ - 1/2) * w) with hbound
  have hre : ∀ (τ w : ℝ),
      (((σ:ℂ) + (τ:ℂ)*Complex.I - 1/2) * (w:ℂ)).re = (σ - 1/2) * w := by
    intro τ w
    simp [Complex.add_re, Complex.sub_re, Complex.mul_re]
  apply continuous_of_dominated (bound := bound)
  · intro τ
    apply Continuous.aestronglyMeasurable
    exact (Complex.continuous_ofReal.comp hg_cont).mul
      (Complex.continuous_exp.comp (by fun_prop))
  · intro τ
    filter_upwards with w
    rw [hF]
    simp only
    rw [norm_mul, Complex.norm_real, Complex.norm_exp, hre τ w]
  · rw [hbound]
    exact ((hg_cont.norm).mul (Real.continuous_exp.comp (by fun_prop))).integrable_of_hasCompactSupport
      ((hgcs.norm).mul_right)
  · filter_upwards with w
    exact continuous_const.mul (Complex.continuous_exp.comp (by fun_prop))

/-- Absolute convergence of the prime comb weights `Λ(n)·n^{-(1+ε)}` for `ε > 0`,
from `LSeriesSummable_vonMangoldt` on `Re s > 1`. -/
private lemma comb_summable (ε : ℝ) (hε : 0 < ε) :
    Summable (fun n : ℕ => Λ n * (n : ℝ) ^ (-(1 + ε) : ℝ)) := by
  have h := (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (1 + ε : ℂ))
    (by simp; linarith)).norm
  refine h.congr ?_
  intro n
  by_cases hn : n = 0
  · simp [hn, LSeries.term]
  · rw [LSeries.term_def]
    simp only [hn, if_false, norm_div]
    rw [norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Complex.norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv]
    congr 1

/-- **W3 stage 3c — the right line becomes the comb.**  On the vertical line
`σ = 1+ε`, the vertical integral of the window transform `mellinWindow g` against
the log-derivative Dirichlet series `-ζ'/ζ = Σ Λ(n) n^{-s}` evaluates term by term
(via the right-line atom `mellinWindow_inversion`) to the prime comb.  The swap of
`∫` and `Σ` is `integral_tsum_of_summable_integral_norm`; its side conditions are
per-term integrability (window decay) and `Σ_n Λ(n) n^{-(1+ε)} < ∞`
(`LSeriesSummable_vonMangoldt`). -/
private theorem rightLine_eq_comb {x : ℝ} (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g)
    (ε : ℝ) (hε : 0 < ε) :
    ∫ τ : ℝ, mellinWindow g ((1 + ε : ℂ) + (τ : ℂ) * Complex.I) *
        (∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-((1 + ε : ℂ) + (τ : ℂ) * Complex.I)))
      = 2 * (Real.pi : ℂ) * ∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-(1 + ε : ℂ)) *
          ((g (Real.log n) : ℂ) * (Real.exp ((1 / 2 + ε) * Real.log n) : ℂ)) := by
  classical
  have hcast : ((1 + ε : ℝ) : ℂ) = (1 + ε : ℂ) := by push_cast; ring
  have hΛ0 : ((Λ 0 : ℝ) : ℂ) = 0 := by rw [ArithmeticFunction.map_zero]; simp
  -- ‖(n)^{-(1+ε)-iτ}‖ = n^{-(1+ε)}, uniformly in τ and for every n (including 0).
  have hnormcpow : ∀ (n : ℕ) (τ : ℝ),
      ‖(n : ℂ) ^ (-((1 + ε : ℂ) + (τ : ℂ) * Complex.I))‖ = (n : ℝ) ^ (-(1 + ε) : ℝ) := by
    intro n τ
    have hre : (-((1 + ε : ℂ) + (τ : ℂ) * Complex.I)).re = -(1 + ε) := by simp
    rw [norm_natCast_cpow_of_re_ne_zero n (by rw [hre]; intro h; linarith), hre]
  -- continuity of the vertical window transform on this line
  have contMW : Continuous (fun τ : ℝ => mellinWindow g ((1 + ε : ℂ) + (τ : ℂ) * Complex.I)) := by
    have := mellinWindow_vert_continuous g hg (1 + ε)
    simp only [hcast] at this
    exact this
  -- continuity of each summand
  have hContF : ∀ n : ℕ, Continuous (fun τ : ℝ =>
      mellinWindow g ((1 + ε : ℂ) + (τ : ℂ) * Complex.I) *
        ((Λ n : ℂ) * (n : ℂ) ^ (-((1 + ε : ℂ) + (τ : ℂ) * Complex.I)))) := by
    intro n
    by_cases hn : n = 0
    · subst hn
      simp only [hΛ0, zero_mul, mul_zero]
      exact continuous_const
    · have hncne : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      exact contMW.mul (continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl hncne)))
  -- pointwise norm of the summand
  have hnormF : ∀ (n : ℕ) (τ : ℝ),
      ‖mellinWindow g ((1 + ε : ℂ) + (τ : ℂ) * Complex.I) *
          ((Λ n : ℂ) * (n : ℂ) ^ (-((1 + ε : ℂ) + (τ : ℂ) * Complex.I)))‖
      = (Λ n * (n : ℝ) ^ (-(1 + ε) : ℝ)) *
          ‖mellinWindow g ((1 + ε : ℂ) + (τ : ℂ) * Complex.I)‖ := by
    intro n τ
    rw [norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, hnormcpow n τ]
    ring
  -- each summand is integrable
  have hFint : ∀ n : ℕ, Integrable (fun τ : ℝ =>
      mellinWindow g ((1 + ε : ℂ) + (τ : ℂ) * Complex.I) *
        ((Λ n : ℂ) * (n : ℂ) ^ (-((1 + ε : ℂ) + (τ : ℂ) * Complex.I)))) := by
    intro n
    obtain ⟨Cd, hCd⟩ := mellinWindow_decay x hx g hg (1 + ε)
    simp only [hcast] at hCd
    apply Integrable.mono' (g := fun τ : ℝ => (Λ n * (n : ℝ) ^ (-(1 + ε) : ℝ)) * (Cd / (1 + τ ^ 2)))
    · apply Integrable.const_mul
      have he : (fun τ : ℝ => Cd / (1 + τ ^ 2)) = fun τ => Cd * (1 + τ ^ 2)⁻¹ := by
        funext τ; rw [div_eq_mul_inv]
      rw [he]; exact integrable_inv_one_add_sq.const_mul Cd
    · exact (hContF n).aestronglyMeasurable
    · filter_upwards with τ
      rw [hnormF n τ]
      apply mul_le_mul_of_nonneg_left (hCd τ)
      exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  -- the per-term integral norms are summable
  have hFsum : Summable (fun n : ℕ => ∫ τ : ℝ,
      ‖mellinWindow g ((1 + ε : ℂ) + (τ : ℂ) * Complex.I) *
        ((Λ n : ℂ) * (n : ℂ) ^ (-((1 + ε : ℂ) + (τ : ℂ) * Complex.I)))‖) := by
    have hB0 : ∀ n : ℕ, (∫ τ : ℝ,
        ‖mellinWindow g ((1 + ε : ℂ) + (τ : ℂ) * Complex.I) *
          ((Λ n : ℂ) * (n : ℂ) ^ (-((1 + ε : ℂ) + (τ : ℂ) * Complex.I)))‖)
        = (Λ n * (n : ℝ) ^ (-(1 + ε) : ℝ)) *
            (∫ τ : ℝ, ‖mellinWindow g ((1 + ε : ℂ) + (τ : ℂ) * Complex.I)‖) := by
      intro n
      simp_rw [hnormF n]
      rw [integral_const_mul]
    simp_rw [hB0]
    exact (comb_summable ε hε).mul_right _
  -- per-term evaluation via the right-line atom
  have hB : ∀ n : ℕ, (∫ τ : ℝ,
      mellinWindow g ((1 + ε : ℂ) + (τ : ℂ) * Complex.I) *
        ((Λ n : ℂ) * (n : ℂ) ^ (-((1 + ε : ℂ) + (τ : ℂ) * Complex.I))))
      = (Λ n : ℂ) * (n : ℂ) ^ (-(1 + ε : ℂ)) *
          (2 * (Real.pi : ℂ) *
            ((g (Real.log n) : ℂ) * (Real.exp ((1 / 2 + ε) * Real.log n) : ℂ))) := by
    intro n
    rcases eq_or_ne n 0 with hn | hn
    · subst hn; simp
    · have hncne : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hpt : ∀ τ : ℝ,
          mellinWindow g ((1 + ε : ℂ) + (τ : ℂ) * Complex.I) *
            ((Λ n : ℂ) * (n : ℂ) ^ (-((1 + ε : ℂ) + (τ : ℂ) * Complex.I)))
          = ((Λ n : ℂ) * (n : ℂ) ^ (-(1 + ε : ℂ))) *
              (mellinWindow g ((1 + ε : ℂ) + (τ : ℂ) * Complex.I) *
                Complex.exp (-(τ : ℂ) * (Real.log n : ℂ) * Complex.I)) := by
        intro τ
        have hcpow : (n : ℂ) ^ (-((1 + ε : ℂ) + (τ : ℂ) * Complex.I))
            = (n : ℂ) ^ (-(1 + ε : ℂ)) *
                Complex.exp (-(τ : ℂ) * (Real.log n : ℂ) * Complex.I) := by
          rw [show -((1 + ε : ℂ) + (τ : ℂ) * Complex.I)
                = (-(1 + ε : ℂ)) + (-((τ : ℂ) * Complex.I)) from by ring,
            Complex.cpow_add _ _ hncne]
          congr 1
          rw [Complex.cpow_def_of_ne_zero hncne,
            show Complex.log (n : ℂ) = ((Real.log (n : ℝ)) : ℂ) from by
              rw [← Complex.ofReal_natCast n, ← Complex.ofReal_log (by positivity)]]
          congr 1
          push_cast; ring
        rw [hcpow]; ring
      simp_rw [hpt]
      rw [integral_const_mul]
      congr 1
      have hatom := mellinWindow_inversion x hx g hg (1 + ε) (Real.log n)
      simp only [hcast] at hatom
      have hne : (1 / (2 * (Real.pi : ℂ))) ≠ 0 :=
        one_div_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))
      rw [show ((1 : ℝ) / 2 + ε) = 1 + ε - 1 / 2 from by ring]
      apply mul_left_cancel₀ hne
      rw [hatom, ← mul_assoc,
        one_div_mul_cancel (show (2 : ℂ) * (Real.pi : ℂ) ≠ 0 from
          mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)), one_mul]
  -- assemble
  calc ∫ τ : ℝ, mellinWindow g ((1 + ε : ℂ) + (τ : ℂ) * Complex.I) *
          (∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-((1 + ε : ℂ) + (τ : ℂ) * Complex.I)))
      = ∫ τ : ℝ, ∑' n : ℕ, mellinWindow g ((1 + ε : ℂ) + (τ : ℂ) * Complex.I) *
          ((Λ n : ℂ) * (n : ℂ) ^ (-((1 + ε : ℂ) + (τ : ℂ) * Complex.I))) := by
        apply MeasureTheory.integral_congr_ae; filter_upwards with τ; rw [← tsum_mul_left]
    _ = ∑' n : ℕ, ∫ τ : ℝ, mellinWindow g ((1 + ε : ℂ) + (τ : ℂ) * Complex.I) *
          ((Λ n : ℂ) * (n : ℂ) ^ (-((1 + ε : ℂ) + (τ : ℂ) * Complex.I))) :=
        (integral_tsum_of_summable_integral_norm hFint hFsum).symm
    _ = ∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-(1 + ε : ℂ)) *
          (2 * (Real.pi : ℂ) *
            ((g (Real.log n) : ℂ) * (Real.exp ((1 / 2 + ε) * Real.log n) : ℂ))) :=
        tsum_congr hB
    _ = 2 * (Real.pi : ℂ) * ∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-(1 + ε : ℂ)) *
          ((g (Real.log n) : ℂ) * (Real.exp ((1 / 2 + ε) * Real.log n) : ℂ)) := by
        rw [← tsum_mul_left]; apply tsum_congr; intro n; ring

end RH.Thesis.GuinandWeil

end

section

open Complex MeasureTheory
open RH.Thesis RH.Thesis.Xi RH.Thesis.ExplicitFormulaWindows
open RH.Thesis.GuinandWeil

namespace RH.Thesis.PoleTerms

/-- **The split.** `logDeriv ξ = 1/s + 1/(s-1) + logDeriv Λ` on the region
`s ≠ 0`, `s ≠ 1`, `Λ(s) = completedRiemannZeta s ≠ 0` (in particular on `Re s = 1+ε`). -/
private theorem logDeriv_xi_split (s : ℂ) (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (hΛ : completedRiemannZeta s ≠ 0) :
    logDeriv xi s = 1 / s + 1 / (s - 1) + logDeriv completedRiemannZeta s := by
  set P : ℂ → ℂ := fun z => z * (z - 1) / 2 * completedRiemannZeta z with hPdef
  -- ξ agrees with the product form on the open punctured domain, a nbhd of s.
  have hopen : IsOpen ({z : ℂ | z ≠ 0} ∩ {z : ℂ | z ≠ 1}) := isOpen_ne.inter isOpen_ne
  have hnhds : ({z : ℂ | z ≠ 0} ∩ {z : ℂ | z ≠ 1}) ∈ nhds s := hopen.mem_nhds ⟨hs0, hs1⟩
  have heqf : xi =ᶠ[nhds s] P := by
    filter_upwards [hnhds] with z hz
    exact xi_eq_completed hz.1 hz.2
  have hval_eq : xi s = P s := xi_eq_completed hs0 hs1
  -- logDeriv only sees the germ.
  have hlog_eq : logDeriv xi s = logDeriv P s := by
    rw [logDeriv_apply, logDeriv_apply, heqf.deriv_eq, hval_eq]
  -- product rule on the germ
  have hpolyne : (fun z : ℂ => z * (z - 1) / 2) s ≠ 0 := by
    show s * (s - 1) / 2 ≠ 0
    exact div_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1)) two_ne_zero
  have hpolydiff : DifferentiableAt ℂ (fun z : ℂ => z * (z - 1) / 2) s := by fun_prop
  have hP_split : logDeriv P s
      = logDeriv (fun z : ℂ => z * (z - 1) / 2) s + logDeriv completedRiemannZeta s :=
    logDeriv_mul s hpolyne hΛ hpolydiff (differentiableAt_completedZeta hs0 hs1)
  -- the polynomial log-derivative is the two pole terms
  have hpoly : logDeriv (fun z : ℂ => z * (z - 1) / 2) s = 1 / s + 1 / (s - 1) := by
    rw [logDeriv_apply]
    have hd : HasDerivAt (fun z : ℂ => z * (z - 1) / 2) ((2 * s - 1) / 2) s := by
      have h1 : HasDerivAt (fun z : ℂ => z * (z - 1)) (1 * (s - 1) + s * 1) s :=
        (hasDerivAt_id s).mul ((hasDerivAt_id s).sub_const 1)
      have h2 := h1.div_const 2
      exact h2.congr_deriv (by ring)
    rw [hd.deriv]
    have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    field_simp
    ring
  rw [hlog_eq, hP_split, hpoly]

/-- **The half-line decomposition of the pole moment.** For an even window, `M₀`
splits into the two `e^{±w/2}` half-line integrals — exactly the closed forms the
two pole line-integrals reduce to (the `1/s` twin gives `∫₀^∞ g e^{-w/2}`, the
`1/(s-1)` twin gives `∫₀^∞ g e^{+w/2}`), and their sum is `M₀`. -/
private theorem poleMoment_halfline (x : ℝ) (_hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) :
    poleMoment g
      = (∫ w in Set.Ioi (0:ℝ), g w * Real.exp (-w / 2))
        + (∫ w in Set.Ioi (0:ℝ), g w * Real.exp (w / 2)) := by
  have hcont : Continuous g := hg.smooth.continuous
  have hgcs : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact
      (K := Set.Icc (-(Real.log x / 2)) (Real.log x / 2)) isCompact_Icc
    intro w hw
    rw [Set.mem_Icc]
    exact abs_le.mp (not_lt.mp fun h => (Function.mem_support.mp hw) (hg.support w h))
  have hfcont : Continuous (fun w : ℝ => g w * Real.exp (-w / 2)) :=
    hcont.mul (Real.continuous_exp.comp (by fun_prop))
  have hfcs : HasCompactSupport (fun w : ℝ => g w * Real.exp (-w / 2)) := hgcs.mul_right
  have hfint : Integrable (fun w : ℝ => g w * Real.exp (-w / 2)) :=
    hfcont.integrable_of_hasCompactSupport hfcs
  have hsplit := intervalIntegral.integral_Iic_add_Ioi (b := (0:ℝ))
    (hfint.integrableOn) (hfint.integrableOn)
  have hpm : poleMoment g = ∫ w, g w * Real.exp (-w / 2) := by unfold poleMoment; rfl
  have hrefl : (∫ w in Set.Iic (0:ℝ), g w * Real.exp (-w / 2))
      = ∫ w in Set.Ioi (0:ℝ), g w * Real.exp (w / 2) := by
    have h := integral_comp_neg_Iic (0:ℝ) (fun y : ℝ => g y * Real.exp (y / 2))
    simp only [neg_zero] at h
    rw [← h]
    apply setIntegral_congr_fun measurableSet_Iic
    intro w _
    simp only
    rw [hg.even w]
  rw [hpm, ← hsplit, hrefl, add_comm]

/-- **(D1) the `1/s` integral representation on the line** `Re s = σ > 0`:
`1/(σ+iτ) = ∫₀^∞ e^{-(σ+iτ)u} du`. -/
private theorem inv_s_integral_rep (σ τ : ℝ) (hσ : 0 < σ) :
    (∫ u in Set.Ioi (0:ℝ),
        Complex.exp (-((σ:ℂ) + (τ:ℂ) * Complex.I) * (u:ℂ)))
      = (1 : ℂ) / ((σ:ℂ) + (τ:ℂ) * Complex.I) := by
  have hare : (-((σ:ℂ) + (τ:ℂ) * Complex.I)).re < 0 := by
    rw [Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    simpa using hσ
  have h := integral_exp_mul_complex_Ioi hare (0:ℝ)
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h
  rw [h, neg_div_neg_eq]

/-- **(D2) the inner τ-integral, per u**: `∫_τ M_g(σ+iτ) e^{-(σ+iτ)u} dτ = 2π·g(u)·e^{-u/2}`.
The `e^{-σu}` factors out and the remaining kernel is exactly the Mellin inversion. -/
private theorem inner_tau_integral (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) (σ u : ℝ) :
    (∫ τ : ℝ, mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)
        * Complex.exp (-((σ:ℂ) + (τ:ℂ) * Complex.I) * (u:ℂ)))
      = ((2 * Real.pi : ℝ) : ℂ) * (g u : ℂ) * Complex.exp (-(u:ℂ) / 2) := by
  have hπ : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  -- factor the u-part: exp(-(σ+iτ)u) = exp(-σu) · exp(-iτu)
  have hpt : ∀ τ : ℝ,
      mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I) * Complex.exp (-((σ:ℂ) + (τ:ℂ) * Complex.I) * (u:ℂ))
        = Complex.exp (-(σ:ℂ) * (u:ℂ)) *
            (mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)
              * Complex.exp (-(τ:ℂ) * (u:ℂ) * Complex.I)) := by
    intro τ
    rw [show -((σ:ℂ) + (τ:ℂ) * Complex.I) * (u:ℂ)
          = (-(σ:ℂ) * (u:ℂ)) + (-(τ:ℂ) * (u:ℂ) * Complex.I) from by ring, Complex.exp_add]
    ring
  simp_rw [hpt]
  rw [MeasureTheory.integral_const_mul]
  -- the remaining τ-integral is 2π · g(u) · e^{(σ-1/2)u} by Mellin inversion
  have hinv := mellinWindow_inversion x hx g hg σ u
  have hπc : (2 * (Real.pi : ℂ)) ≠ 0 := by
    have hpne : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hπ
    simp [hpne]
  have hint : (∫ τ : ℝ, mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)
        * Complex.exp (-(τ:ℂ) * (u:ℂ) * Complex.I))
      = ((2 * Real.pi : ℝ) : ℂ) * ((g u : ℂ) * (Real.exp ((σ - 1/2) * u) : ℂ)) := by
    rw [← hinv]
    push_cast
    rw [← mul_assoc, mul_one_div, div_self hπc, one_mul]
  rw [hint, Complex.ofReal_exp]
  rw [show Complex.exp (-(σ:ℂ) * (u:ℂ)) * (((2 * Real.pi : ℝ) : ℂ) *
      ((g u : ℂ) * Complex.exp (((σ - 1/2) * u : ℝ) : ℂ)))
      = ((2 * Real.pi : ℝ) : ℂ) * (g u : ℂ) *
          (Complex.exp (-(σ:ℂ) * (u:ℂ)) * Complex.exp (((σ - 1/2) * u : ℝ) : ℂ)) from by ring]
  rw [← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- **(D3) THE BRICK — the `1/s` pole line-integral.** For `σ > 0`,
`∫_τ M_g((σ)+iτ)·(1/((σ)+iτ)) dτ = 2π · ∫₀^∞ g(w) e^{-w/2} dw`.
Route: `1/s = ∫₀^∞ e^{-su}` (D1) → Fubini (product-integrable domination
`‖M_g‖·e^{-σu} ≤ (C/(1+τ²))·e^{-σu}`) → inner τ-integral (D2). -/
private theorem pole_lineIntegral_pos (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g)
    (σ : ℝ) (hσ : 0 < σ) :
    (∫ τ : ℝ, mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)
        * (1 / ((σ:ℂ) + (τ:ℂ) * Complex.I)))
      = ((2 * Real.pi : ℝ) : ℂ)
          * ((∫ w in Set.Ioi (0:ℝ), g w * Real.exp (-w / 2) : ℝ) : ℂ) := by
  classical
  have hcont : Continuous g := hg.smooth.continuous
  have hgcs : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact
      (K := Set.Icc (-(Real.log x / 2)) (Real.log x / 2)) isCompact_Icc
    intro w hw
    rw [Set.mem_Icc]
    exact abs_le.mp (not_lt.mp fun h => (Function.mem_support.mp hw) (hg.support w h))
  -- (i) vertical-section continuity of the Mellin root (τ-uniform bound `|g|·e^{(σ-½)w}`)
  have hbound_int : Integrable (fun w : ℝ => ‖g w‖ * Real.exp ((σ - 1 / 2) * w)) :=
    (hcont.norm.mul (Real.continuous_exp.comp (by fun_prop))).integrable_of_hasCompactSupport
      (hgcs.norm.mul_right)
  have hMcont : Continuous (fun τ : ℝ => mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)) := by
    have hEq : (fun τ : ℝ => mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I))
        = fun τ : ℝ => ∫ w, (g w : ℂ) *
            Complex.exp (((σ:ℂ) + (τ:ℂ) * Complex.I - 1 / 2) * (w:ℂ)) := by
      funext τ; rfl
    rw [hEq]
    apply MeasureTheory.continuous_of_dominated
      (bound := fun w => ‖g w‖ * Real.exp ((σ - 1 / 2) * w))
    · intro τ
      exact ((Complex.continuous_ofReal.comp hcont).mul (Complex.continuous_exp.comp
        (by fun_prop))).aestronglyMeasurable
    · intro τ
      filter_upwards with w
      rw [norm_mul, Complex.norm_real, Complex.norm_exp]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply le_of_eq
      congr 1
      simp [Complex.mul_re, Complex.sub_re, Complex.add_re, Complex.mul_im, Complex.sub_im,
        Complex.add_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    · exact hbound_int
    · filter_upwards with w
      exact (Complex.continuous_ofReal.comp continuous_const).mul (Complex.continuous_exp.comp
        (by fun_prop))
  -- (ii) product-integrable domination for Fubini
  obtain ⟨C, hC⟩ := mellinWindow_decay x hx g hg σ
  have hInt : Integrable (Function.uncurry (fun (τ u : ℝ) =>
        mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)
          * Complex.exp (-((σ:ℂ) + (τ:ℂ) * Complex.I) * (u:ℂ))))
      (MeasureTheory.volume.prod (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ)))) := by
    have hφ : Integrable (fun τ : ℝ => C * (1 + τ ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.const_mul C
    have hψ : Integrable (fun u : ℝ => Real.exp (-σ * u))
        (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) := exp_neg_integrableOn_Ioi 0 hσ
    have hG := hφ.mul_prod hψ
    apply hG.mono'
    · apply Continuous.aestronglyMeasurable
      apply Continuous.mul
      · exact hMcont.comp continuous_fst
      · exact Complex.continuous_exp.comp (by fun_prop)
    · apply ae_of_all
      rintro ⟨τ, u⟩
      simp only [Function.uncurry]
      rw [norm_mul]
      have h1 : ‖mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)‖ ≤ C * (1 + τ ^ 2)⁻¹ := by
        have := hC τ; rwa [div_eq_mul_inv] at this
      have h2 : ‖Complex.exp (-((σ:ℂ) + (τ:ℂ) * Complex.I) * (u:ℂ))‖ = Real.exp (-σ * u) := by
        rw [Complex.norm_exp]
        congr 1
        simp [Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.mul_im, Complex.neg_im,
          Complex.add_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      rw [h2]
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  -- (iii) assemble: rep → pull-in → swap → inner → scale
  simp_rw [show ∀ τ : ℝ, (1 : ℂ) / ((σ:ℂ) + (τ:ℂ) * Complex.I)
      = ∫ u in Set.Ioi (0:ℝ), Complex.exp (-((σ:ℂ) + (τ:ℂ) * Complex.I) * (u:ℂ))
      from fun τ => (inv_s_integral_rep σ τ hσ).symm,
    ← MeasureTheory.integral_const_mul]
  rw [MeasureTheory.integral_integral_swap hInt]
  simp_rw [inner_tau_integral x hx g hg σ]
  have hpt : ∀ u : ℝ, ((2 * Real.pi : ℝ) : ℂ) * (g u : ℂ) * Complex.exp (-(u:ℂ) / 2)
      = ((2 * Real.pi : ℝ) : ℂ) * (((g u * Real.exp (-u / 2) : ℝ)) : ℂ) := by
    intro u
    rw [Complex.ofReal_mul (g u) (Real.exp (-u / 2)), Complex.ofReal_exp,
      show (((-u / 2 : ℝ)) : ℂ) = -(u:ℂ) / 2 from by push_cast; ring]
    ring
  simp_rw [hpt]
  rw [MeasureTheory.integral_const_mul, integral_complex_ofReal]

/-- **(D1') the `1/(s-1)` integral representation on the line** `Re s = σ > 1`. -/
private theorem inv_s1_integral_rep (σ τ : ℝ) (hσ : 1 < σ) :
    (∫ u in Set.Ioi (0:ℝ),
        Complex.exp (-(((σ:ℂ) + (τ:ℂ) * Complex.I) - 1) * (u:ℂ)))
      = (1 : ℂ) / (((σ:ℂ) + (τ:ℂ) * Complex.I) - 1) := by
  have hare : (-(((σ:ℂ) + (τ:ℂ) * Complex.I) - 1)).re < 0 := by
    simp only [Complex.neg_re, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re]
    linarith
  have h := integral_exp_mul_complex_Ioi hare (0:ℝ)
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h
  rw [h, neg_div_neg_eq]

/-- **(D2') the twin inner τ-integral** reduces to (D2): the extra `e^{u}` factors
out, so `∫_τ M_g(σ+iτ) e^{-((σ-1)+iτ)u} dτ = 2π·g(u)·e^{+u/2}`. -/
private theorem inner_tau_integral_twin (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) (σ u : ℝ) :
    (∫ τ : ℝ, mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)
        * Complex.exp (-(((σ:ℂ) + (τ:ℂ) * Complex.I) - 1) * (u:ℂ)))
      = ((2 * Real.pi : ℝ) : ℂ) * (g u : ℂ) * Complex.exp ((u:ℂ) / 2) := by
  have hpt : ∀ τ : ℝ, mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)
        * Complex.exp (-(((σ:ℂ) + (τ:ℂ) * Complex.I) - 1) * (u:ℂ))
      = Complex.exp (u:ℂ) * (mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)
          * Complex.exp (-((σ:ℂ) + (τ:ℂ) * Complex.I) * (u:ℂ))) := by
    intro τ
    rw [show -(((σ:ℂ) + (τ:ℂ) * Complex.I) - 1) * (u:ℂ)
          = (u:ℂ) + (-((σ:ℂ) + (τ:ℂ) * Complex.I) * (u:ℂ)) from by ring, Complex.exp_add]
    ring
  simp_rw [hpt]
  rw [MeasureTheory.integral_const_mul, inner_tau_integral x hx g hg σ]
  rw [show Complex.exp (u:ℂ) * (((2 * Real.pi : ℝ) : ℂ) * (g u : ℂ) * Complex.exp (-(u:ℂ) / 2))
      = ((2 * Real.pi : ℝ) : ℂ) * (g u : ℂ) * (Complex.exp (u:ℂ) * Complex.exp (-(u:ℂ) / 2))
      from by ring, ← Complex.exp_add]
  congr 2
  ring

/-- **(D3') THE TWIN — the `1/(s-1)` pole line-integral.** For `σ > 1`,
`∫_τ M_g((σ)+iτ)·(1/((σ)+iτ-1)) dτ = 2π · ∫₀^∞ g(w) e^{+w/2} dw`. -/
private theorem pole_lineIntegral_twin (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g)
    (σ : ℝ) (hσ : 1 < σ) :
    (∫ τ : ℝ, mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)
        * (1 / (((σ:ℂ) + (τ:ℂ) * Complex.I) - 1)))
      = ((2 * Real.pi : ℝ) : ℂ)
          * ((∫ w in Set.Ioi (0:ℝ), g w * Real.exp (w / 2) : ℝ) : ℂ) := by
  classical
  have hcont : Continuous g := hg.smooth.continuous
  have hgcs : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact
      (K := Set.Icc (-(Real.log x / 2)) (Real.log x / 2)) isCompact_Icc
    intro w hw
    rw [Set.mem_Icc]
    exact abs_le.mp (not_lt.mp fun h => (Function.mem_support.mp hw) (hg.support w h))
  have hbound_int : Integrable (fun w : ℝ => ‖g w‖ * Real.exp ((σ - 1 / 2) * w)) :=
    (hcont.norm.mul (Real.continuous_exp.comp (by fun_prop))).integrable_of_hasCompactSupport
      (hgcs.norm.mul_right)
  have hMcont : Continuous (fun τ : ℝ => mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)) := by
    have hEq : (fun τ : ℝ => mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I))
        = fun τ : ℝ => ∫ w, (g w : ℂ) *
            Complex.exp (((σ:ℂ) + (τ:ℂ) * Complex.I - 1 / 2) * (w:ℂ)) := by
      funext τ; rfl
    rw [hEq]
    apply MeasureTheory.continuous_of_dominated
      (bound := fun w => ‖g w‖ * Real.exp ((σ - 1 / 2) * w))
    · intro τ
      exact ((Complex.continuous_ofReal.comp hcont).mul (Complex.continuous_exp.comp
        (by fun_prop))).aestronglyMeasurable
    · intro τ
      filter_upwards with w
      rw [norm_mul, Complex.norm_real, Complex.norm_exp]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply le_of_eq
      congr 1
      simp [Complex.mul_re, Complex.sub_re, Complex.add_re, Complex.mul_im, Complex.sub_im,
        Complex.add_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    · exact hbound_int
    · filter_upwards with w
      exact (Complex.continuous_ofReal.comp continuous_const).mul (Complex.continuous_exp.comp
        (by fun_prop))
  obtain ⟨C, hC⟩ := mellinWindow_decay x hx g hg σ
  have hInt : Integrable (Function.uncurry (fun (τ u : ℝ) =>
        mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)
          * Complex.exp (-(((σ:ℂ) + (τ:ℂ) * Complex.I) - 1) * (u:ℂ))))
      (MeasureTheory.volume.prod (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ)))) := by
    have hφ : Integrable (fun τ : ℝ => C * (1 + τ ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.const_mul C
    have hψ : Integrable (fun u : ℝ => Real.exp (-(σ - 1) * u))
        (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) :=
      exp_neg_integrableOn_Ioi 0 (by linarith)
    have hG := hφ.mul_prod hψ
    apply hG.mono'
    · apply Continuous.aestronglyMeasurable
      apply Continuous.mul
      · exact hMcont.comp continuous_fst
      · exact Complex.continuous_exp.comp (by fun_prop)
    · apply ae_of_all
      rintro ⟨τ, u⟩
      simp only [Function.uncurry]
      rw [norm_mul]
      have h1 : ‖mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)‖ ≤ C * (1 + τ ^ 2)⁻¹ := by
        have := hC τ; rwa [div_eq_mul_inv] at this
      have h2 : ‖Complex.exp (-(((σ:ℂ) + (τ:ℂ) * Complex.I) - 1) * (u:ℂ))‖
          = Real.exp (-(σ - 1) * u) := by
        rw [Complex.norm_exp]
        congr 1
        simp [Complex.mul_re, Complex.sub_re, Complex.add_re, Complex.mul_im,
          Complex.sub_im, Complex.add_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
      rw [h2]
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  simp_rw [show ∀ τ : ℝ, (1 : ℂ) / (((σ:ℂ) + (τ:ℂ) * Complex.I) - 1)
      = ∫ u in Set.Ioi (0:ℝ), Complex.exp (-(((σ:ℂ) + (τ:ℂ) * Complex.I) - 1) * (u:ℂ))
      from fun τ => (inv_s1_integral_rep σ τ hσ).symm,
    ← MeasureTheory.integral_const_mul]
  rw [MeasureTheory.integral_integral_swap hInt]
  simp_rw [inner_tau_integral_twin x hx g hg σ]
  have hpt : ∀ u : ℝ, ((2 * Real.pi : ℝ) : ℂ) * (g u : ℂ) * Complex.exp ((u:ℂ) / 2)
      = ((2 * Real.pi : ℝ) : ℂ) * (((g u * Real.exp (u / 2) : ℝ)) : ℂ) := by
    intro u
    rw [Complex.ofReal_mul (g u) (Real.exp (u / 2)), Complex.ofReal_exp,
      show (((u / 2 : ℝ)) : ℂ) = (u:ℂ) / 2 from by push_cast; ring]
    ring
  simp_rw [hpt]
  rw [MeasureTheory.integral_const_mul, integral_complex_ofReal]

/-- **The two pole line-integrals sum to `2π·M₀`** — the honest decomposition:
`(1/s)`-twin + `(s-1)`-twin `= 2π·(∫₀^∞ g e^{-w/2} + ∫₀^∞ g e^{+w/2}) = 2π·M₀`,
by (D3) + (D3') + the half-line split (C). Requires `σ > 1`. -/
private theorem pole_lineIntegrals_sum (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g)
    (σ : ℝ) (hσ : 1 < σ) :
    (∫ τ : ℝ, mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)
        * (1 / ((σ:ℂ) + (τ:ℂ) * Complex.I)))
      + (∫ τ : ℝ, mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)
          * (1 / (((σ:ℂ) + (τ:ℂ) * Complex.I) - 1)))
      = ((2 * Real.pi : ℝ) : ℂ) * (poleMoment g : ℂ) := by
  rw [pole_lineIntegral_pos x hx g hg σ (by linarith),
      pole_lineIntegral_twin x hx g hg σ hσ,
      poleMoment_halfline x hx g hg]
  push_cast
  ring

/-- **The `hΛ` discharge.** `completedRiemannZeta` has no zero on `Re s > 1`.
`riemannZeta s = completedRiemannZeta s / Gammaℝ s` (`riemannZeta_def_of_ne_zero`),
so a zero of the completed zeta would force `riemannZeta s = 0`, contradicting
`riemannZeta_ne_zero_of_one_lt_re`. This discharges the `hΛ` hypothesis of
`logDeriv_xi_split` on the line `Re s = 1 + ε`. -/
private theorem completedRiemannZeta_ne_zero_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    completedRiemannZeta s ≠ 0 := by
  intro h
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp only [Complex.zero_re] at hs
    norm_num at hs
  have hz := riemannZeta_def_of_ne_zero hs0
  rw [h, zero_div] at hz
  exact riemannZeta_ne_zero_of_one_lt_re hs hz

end RH.Thesis.PoleTerms

end

section

namespace RH.Thesis.GuinandWeil

open Complex MeasureTheory Filter Set
open scoped Topology

/-- W3 stage 2b — line shift for an analytic integrand.  The two whole-line
vertical integrals of an `F` differentiable on the closed strip `a ≤ Re ≤ b`
with `C/(1+τ²)` decay agree.  Rectangle Cauchy–Goursat at heights `±T`, edges
killed as `T → ∞`. -/
private theorem lineShift_of_differentiable (F : ℂ → ℂ) (a b : ℝ) (hab : a ≤ b)
    (hd : ∀ z : ℂ, z.re ∈ Set.Icc a b → DifferentiableAt ℂ F z)
    (hdecay : ∃ C : ℝ, ∀ σ ∈ Set.Icc a b, ∀ τ : ℝ,
      ‖F (σ + τ * Complex.I)‖ ≤ C / (1 + τ ^ 2)) :
    (∫ τ : ℝ, F (a + τ * Complex.I)) = ∫ τ : ℝ, F (b + τ * Complex.I) := by
  obtain ⟨C, hC⟩ := hdecay
  set La : ℂ := ∫ τ : ℝ, F (a + τ * Complex.I) with hLa
  set Lb : ℂ := ∫ τ : ℝ, F (b + τ * Complex.I) with hLb
  -- Continuity along the two vertical lines.
  have hcont_a : Continuous (fun τ : ℝ => F (a + τ * Complex.I)) := by
    rw [continuous_iff_continuousAt]
    intro τ
    have hg : ContinuousAt (fun s : ℝ => (a + s * Complex.I : ℂ)) τ := by fun_prop
    have hre : (a + τ * Complex.I : ℂ).re ∈ Set.Icc a b := by
      have : (a + τ * Complex.I : ℂ).re = a := by simp
      rw [this]; exact Set.mem_Icc.mpr ⟨le_refl a, hab⟩
    have hFat : ContinuousAt F ((fun s : ℝ => (a + s * Complex.I : ℂ)) τ) :=
      (hd _ hre).continuousAt
    exact ContinuousAt.comp (f := fun s : ℝ => (a + s * Complex.I : ℂ)) hFat hg
  have hcont_b : Continuous (fun τ : ℝ => F (b + τ * Complex.I)) := by
    rw [continuous_iff_continuousAt]
    intro τ
    have hg : ContinuousAt (fun s : ℝ => (b + s * Complex.I : ℂ)) τ := by fun_prop
    have hre : (b + τ * Complex.I : ℂ).re ∈ Set.Icc a b := by
      have : (b + τ * Complex.I : ℂ).re = b := by simp
      rw [this]; exact Set.mem_Icc.mpr ⟨hab, le_refl b⟩
    have hFat : ContinuousAt F ((fun s : ℝ => (b + s * Complex.I : ℂ)) τ) :=
      (hd _ hre).continuousAt
    exact ContinuousAt.comp (f := fun s : ℝ => (b + s * Complex.I : ℂ)) hFat hg
  -- Integrability along the two vertical lines (dominated by `C/(1+τ²)`).
  have hint_a : Integrable (fun τ : ℝ => F (a + τ * Complex.I)) := by
    refine Integrable.mono' (integrable_inv_one_add_sq.const_mul C)
      hcont_a.aestronglyMeasurable ?_
    filter_upwards with τ
    have := hC a (Set.mem_Icc.mpr ⟨le_refl a, hab⟩) τ
    rwa [div_eq_mul_inv] at this
  have hint_b : Integrable (fun τ : ℝ => F (b + τ * Complex.I)) := by
    refine Integrable.mono' (integrable_inv_one_add_sq.const_mul C)
      hcont_b.aestronglyMeasurable ?_
    filter_upwards with τ
    have := hC b (Set.mem_Icc.mpr ⟨hab, le_refl b⟩) τ
    rwa [div_eq_mul_inv] at this
  -- Envelope tendsto helpers.
  have hden : Tendsto (fun T : ℝ => 1 + T ^ 2) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 (tendsto_pow_atTop (by norm_num))
  have hinv : Tendsto (fun T : ℝ => (1 + T ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hden
  have henv : Tendsto (fun T : ℝ => C / (1 + T ^ 2)) atTop (𝓝 0) := by
    have h := hinv.const_mul C
    simpa [div_eq_mul_inv] using h
  have hg0 : Tendsto (fun T : ℝ => C / (1 + T ^ 2) * |b - a|) atTop (𝓝 0) := by
    simpa using henv.mul_const |b - a|
  -- Horizontal edges die.
  have htop0 : Tendsto (fun T : ℝ => ∫ x in a..b, F (x + T * Complex.I)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun T => ?_) hg0
    have hpt : ∀ x ∈ Set.uIoc a b, ‖F (x + T * Complex.I)‖ ≤ C / (1 + T ^ 2) := by
      intro x hx
      rw [Set.uIoc_of_le hab] at hx
      exact hC x (Set.Ioc_subset_Icc_self hx) T
    exact intervalIntegral.norm_integral_le_of_norm_le_const hpt
  have hbot0 : Tendsto (fun T : ℝ => ∫ x in a..b, F (x + (-T) * Complex.I)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun T => ?_) hg0
    have hpt : ∀ x ∈ Set.uIoc a b, ‖F (x + (-T) * Complex.I)‖ ≤ C / (1 + T ^ 2) := by
      intro x hx
      rw [Set.uIoc_of_le hab] at hx
      have h := hC x (Set.Ioc_subset_Icc_self hx) (-T)
      rw [show (1 + (-T) ^ 2 : ℝ) = 1 + T ^ 2 from by ring] at h
      simpa using h
    exact intervalIntegral.norm_integral_le_of_norm_le_const hpt
  -- Vertical truncated integrals converge to the whole-line integrals.
  have hneg : Tendsto (fun T : ℝ => -T) atTop atBot := tendsto_neg_atTop_atBot
  have hpos : Tendsto (fun T : ℝ => T) atTop atTop := tendsto_id
  have hVa : Tendsto (fun T : ℝ => ∫ y in (-T)..T, F (a + y * Complex.I)) atTop (𝓝 La) :=
    intervalIntegral_tendsto_integral hint_a hneg hpos
  have hVb : Tendsto (fun T : ℝ => ∫ y in (-T)..T, F (b + y * Complex.I)) atTop (𝓝 Lb) :=
    intervalIntegral_tendsto_integral hint_b hneg hpos
  -- The rectangle Cauchy–Goursat identity at heights ±T.
  have hrect : ∀ T : ℝ,
      (∫ x in a..b, F (x + (-T) * Complex.I)) - (∫ x in a..b, F (x + T * Complex.I))
        + Complex.I • (∫ y in (-T)..T, F (b + y * Complex.I))
        - Complex.I • (∫ y in (-T)..T, F (a + y * Complex.I)) = 0 := by
    intro T
    have H := integral_boundary_rect_eq_zero_of_differentiableOn F
      (a + (-T) * Complex.I) (b + T * Complex.I) (by
        intro p hp
        rw [Complex.mem_reProdIm] at hp
        have hre : p.re ∈ Set.Icc a b := by
          have h1 := hp.1
          simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im, neg_zero,
            mul_zero, mul_one, sub_zero, add_zero] at h1
          rwa [Set.uIcc_of_le hab] at h1
        exact (hd p hre).differentiableWithinAt)
    simpa only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
      Complex.neg_im, neg_zero, mul_zero, mul_one, sub_zero, zero_mul, add_zero, zero_add,
      Complex.ofReal_neg] using H
  -- Combine: left vertical edge tends to two limits, hence they agree.
  have hcomb : Tendsto (fun T : ℝ =>
      (∫ x in a..b, F (x + (-T) * Complex.I)) - (∫ x in a..b, F (x + T * Complex.I))
        + Complex.I • (∫ y in (-T)..T, F (b + y * Complex.I))) atTop
      (𝓝 (0 - 0 + Complex.I • Lb)) :=
    (hbot0.sub htop0).add (hVb.const_smul Complex.I)
  have e2 : Tendsto (fun T : ℝ => Complex.I • (∫ y in (-T)..T, F (a + y * Complex.I))) atTop
      (𝓝 (0 - 0 + Complex.I • Lb)) := by
    refine hcomb.congr' ?_
    filter_upwards with T
    exact sub_eq_zero.mp (hrect T)
  have e1 : Tendsto (fun T : ℝ => Complex.I • (∫ y in (-T)..T, F (a + y * Complex.I))) atTop
      (𝓝 (Complex.I • La)) := hVa.const_smul Complex.I
  have huniq : Complex.I • La = 0 - 0 + Complex.I • Lb := tendsto_nhds_unique e1 e2
  simp only [smul_eq_mul, sub_zero, zero_add] at huniq
  exact mul_left_cancel₀ Complex.I_ne_zero huniq

end RH.Thesis.GuinandWeil

end

section

open Complex MeasureTheory
open RH.Thesis RH.Thesis.Xi
open RH.Thesis.ExplicitFormulaWindows RH.Thesis.GuinandWeil
open scoped ArithmeticFunction

namespace RH.Thesis.Assembly

/-- The driving vertical-line integral: the window's autocorrelation transform on
`Re = σ` against `ξ′/ξ`.  `zeroTransform g` is `mellinWindow (autocorr g)`. -/
private noncomputable def driver (g : ℝ → ℝ) (σ : ℝ) : ℂ :=
  ∫ τ : ℝ, zeroTransform g ((σ:ℂ)+(τ:ℂ)*Complex.I) * logDeriv xi ((σ:ℂ)+(τ:ℂ)*Complex.I)

/-- The Γ-leg of the right-line evaluation: the autocorrelation transform against
the archimedean place's log-derivative on `Re = 1+ε`. -/
private noncomputable def archLine (g : ℝ → ℝ) (ε : ℝ) : ℂ :=
  ∫ τ : ℝ, zeroTransform g ((1+ε:ℂ)+(τ:ℂ)*Complex.I)
    * logDeriv Gammaℝ ((1+ε:ℂ)+(τ:ℂ)*Complex.I)

/-- The per-zero contour integral (the object leg C evaluates). -/
private noncomputable def perZeroIntegral (g : ℝ → ℝ) (σ : ℝ) (ρ : ℂ) : ℂ :=
  ∫ τ : ℝ, zeroTransform g ((σ:ℂ)+(τ:ℂ)*Complex.I)
    * (1 / (((σ:ℂ)+(τ:ℂ)*Complex.I) - ρ) + 1 / ρ)

/-- The line mass `I₀ = ∫τ M_A(σ+iτ)` — the multiplier of the S4′ constant `B`. -/
private noncomputable def lineMass (g : ℝ → ℝ) (σ : ℝ) : ℂ :=
  ∫ τ : ℝ, zeroTransform g ((σ:ℂ)+(τ:ℂ)*Complex.I)

/-- **Definitional bridge**: the driving multiplier IS the zero transform — the
transform of the autocorrelation `A_g` equals `zeroTransform g`. -/
private lemma mellinWindow_autocorr_eq (g : ℝ → ℝ) (ρ : ℂ) :
    mellinWindow (autocorr g) ρ = zeroTransform g ρ := rfl

/-- **The autocorrelation of a window is a window at level `x²`** (even, smooth,
supported in `|t| ≤ log x = log(x²)/2`).  Feeds every leg that applies a corpus
lemma proved for `mellinWindow (·)` to the window `autocorr g`.

REMAINING: smoothness of `autocorr g` (convolution of a smooth compact-support
window with itself) and the support bound (`autocorr_eq_zero_of_window`, already
proved in `WeilForm.lean`, gives the support half). -/
private lemma autocorr_isWindow (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) :
    IsWindow (x ^ 2) (autocorr g) := by
  have hx0 : 0 < x := by linarith
  have hlog2 : Real.log (x ^ 2) = 2 * Real.log x := by
    rw [sq, Real.log_mul hx0.ne' hx0.ne']; ring
  have hgc : HasCompactSupport g := by
    refine HasCompactSupport.intro (isCompact_Icc
      (a := -(Real.log x / 2)) (b := Real.log x / 2)) ?_
    intro w hw
    have habs : Real.log x / 2 < |w| := by
      rcases abs_cases w with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        · simp only [Set.mem_Icc, not_and_or, not_le] at hw
          rcases hw with h | h <;> [skip; skip] <;> rw [h1] <;> linarith
    exact hg.support w habs
  have hloc : MeasureTheory.LocallyIntegrable g := hg.smooth.continuous.locallyIntegrable
  have hgS : ContDiff ℝ (⊤ : ℕ∞) g := hg.smooth
  have hconvDiff : ContDiff ℝ (⊤ : ℕ∞)
      (MeasureTheory.convolution g g (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume) :=
    HasCompactSupport.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hgc hloc hgS
  have heq : MeasureTheory.convolution g g (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume
      = autocorr g := by
    funext t
    have step1 : (∫ w : ℝ, g w * g (t - w)) = ∫ w : ℝ, g w * g (w - t) := by
      congr 1
      funext w
      have hev : g (t - w) = g (w - t) := by
        rw [show t - w = -(w - t) by ring, hg.even (w - t)]
      rw [hev]
    have step2 : (∫ w : ℝ, g w * g (w - t)) = ∫ w : ℝ, g w * g (w + t) := by
      calc (∫ w : ℝ, g w * g (w - t))
          = ∫ w : ℝ, g (w + t) * g (w + t - t) :=
            (MeasureTheory.integral_add_right_eq_self (fun w => g w * g (w - t)) t).symm
        _ = ∫ w : ℝ, g w * g (w + t) := by
            congr 1; funext w; rw [add_sub_cancel_right, mul_comm]
    show MeasureTheory.convolution g g (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t
        = autocorr g t
    rw [MeasureTheory.convolution_mul, step1, step2]
    rfl
  rw [heq] at hconvDiff
  refine ⟨hconvDiff, autocorr_neg g, ?_⟩
  intro w hw
  rw [hlog2] at hw
  have hw' : Real.log x < |w| := by linarith
  exact autocorr_eq_zero_of_window x hx g hg w hw'

section PrivateBricks

open scoped ArithmeticFunction

/-- Digamma's linear growth on the strip `1/4 ≤ Re z ≤ A` — brick B's helper
(`GuinandWeil.digamma_strip_growth`) re-run with the strip's right edge a
parameter; stands on `ArchKernel.digamma_eq_neg_gamma_add_tail_series`. -/
private lemma digamma_growth_strip (A : ℝ) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 1 / 4 ≤ z.re → z.re ≤ A →
      ‖Complex.digamma z‖ ≤ C * (1 + |z.im|) := by
  classical
  have hS_summable : Summable (fun n : ℕ => (4 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
    have h : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
      (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
    have h2 := (summable_nat_add_iff 1).mpr h
    push_cast at h2
    simpa [div_eq_mul_inv] using h2.mul_left (4 : ℝ)
  set S : ℝ := ∑' n : ℕ, (4 : ℝ) / ((n : ℝ) + 1) ^ 2 with hSdef
  have hS0 : 0 ≤ S := tsum_nonneg (fun n => by positivity)
  set C : ℝ := |Real.eulerMascheroniConstant| + (A + 1) * S + S + 1 with hCdef
  have hApos : (0 : ℝ) < A := by linarith
  refine ⟨C, by rw [hCdef]; positivity, ?_⟩
  intro z hz1 hz2
  have hzre_pos : 0 < z.re := by linarith
  have hterm_eq : ∀ n : ℕ, ((n : ℂ) + 1)⁻¹ - (z + (n : ℂ))⁻¹
      = (z - 1) / (((n : ℂ) + 1) * (z + (n : ℂ))) := by
    intro n
    have hn1 : ((n : ℂ) + 1) ≠ 0 := by
      have hnorm : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
        rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact norm_pos_iff.mp (by rw [hnorm]; positivity)
    have hzn : (z + (n : ℂ)) ≠ 0 := by
      intro h
      have hre : (z + (n : ℂ)).re = 0 := by rw [h]; simp
      simp only [Complex.add_re, Complex.natCast_re] at hre
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    field_simp
    ring
  have hlow : ∀ n : ℕ, ((n : ℝ) + 1 / 4) ≤ ‖z + (n : ℂ)‖ := by
    intro n
    have h := Complex.re_le_norm (z + (n : ℂ))
    simp only [Complex.add_re, Complex.natCast_re] at h
    linarith
  have hhigh : ‖z - 1‖ ≤ (A + 1) + |z.im| := by
    have h1 : ‖z‖ ≤ |z.re| + |z.im| := by
      conv_lhs => rw [← Complex.re_add_im z]
      calc ‖(z.re : ℂ) + (z.im : ℂ) * Complex.I‖
          ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |z.re| + |z.im| := by
            rw [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
    have h2 : |z.re| ≤ A := by rw [abs_le]; constructor <;> linarith
    have h3 : ‖z - 1‖ ≤ ‖z‖ + 1 := by
      calc ‖z - 1‖ = ‖z + (-1 : ℂ)‖ := by ring_nf
        _ ≤ ‖z‖ + ‖(-1 : ℂ)‖ := norm_add_le _ _
        _ = ‖z‖ + 1 := by norm_num
    linarith
  have hterm_bound : ∀ n : ℕ,
      ‖((n : ℂ) + 1)⁻¹ - (z + (n : ℂ))⁻¹‖
        ≤ ((A + 1) + |z.im|) * (4 / ((n : ℝ) + 1) ^ 2) := by
    intro n
    rw [hterm_eq n, norm_div, norm_mul]
    have hn1eq : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
      rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hzn_pos : (0 : ℝ) < ‖z + (n : ℂ)‖ := lt_of_lt_of_le (by positivity) (hlow n)
    have hAim : (0 : ℝ) < (A + 1) + |z.im| := by
      have := abs_nonneg z.im; linarith
    rw [hn1eq, show ((A + 1) + |z.im|) * (4 / ((n : ℝ) + 1) ^ 2)
        = (((A + 1) + |z.im|) * 4) / ((n : ℝ) + 1) ^ 2 from by ring,
      div_le_div_iff₀ (mul_pos (by positivity) hzn_pos) (by positivity)]
    have h3 : ((n : ℝ) + 1) / 4 ≤ (n : ℝ) + 1 / 4 := by
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have h4 : ((n : ℝ) + 1) * (((n : ℝ) + 1) / 4) ≤ ((n : ℝ) + 1) * ‖z + (n : ℂ)‖ :=
      le_trans (mul_le_mul_of_nonneg_left h3 (by positivity))
        (mul_le_mul_of_nonneg_left (hlow n) (by positivity))
    have h5 : ((n : ℝ) + 1) ^ 2 ≤ 4 * (((n : ℝ) + 1) * ‖z + (n : ℂ)‖) := by nlinarith [h4]
    have h6 : ‖z - 1‖ * ((n : ℝ) + 1) ^ 2 ≤ ((A + 1) + |z.im|) * ((n : ℝ) + 1) ^ 2 :=
      mul_le_mul_of_nonneg_right hhigh (by positivity)
    have h7 : ((A + 1) + |z.im|) * ((n : ℝ) + 1) ^ 2
        ≤ ((A + 1) + |z.im|) * (4 * (((n : ℝ) + 1) * ‖z + (n : ℂ)‖)) :=
      mul_le_mul_of_nonneg_left h5 hAim.le
    calc ‖z - 1‖ * ((n : ℝ) + 1) ^ 2
        ≤ ((A + 1) + |z.im|) * ((n : ℝ) + 1) ^ 2 := h6
      _ ≤ ((A + 1) + |z.im|) * (4 * (((n : ℝ) + 1) * ‖z + (n : ℂ)‖)) := h7
      _ = ((A + 1) + |z.im|) * 4 * (((n : ℝ) + 1) * ‖z + (n : ℂ)‖) := by ring
  have hsummable_terms : Summable (fun n : ℕ => ‖((n : ℂ) + 1)⁻¹ - (z + (n : ℂ))⁻¹‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hterm_bound
      (hS_summable.mul_left ((A + 1) + |z.im|))
  have hsum_le : (∑' n : ℕ, ‖((n : ℂ) + 1)⁻¹ - (z + (n : ℂ))⁻¹‖)
      ≤ ((A + 1) + |z.im|) * S := by
    calc (∑' n : ℕ, ‖((n : ℂ) + 1)⁻¹ - (z + (n : ℂ))⁻¹‖)
        ≤ ∑' n : ℕ, ((A + 1) + |z.im|) * (4 / ((n : ℝ) + 1) ^ 2) :=
          hsummable_terms.tsum_le_tsum hterm_bound (hS_summable.mul_left _)
      _ = ((A + 1) + |z.im|) * S := tsum_mul_left
  have hdig_eq := ArchKernel.digamma_eq_neg_gamma_add_tail_series hzre_pos
  rw [hdig_eq]
  have h1 : ‖(-(Real.eulerMascheroniConstant : ℂ))‖ = |Real.eulerMascheroniConstant| := by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
  have h2 : ‖∑' n : ℕ, (((n : ℂ) + 1)⁻¹ - (z + (n : ℂ))⁻¹)‖ ≤ ((A + 1) + |z.im|) * S :=
    le_trans (norm_tsum_le_tsum_norm hsummable_terms) hsum_le
  have hmul : S * |z.im| ≤ C * |z.im| := by
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg z.im)
    rw [hCdef]
    nlinarith [abs_nonneg Real.eulerMascheroniConstant, hS0, hApos]
  have hfirst : |Real.eulerMascheroniConstant| + (A + 1) * S ≤ C := by
    rw [hCdef]; linarith
  calc ‖(-(Real.eulerMascheroniConstant : ℂ))
        + ∑' n : ℕ, (((n : ℂ) + 1)⁻¹ - (z + (n : ℂ))⁻¹)‖
      ≤ ‖(-(Real.eulerMascheroniConstant : ℂ))‖
        + ‖∑' n : ℕ, (((n : ℂ) + 1)⁻¹ - (z + (n : ℂ))⁻¹)‖ := norm_add_le _ _
    _ ≤ |Real.eulerMascheroniConstant| + ((A + 1) + |z.im|) * S := by rw [h1]; linarith [h2]
    _ = (|Real.eulerMascheroniConstant| + (A + 1) * S) + S * |z.im| := by ring
    _ ≤ C + C * |z.im| := add_le_add hfirst hmul
    _ = C * (1 + |z.im|) := by ring

/-- Brick B widened: linear growth of `logDeriv Γℝ` on the strip `1/2 ≤ Re ≤ b`
for an arbitrary right edge (`ArchWeld.logDeriv_Gammaℝ` + the widened digamma
strip growth at `z = s/2`). -/
private lemma logDeriv_Gammaℝ_growth_wide (b : ℝ) (hb : 1 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ τ : ℝ, 1 / 2 ≤ σ → σ ≤ b →
      ‖logDeriv Gammaℝ ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ C * (1 + |τ|) := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := digamma_growth_strip (b / 2 + 1) (by linarith)
  have hlogpi_nonneg : 0 ≤ Real.log Real.pi :=
    Real.log_nonneg (by linarith [Real.pi_gt_three])
  refine ⟨Real.log Real.pi / 2 + C₀ / 2, by positivity, ?_⟩
  intro σ τ hσ1 hσ2
  set s : ℂ := (σ : ℂ) + (τ : ℂ) * Complex.I with hsdef
  have hsre : s.re = σ := by rw [hsdef]; simp
  have hsim : s.im = τ := by rw [hsdef]; simp
  have hsre_pos : 0 < s.re := by rw [hsre]; linarith
  have heq := RH.Thesis.ArchWeld.logDeriv_Gammaℝ hsre_pos
  have hzre1 : (1 : ℝ) / 4 ≤ (s / 2).re := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re, hsre]; linarith
  have hzre2 : (s / 2).re ≤ b / 2 + 1 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re, hsre]; linarith
  have hzim : (s / 2).im = τ / 2 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im, hsim]
  have hdig := hC₀ (s / 2) hzre1 hzre2
  rw [hzim] at hdig
  have h1 : ‖(-(Real.log Real.pi : ℂ)) / 2‖ = Real.log Real.pi / 2 := by
    rw [show (-(Real.log Real.pi : ℂ)) / 2 = (((-(Real.log Real.pi) / 2 : ℝ)) : ℂ) by
        push_cast; ring,
      Complex.norm_real, Real.norm_of_nonpos (by linarith)]
    ring
  have h2 : ‖Complex.digamma (s / 2) / 2‖ ≤ (C₀ * (1 + |τ / 2|)) / 2 := by
    rw [norm_div]
    have hn2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [hn2]
    exact div_le_div_of_nonneg_right hdig (by norm_num)
  have h3 : |τ / 2| ≤ |τ| := by
    rw [abs_div, show |(2 : ℝ)| = 2 from by norm_num]
    linarith [abs_nonneg τ]
  calc ‖logDeriv Gammaℝ s‖
      = ‖(-(Real.log Real.pi : ℂ)) / 2 + Complex.digamma (s / 2) / 2‖ := by rw [heq]
    _ ≤ ‖(-(Real.log Real.pi : ℂ)) / 2‖ + ‖Complex.digamma (s / 2) / 2‖ := norm_add_le _ _
    _ ≤ Real.log Real.pi / 2 + (C₀ * (1 + |τ / 2|)) / 2 := by rw [h1]; linarith [h2]
    _ ≤ (Real.log Real.pi / 2 + C₀ / 2) * (1 + |τ|) := by nlinarith [h3, hC₀0, abs_nonneg τ]

/-- The Γℝ-factor commutes with conjugation (Schwarz reflection of the arch
factor): `Γℝ(conj s) = conj (Γℝ s)`, from `Complex.Gamma_conj` and
`Complex.cpow_conj` at the positive-real base `π`. -/
private lemma Gammaℝ_conj_comm (s : ℂ) :
    Gammaℝ ((starRingEnd ℂ) s) = (starRingEnd ℂ) (Gammaℝ s) := by
  rw [Gammaℝ_def, Gammaℝ_def, map_mul]
  have h2conj : (starRingEnd ℂ) (2 : ℂ) = 2 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
  congr 1
  · have harg : ((Real.pi : ℂ)).arg ≠ Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le]
      exact fun h => Real.pi_ne_zero h.symm
    have h := Complex.cpow_conj (Real.pi : ℂ) (-s / 2) harg
    rw [Complex.conj_ofReal] at h
    rw [show -((starRingEnd ℂ) s) / 2 = (starRingEnd ℂ) (-s / 2) from by
      rw [map_div₀, map_neg, h2conj]]
    exact h
  · rw [show ((starRingEnd ℂ) s) / 2 = (starRingEnd ℂ) (s / 2) from by
      rw [map_div₀, h2conj]]
    exact Complex.Gamma_conj (s / 2)

/-- Conjugation symmetry of the Γ-factor's log-derivative on `Re > 0` — the
reflection lifted through the derivative (`HasDerivAt.conj_conj`). -/
private lemma logDeriv_Gammaℝ_conj {s : ℂ} (hs : 0 < s.re) :
    logDeriv Gammaℝ ((starRingEnd ℂ) s) = (starRingEnd ℂ) (logDeriv Gammaℝ s) := by
  have hdiff : DifferentiableAt ℂ Gammaℝ s :=
    RH.Thesis.ArchWeld.differentiableAt_Gammaℝ hs
  have hcc := hdiff.hasDerivAt.conj_conj
  have hfun : (starRingEnd ℂ) ∘ Gammaℝ ∘ (starRingEnd ℂ) = Gammaℝ := by
    funext z
    simp only [Function.comp_apply]
    rw [Gammaℝ_conj_comm z, starRingEnd_self_apply]
  rw [hfun] at hcc
  have hderiv_conj : deriv Gammaℝ ((starRingEnd ℂ) s) = (starRingEnd ℂ) (deriv Gammaℝ s) :=
    hcc.deriv
  rw [logDeriv_apply, logDeriv_apply, hderiv_conj, Gammaℝ_conj_comm s, ← map_div₀]

/-- The cosine transform is even in `τ`. -/
private lemma cosTransform_even (g : ℝ → ℝ) (τ : ℝ) :
    cosTransform g (-τ) = cosTransform g τ := by
  unfold cosTransform
  congr 1
  funext w
  rw [show -τ * w = -(τ * w) by ring, Real.cos_neg]

/-- Quartic decay of the driving multiplier on any vertical line — the square
shape `zeroTransform = mellinWindow²` (`zeroTransform_sq`) against
`mellinWindow_decay`. -/
private lemma zeroTransform_line_decay (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ)
    (hg : IsWindow x g) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ,
      ‖zeroTransform g ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ C / ((1 + τ ^ 2) ^ 2) := by
  obtain ⟨C₀, hC₀⟩ := mellinWindow_decay x hx g hg σ
  have hC₀0 : 0 ≤ C₀ := by
    have h := hC₀ 0
    norm_num at h
    exact le_trans (norm_nonneg _) h
  refine ⟨C₀ ^ 2, sq_nonneg _, fun τ => ?_⟩
  rw [zeroTransform_sq x g hg, norm_pow]
  calc ‖mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ^ 2
      ≤ (C₀ / (1 + τ ^ 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hC₀ τ) 2
    _ = C₀ ^ 2 / (1 + τ ^ 2) ^ 2 := by rw [div_pow]

/-- Continuity of the driving multiplier along any vertical line
(`mellinWindow_vert_continuous` at the window `autocorr g`). -/
private lemma zeroTransform_line_continuous (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ)
    (hg : IsWindow x g) (σ : ℝ) :
    Continuous (fun τ : ℝ => zeroTransform g ((σ : ℂ) + (τ : ℂ) * Complex.I)) :=
  mellinWindow_vert_continuous (autocorr g) (autocorr_isWindow x hx g hg) σ

/-- The four-way pointwise split of `logDeriv ξ` on a line `Re = σ > 1`:
`logDeriv ξ = 1/s + 1/(s−1) + logDeriv Γℝ − Σ Λ(n)·n^{−s}`
(`PoleTerms.logDeriv_xi_split` + the germ factorization `Λ = Γℝ·ζ` + Mathlib's
`LSeries_vonMangoldt_eq_deriv_riemannZeta_div`). -/
private lemma logDeriv_xi_line_split (σ : ℝ) (hσ : 1 < σ) (τ : ℝ) :
    logDeriv xi ((σ : ℂ) + (τ : ℂ) * Complex.I)
      = 1 / ((σ : ℂ) + (τ : ℂ) * Complex.I)
        + 1 / (((σ : ℂ) + (τ : ℂ) * Complex.I) - 1)
        + logDeriv Gammaℝ ((σ : ℂ) + (τ : ℂ) * Complex.I)
        - ∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I)) := by
  set s : ℂ := (σ : ℂ) + (τ : ℂ) * Complex.I with hsdef
  have hsre : s.re = σ := by rw [hsdef]; simp
  have hone : (1 : ℝ) < s.re := by rw [hsre]; exact hσ
  have hs0 : s ≠ 0 := by
    intro h; rw [h, Complex.zero_re] at hsre; linarith
  have hs1 : s ≠ 1 := by
    intro h; rw [h, Complex.one_re] at hsre; linarith
  have hΛs : completedRiemannZeta s ≠ 0 :=
    RH.Thesis.PoleTerms.completedRiemannZeta_ne_zero_of_one_lt_re hone
  have hζne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hone
  have hGne : Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)
  have hsplit := RH.Thesis.PoleTerms.logDeriv_xi_split s hs0 hs1 hΛs
  have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have heqf : completedRiemannZeta =ᶠ[nhds s] fun z => Gammaℝ z * riemannZeta z := by
    filter_upwards [hopen.mem_nhds hone] with z hz
    have hz0 : z ≠ 0 := by
      intro h; rw [h, Complex.zero_re] at hz; linarith
    have hGz : Gammaℝ z ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)
    rw [riemannZeta_def_of_ne_zero hz0]
    field_simp
  have hlogeq : logDeriv completedRiemannZeta s
      = logDeriv (fun z => Gammaℝ z * riemannZeta z) s := by
    rw [logDeriv_apply, logDeriv_apply, heqf.deriv_eq, heqf.eq_of_nhds]
  have hmul := logDeriv_mul s hGne hζne
    (RH.Thesis.ArchWeld.differentiableAt_Gammaℝ (by linarith : 0 < s.re))
    (differentiableAt_riemannZeta hs1)
  have hLS := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hone
  have hΛ0 : ((Λ 0 : ℝ) : ℂ) = 0 := by rw [ArithmeticFunction.map_zero]; simp
  have hLseq : LSeries (fun n => (Λ n : ℂ)) s
      = ∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-s) := by
    unfold LSeries
    exact tsum_congr fun n => LSeries.term_def₀ hΛ0 s n
  have hzeta_log : logDeriv riemannZeta s = -∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-s) := by
    rw [logDeriv_apply, ← hLseq, hLS]
    ring
  rw [hsplit, hlogeq, hmul, hzeta_log]
  ring

/-- The four line pieces of the driver are individually integrable — window
decay² against bounded (poles, comb) or linear-growth (Γ) multipliers. -/
private lemma driver_pieces_integrable (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ)
    (hg : IsWindow x g) (σ : ℝ) (hσ : 1 < σ) :
    Integrable (fun τ : ℝ => zeroTransform g ((σ : ℂ) + (τ : ℂ) * Complex.I)
        * (1 / ((σ : ℂ) + (τ : ℂ) * Complex.I)))
    ∧ Integrable (fun τ : ℝ => zeroTransform g ((σ : ℂ) + (τ : ℂ) * Complex.I)
        * (1 / (((σ : ℂ) + (τ : ℂ) * Complex.I) - 1)))
    ∧ Integrable (fun τ : ℝ => zeroTransform g ((σ : ℂ) + (τ : ℂ) * Complex.I)
        * logDeriv Gammaℝ ((σ : ℂ) + (τ : ℂ) * Complex.I))
    ∧ Integrable (fun τ : ℝ => zeroTransform g ((σ : ℂ) + (τ : ℂ) * Complex.I)
        * ∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))) := by
  obtain ⟨C, hC0, hC⟩ := zeroTransform_line_decay x hx g hg σ
  have hAcont := zeroTransform_line_continuous x hx g hg σ
  have hline : Continuous (fun τ : ℝ => (σ : ℂ) + (τ : ℂ) * Complex.I) := by fun_prop
  have hre : ∀ τ : ℝ, ((σ : ℂ) + (τ : ℂ) * Complex.I).re = σ := by
    intro τ; simp
  have hsne : ∀ τ : ℝ, ((σ : ℂ) + (τ : ℂ) * Complex.I) ≠ 0 := by
    intro τ h
    have := hre τ; rw [h, Complex.zero_re] at this; linarith
  have hs1ne : ∀ τ : ℝ, (((σ : ℂ) + (τ : ℂ) * Complex.I) - 1) ≠ 0 := by
    intro τ h
    have h2 : ((((σ : ℂ) + (τ : ℂ) * Complex.I) - 1)).re = σ - 1 := by simp
    rw [h, Complex.zero_re] at h2; linarith
  have hnorm_s : ∀ τ : ℝ, σ ≤ ‖(σ : ℂ) + (τ : ℂ) * Complex.I‖ := by
    intro τ
    have h := Complex.abs_re_le_norm ((σ : ℂ) + (τ : ℂ) * Complex.I)
    rwa [hre τ, abs_of_pos (by linarith : (0 : ℝ) < σ)] at h
  have hnorm_s1 : ∀ τ : ℝ, σ - 1 ≤ ‖((σ : ℂ) + (τ : ℂ) * Complex.I) - 1‖ := by
    intro τ
    have h := Complex.abs_re_le_norm (((σ : ℂ) + (τ : ℂ) * Complex.I) - 1)
    have h2 : ((((σ : ℂ) + (τ : ℂ) * Complex.I) - 1)).re = σ - 1 := by simp
    rwa [h2, abs_of_pos (by linarith : (0 : ℝ) < σ - 1)] at h
  have hquart : ∀ τ : ℝ, C / ((1 + τ ^ 2) ^ 2) ≤ C / (1 + τ ^ 2) := by
    intro τ
    exact div_le_div_of_nonneg_left hC0 (by positivity)
      (by nlinarith [sq_nonneg τ] : (1 + τ ^ 2) ≤ (1 + τ ^ 2) ^ 2)
  have hmaj : ∀ K : ℝ, Integrable (fun τ : ℝ => K * (1 + τ ^ 2)⁻¹) :=
    fun K => integrable_inv_one_add_sq.const_mul K
  have h1 : Integrable (fun τ : ℝ => zeroTransform g ((σ : ℂ) + (τ : ℂ) * Complex.I)
      * (1 / ((σ : ℂ) + (τ : ℂ) * Complex.I))) := by
    refine Integrable.mono' (hmaj (C * (1 / σ)))
      ((hAcont.mul (Continuous.div continuous_const hline hsne)).aestronglyMeasurable) ?_
    filter_upwards with τ
    rw [norm_mul]
    have hb1 : ‖(1 : ℂ) / ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ 1 / σ := by
      rw [norm_div, norm_one]
      exact one_div_le_one_div_of_le (by linarith) (hnorm_s τ)
    calc ‖zeroTransform g ((σ : ℂ) + (τ : ℂ) * Complex.I)‖
          * ‖(1 : ℂ) / ((σ : ℂ) + (τ : ℂ) * Complex.I)‖
        ≤ (C / (1 + τ ^ 2)) * (1 / σ) :=
          mul_le_mul (le_trans (hC τ) (hquart τ)) hb1 (norm_nonneg _) (by positivity)
      _ = C * (1 / σ) * (1 + τ ^ 2)⁻¹ := by
          rw [div_eq_mul_inv]; ring
  have h2 : Integrable (fun τ : ℝ => zeroTransform g ((σ : ℂ) + (τ : ℂ) * Complex.I)
      * (1 / (((σ : ℂ) + (τ : ℂ) * Complex.I) - 1))) := by
    refine Integrable.mono' (hmaj (C * (1 / (σ - 1))))
      ((hAcont.mul (Continuous.div continuous_const (hline.sub continuous_const)
        hs1ne)).aestronglyMeasurable) ?_
    filter_upwards with τ
    rw [norm_mul]
    have hb2 : ‖(1 : ℂ) / (((σ : ℂ) + (τ : ℂ) * Complex.I) - 1)‖ ≤ 1 / (σ - 1) := by
      rw [norm_div, norm_one]
      exact one_div_le_one_div_of_le (by linarith) (hnorm_s1 τ)
    calc ‖zeroTransform g ((σ : ℂ) + (τ : ℂ) * Complex.I)‖
          * ‖(1 : ℂ) / (((σ : ℂ) + (τ : ℂ) * Complex.I) - 1)‖
        ≤ (C / (1 + τ ^ 2)) * (1 / (σ - 1)) :=
          mul_le_mul (le_trans (hC τ) (hquart τ)) hb2 (norm_nonneg _) (by positivity)
      _ = C * (1 / (σ - 1)) * (1 + τ ^ 2)⁻¹ := by
          rw [div_eq_mul_inv]; ring
  obtain ⟨C₁, hC₁0, hC₁⟩ := logDeriv_Gammaℝ_growth_wide σ (by linarith)
  have h3 : Integrable (fun τ : ℝ => zeroTransform g ((σ : ℂ) + (τ : ℂ) * Complex.I)
      * logDeriv Gammaℝ ((σ : ℂ) + (τ : ℂ) * Complex.I)) := by
    have hp3cont : Continuous (fun τ : ℝ =>
        zeroTransform g ((σ : ℂ) + (τ : ℂ) * Complex.I)
          * logDeriv Gammaℝ ((σ : ℂ) + (τ : ℂ) * Complex.I)) := by
      have hp3eq : (fun τ : ℝ => zeroTransform g ((σ : ℂ) + (τ : ℂ) * Complex.I)
          * logDeriv Gammaℝ ((σ : ℂ) + (τ : ℂ) * Complex.I))
          = fun τ : ℝ => (fun z => (mellinWindow g z) ^ 2 * logDeriv Gammaℝ z)
              ((σ : ℂ) + (τ : ℂ) * Complex.I) := by
        funext τ
        rw [zeroTransform_sq x g hg]
      rw [hp3eq]
      refine continuous_iff_continuousAt.mpr fun τ => ?_
      have hFat : ContinuousAt (fun z => (mellinWindow g z) ^ 2 * logDeriv Gammaℝ z)
          ((fun τ : ℝ => (σ : ℂ) + (τ : ℂ) * Complex.I) τ) :=
        (mellinWindow_mul_logDeriv_Gammaℝ_differentiableAt x hx g hg _
          (by rw [hre τ]; linarith)).continuousAt
      exact ContinuousAt.comp (f := fun τ : ℝ => (σ : ℂ) + (τ : ℂ) * Complex.I)
        hFat hline.continuousAt
    refine Integrable.mono' (hmaj (2 * C * C₁)) hp3cont.aestronglyMeasurable ?_
    filter_upwards with τ
    rw [norm_mul]
    have hgr := hC₁ σ τ (by linarith) le_rfl
    have ht : (0 : ℝ) < 1 + τ ^ 2 := by positivity
    have habs : 1 + |τ| ≤ 2 * (1 + τ ^ 2) := by
      nlinarith [sq_nonneg (|τ| - 1), sq_abs τ]
    calc ‖zeroTransform g ((σ : ℂ) + (τ : ℂ) * Complex.I)‖
          * ‖logDeriv Gammaℝ ((σ : ℂ) + (τ : ℂ) * Complex.I)‖
        ≤ (C / ((1 + τ ^ 2) ^ 2)) * (C₁ * (1 + |τ|)) :=
          mul_le_mul (hC τ) hgr (norm_nonneg _) (by positivity)
      _ ≤ 2 * C * C₁ * (1 + τ ^ 2)⁻¹ := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          have hmulkey : C * C₁ * (1 + |τ|) ≤ C * C₁ * (2 * (1 + τ ^ 2)) :=
            mul_le_mul_of_nonneg_left habs (mul_nonneg hC0 hC₁0.le)
          have hinv : 2 * C * C₁ * (1 + τ ^ 2)⁻¹ * (1 + τ ^ 2) ^ 2
              = 2 * C * C₁ * (1 + τ ^ 2) := by
            rw [show 2 * C * C₁ * (1 + τ ^ 2)⁻¹ * (1 + τ ^ 2) ^ 2
                = 2 * C * C₁ * (1 + τ ^ 2) * ((1 + τ ^ 2)⁻¹ * (1 + τ ^ 2)) from by ring,
              inv_mul_cancel₀ ht.ne', mul_one]
          rw [hinv]
          nlinarith [hmulkey]
  have hnormcpow : ∀ (n : ℕ) (τ : ℝ),
      ‖(n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))‖ = (n : ℝ) ^ (-σ : ℝ) := by
    intro n τ
    have hre' : (-((σ : ℂ) + (τ : ℂ) * Complex.I)).re = -σ := by simp
    rw [norm_natCast_cpow_of_re_ne_zero n (by rw [hre']; intro h; linarith), hre']
  have hZsum : Summable (fun n : ℕ => Λ n * (n : ℝ) ^ (-σ : ℝ)) := by
    have h := comb_summable (σ - 1) (by linarith)
    refine h.congr fun n => ?_
    rw [show (-(1 + (σ - 1)) : ℝ) = -σ by ring]
  set Z : ℝ := ∑' n : ℕ, Λ n * (n : ℝ) ^ (-σ : ℝ) with hZdef
  have hnorm_term : ∀ (τ : ℝ) (n : ℕ),
      ‖(Λ n : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))‖
        = Λ n * (n : ℝ) ^ (-σ : ℝ) := by
    intro τ n
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, hnormcpow n τ]
  have htsum_bd : ∀ τ : ℝ,
      ‖∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))‖ ≤ Z := by
    intro τ
    have hsum_norm : Summable (fun n : ℕ =>
        ‖(Λ n : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))‖) :=
      hZsum.congr fun n => (hnorm_term τ n).symm
    calc ‖∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))‖
        ≤ ∑' n : ℕ, ‖(Λ n : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))‖ :=
          norm_tsum_le_tsum_norm hsum_norm
      _ = Z := by rw [hZdef]; exact tsum_congr (hnorm_term τ)
  have htsum_cont : Continuous (fun τ : ℝ =>
      ∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))) := by
    refine continuous_tsum (fun n => ?_) hZsum (fun n τ => le_of_eq (hnorm_term τ n))
    rcases eq_or_ne n 0 with hn | hn
    · have hΛ0 : ((Λ 0 : ℝ) : ℂ) = 0 := by rw [ArithmeticFunction.map_zero]; simp
      subst hn
      simp only [hΛ0, zero_mul]
      exact continuous_const
    · have hncne : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      exact continuous_const.mul
        (Continuous.const_cpow (by fun_prop) (Or.inl hncne))
  have h4 : Integrable (fun τ : ℝ => zeroTransform g ((σ : ℂ) + (τ : ℂ) * Complex.I)
      * ∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))) := by
    refine Integrable.mono' (hmaj (C * Z))
      ((hAcont.mul htsum_cont).aestronglyMeasurable) ?_
    filter_upwards with τ
    rw [norm_mul]
    calc ‖zeroTransform g ((σ : ℂ) + (τ : ℂ) * Complex.I)‖
          * ‖∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))‖
        ≤ (C / (1 + τ ^ 2)) * Z := by
          have hZ0 : 0 ≤ Z := tsum_nonneg fun n =>
            mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
              (Real.rpow_nonneg (Nat.cast_nonneg n) _)
          exact mul_le_mul (le_trans (hC τ) (hquart τ)) (htsum_bd τ) (norm_nonneg _)
            (by positivity)
      _ = C * Z * (1 + τ ^ 2)⁻¹ := by rw [div_eq_mul_inv]; ring
  exact ⟨h1, h2, h3, h4⟩

/-- The comb's tsum collapses to `primeComb`: the weights fold
(`n^{−(1+ε)}·e^{(1/2+ε)·log n} = n^{−1/2}`) and the window's own support law
(`autocorr_eq_zero_of_window`) truncates the sum at `n ≤ x`. -/
private lemma comb_tsum_eq_primeComb (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ)
    (hg : IsWindow x g) (ε : ℝ) (_hε : 0 < ε) :
    (∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-((1 + ε : ℝ) : ℂ))
        * ((autocorr g (Real.log n) : ℂ) * (Real.exp ((1 / 2 + ε) * Real.log n) : ℂ)))
      = ((primeComb x g : ℝ) : ℂ) := by
  have hvanish : ∀ n ∉ Finset.Icc 1 ⌊x⌋₊,
      (Λ n : ℂ) * (n : ℂ) ^ (-((1 + ε : ℝ) : ℂ))
        * ((autocorr g (Real.log n) : ℂ)
            * (Real.exp ((1 / 2 + ε) * Real.log n) : ℂ)) = 0 := by
    intro n hn
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
    rcases hn with h0 | hbig
    · have hn0 : n = 0 := by omega
      subst hn0
      simp
    · have hnx : x < (n : ℝ) := by
        have h1 := Nat.lt_floor_add_one x
        have h2 : (⌊x⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hbig
        linarith
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
      have hlog : Real.log x < |Real.log n| := by
        have hlt : Real.log x < Real.log n := Real.log_lt_log (by linarith) hnx
        rwa [abs_of_nonneg (Real.log_nonneg hn1)]
      rw [autocorr_eq_zero_of_window x hx g hg _ hlog]
      simp
  rw [tsum_eq_sum hvanish]
  unfold primeComb
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  obtain ⟨hn1, hnx⟩ := Finset.mem_Icc.mp hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    linarith
  have hcpow : (n : ℂ) ^ (-((1 + ε : ℝ) : ℂ)) = (((n : ℝ) ^ (-(1 + ε) : ℝ) : ℝ) : ℂ) := by
    rw [show -((1 + ε : ℝ) : ℂ) = ((-(1 + ε) : ℝ) : ℂ) by push_cast; ring,
      show (n : ℂ) = (((n : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_cpow hn0.le]
  have hexp : Real.exp ((1 / 2 + ε) * Real.log n) = (n : ℝ) ^ ((1 / 2 + ε) : ℝ) := by
    rw [Real.rpow_def_of_pos hn0, mul_comm]
  have hmulr : (n : ℝ) ^ (-(1 + ε) : ℝ) * (n : ℝ) ^ ((1 / 2 + ε) : ℝ)
      = (n : ℝ) ^ (-(1 / 2) : ℝ) := by
    rw [← Real.rpow_add hn0]
    congr 1
    ring
  have hsqrt : (n : ℝ) ^ (-(1 / 2) : ℝ) = 1 / Real.sqrt n := by
    rw [Real.rpow_neg hn0.le, Real.sqrt_eq_rpow]
    exact (one_div _).symm
  have hreal : Λ n * (n : ℝ) ^ (-(1 + ε) : ℝ)
        * (autocorr g (Real.log n) * (n : ℝ) ^ ((1 / 2 + ε) : ℝ))
      = Λ n / Real.sqrt n * autocorr g (Real.log n) := by
    rw [show Λ n * (n : ℝ) ^ (-(1 + ε) : ℝ)
          * (autocorr g (Real.log n) * (n : ℝ) ^ ((1 / 2 + ε) : ℝ))
        = Λ n * ((n : ℝ) ^ (-(1 + ε) : ℝ) * (n : ℝ) ^ ((1 / 2 + ε) : ℝ))
          * autocorr g (Real.log n) from by ring,
      hmulr, hsqrt]
    ring
  calc (Λ n : ℂ) * (n : ℂ) ^ (-((1 + ε : ℝ) : ℂ))
        * ((autocorr g (Real.log n) : ℂ) * (Real.exp ((1 / 2 + ε) * Real.log n) : ℂ))
      = ((Λ n * (n : ℝ) ^ (-(1 + ε) : ℝ)
          * (autocorr g (Real.log n) * (n : ℝ) ^ ((1 / 2 + ε) : ℝ)) : ℝ) : ℂ) := by
        rw [hcpow, hexp]
        push_cast
        ring
    _ = ((Λ n / Real.sqrt n * autocorr g (Real.log n) : ℝ) : ℂ) := by rw [hreal]

end PrivateBricks

/-- **Leg (A) — the right-line evaluation.**  On `Re = 1+ε`, with `ξ` nonvanishing
via `completedRiemannZeta ≠ 0` (`hΛ`, being proved by another agent), the split
`logDeriv ξ = 1/s + 1/(s−1) + logDeriv Γℝ + logDeriv ζ` integrated against the
autocorrelation transform gives pole `2π M₀²`, Γ-leg `archLine`, and comb
`−2π·primeComb`.

Stands on the corpus reductions:
`PoleTerms.logDeriv_xi_split` (the four-way split, needs `hΛ`),
`PoleTerms.pole_lineIntegrals_sum` (`∫τ M_A·(1/s+1/(s−1)) = 2π·poleMoment A`,
with `poleMoment (autocorr g) = (poleMoment g)²` by `zeroTransform_pole`),
`RightLineComb.rightLine_eq_comb` (`∫τ M_A·Σ Λ n^{-s} = 2π·Σ …`; the weights
collapse `n^{-(1+ε)}·e^{(1/2+ε)log n} = n^{-1/2}` so the sum is exactly
`primeComb x g`, `autocorr g (log n)` vanishing for `n > x`), and
`completedRiemannZeta = Γℝ·ζ` so `logDeriv ζ = −Σ Λ n^{-s}`.

REMAINING: integrability/`integral_add` glue for the four-way split, the
`LSeries Λ = −logDeriv ζ` identity, and the `poleMoment A = (poleMoment g)²`
bridge — all against the named corpus lemmas. -/
private lemma driver_eq_rightLine (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g)
    (ε : ℝ) (hε : 0 < ε)
    (hΛ : ∀ τ : ℝ, completedRiemannZeta ((1+ε:ℂ)+(τ:ℂ)*Complex.I) ≠ 0) :
    driver g (1+ε)
      = 2*(Real.pi:ℂ)*((poleMoment g:ℝ):ℂ)^2 + archLine g ε
        - 2*(Real.pi:ℂ)*((primeComb x g:ℝ):ℂ) := by
  have _ := hΛ 0   -- the nonvanishing is re-derived internally at every τ
  have hx2 : (1:ℝ) < x^2 := by nlinarith
  have hgW : IsWindow (x^2) (autocorr g) := autocorr_isWindow x hx g hg
  have hσ1 : (1:ℝ) < 1+ε := by linarith
  have hcast : ((1+ε:ℝ):ℂ) = (1+ε:ℂ) := by push_cast; ring
  obtain ⟨h1, h2, h3, h4⟩ := driver_pieces_integrable x hx g hg (1+ε) hσ1
  -- the pointwise four-way split under the integral
  have hpt : ∀ τ : ℝ,
      zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
          * logDeriv xi (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
        = zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
              * (1 / (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I))
          + zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
              * (1 / ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) - 1))
          + zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
              * logDeriv Gammaℝ (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
          - zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
              * ∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-((((1+ε:ℝ):ℂ))+(τ:ℂ)*Complex.I)) := by
    intro τ
    rw [logDeriv_xi_line_split (1+ε) hσ1 τ]
    ring
  -- split the driver into the four line integrals
  have h12 : Integrable (fun τ : ℝ =>
      zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
          * (1 / (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I))
        + zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
          * (1 / ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) - 1))) := h1.add h2
  have h123 : Integrable (fun τ : ℝ =>
      zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
          * (1 / (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I))
        + zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
          * (1 / ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) - 1))
        + zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
          * logDeriv Gammaℝ (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)) := h12.add h3
  have hdriver : driver g (1+ε)
      = ((∫ τ : ℝ, zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
              * (1 / (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)))
          + ∫ τ : ℝ, zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
              * (1 / ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) - 1)))
        + (∫ τ : ℝ, zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
              * logDeriv Gammaℝ (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I))
        - ∫ τ : ℝ, zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
              * ∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-((((1+ε:ℝ):ℂ))+(τ:ℂ)*Complex.I)) := by
    calc driver g (1+ε)
        = ∫ τ : ℝ, (zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
              * (1 / (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I))
            + zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
              * (1 / ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) - 1))
            + zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
              * logDeriv Gammaℝ (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
            - zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
              * ∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-((((1+ε:ℝ):ℂ))+(τ:ℂ)*Complex.I))) :=
          MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt)
      _ = (∫ τ : ℝ, (zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
              * (1 / (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I))
            + zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
              * (1 / ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) - 1))
            + zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
              * logDeriv Gammaℝ (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)))
          - ∫ τ : ℝ, zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
              * ∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-((((1+ε:ℝ):ℂ))+(τ:ℂ)*Complex.I)) :=
          MeasureTheory.integral_sub h123 h4
      _ = ((∫ τ : ℝ, (zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
              * (1 / (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I))
            + zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
              * (1 / ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) - 1))))
          + (∫ τ : ℝ, zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
              * logDeriv Gammaℝ (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)))
          - ∫ τ : ℝ, zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
              * ∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-((((1+ε:ℝ):ℂ))+(τ:ℂ)*Complex.I)) := by
          exact congrArg (fun X => X - ∫ τ : ℝ,
              zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
                * ∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-((((1+ε:ℝ):ℂ))+(τ:ℂ)*Complex.I)))
            (MeasureTheory.integral_add h12 h3)
      _ = ((∫ τ : ℝ, zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
              * (1 / (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)))
          + ∫ τ : ℝ, zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
              * (1 / ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) - 1)))
        + (∫ τ : ℝ, zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
              * logDeriv Gammaℝ (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I))
        - ∫ τ : ℝ, zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
              * ∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-((((1+ε:ℝ):ℂ))+(τ:ℂ)*Complex.I)) := by
          exact congrArg (fun X => (X
              + (∫ τ : ℝ, zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
                  * logDeriv Gammaℝ (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)))
              - ∫ τ : ℝ, zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
                  * ∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-((((1+ε:ℝ):ℂ))+(τ:ℂ)*Complex.I)))
            (MeasureTheory.integral_add h1 h2)
  -- the two pole integrals sum to 2π·M₀(autocorr g) = 2π·M₀(g)²
  have hpole := RH.Thesis.PoleTerms.pole_lineIntegrals_sum (x^2) hx2 (autocorr g)
    hgW (1+ε) hσ1
  simp only [mellinWindow_autocorr_eq] at hpole
  have hpole_sq : ((poleMoment (autocorr g) : ℝ) : ℂ) = ((poleMoment g : ℝ) : ℂ)^2 := by
    have hmw := (mellinWindow_pole (x^2) (autocorr g) hgW).1
    have hzt := (zeroTransform_pole x g hg).1
    rw [mellinWindow_autocorr_eq] at hmw
    rw [← hmw, hzt]
  -- the Γ integral is archLine
  have harch : (∫ τ : ℝ, zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
      * logDeriv Gammaℝ (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)) = archLine g ε := by
    unfold archLine
    simp only [hcast]
  -- the comb integral evaluates to 2π·primeComb
  have hcomb := rightLine_eq_comb (x := x^2) hx2 (autocorr g) hgW ε hε
  simp only [mellinWindow_autocorr_eq, ← hcast] at hcomb
  have hcombval : (∫ τ : ℝ, zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
      * ∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-((((1+ε:ℝ):ℂ))+(τ:ℂ)*Complex.I)))
      = 2 * (Real.pi:ℂ) * ((primeComb x g : ℝ) : ℂ) := by
    rw [hcomb, comb_tsum_eq_primeComb x hx g hg ε hε]
  rw [hdriver, hpole, hpole_sq, harch, hcombval]
  push_cast
  ring

/-- **Leg (B) — the zero-side split.**  Substituting S4′ into the driver and
swapping the `τ`-integral with the sum over zeros.

Stands on the corpus reductions:
`Hadamard.logDeriv_xi_eq_add_tsum` (S4′, supplies the constant `B` as `hBS4`) and
`ZeroSideSwap.mellinWindow_zero_tsum_swap` (the `∫τ ↔ Σρ` swap, applied to the
window `autocorr g`).

REMAINING: pull the driver integral through `B + Σρ` (`integral_add`, the
`B·I₀` constant leg, and `integral_const_mul`) and rewrite the swap via
`mellinWindow_autocorr_eq`. -/
private lemma driver_split_zeroLine (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g)
    (ε : ℝ) (hε : 0 < ε) (B : ℂ)
    (hBS4 : ∀ s : ℂ, xi s ≠ 0 →
      logDeriv xi s = B + ∑' u : XiZeros,
        ((xiDivisor u.val : ℂ) * (1 / (s - u.val) + 1 / u.val))) :
    driver g (1+ε)
      = B * lineMass g (1+ε)
        + ∑' ρ : XiZeros, (xiDivisor ρ.val:ℂ) * perZeroIntegral g (1+ε) ρ.val := by
  have hx2 : (1:ℝ) < x^2 := by nlinarith
  have hgW : IsWindow (x^2) (autocorr g) := autocorr_isWindow x hx g hg
  have hσ1 : (1:ℝ) < 1+ε := by linarith
  -- the driving multiplier is integrable on the line
  obtain ⟨C, hC0, hC⟩ := zeroTransform_line_decay x hx g hg (1+ε)
  have hAcont := zeroTransform_line_continuous x hx g hg (1+ε)
  have hquart : ∀ τ : ℝ, C / ((1 + τ ^ 2) ^ 2) ≤ C / (1 + τ ^ 2) := by
    intro τ
    exact div_le_div_of_nonneg_left hC0 (by positivity)
      (by nlinarith [sq_nonneg τ] : (1 + τ ^ 2) ≤ (1 + τ ^ 2) ^ 2)
  have hAint : Integrable (fun τ : ℝ =>
      zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)) := by
    refine Integrable.mono' (integrable_inv_one_add_sq.const_mul C)
      hAcont.aestronglyMeasurable ?_
    filter_upwards with τ
    calc ‖zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)‖
        ≤ C / (1 + τ ^ 2) := le_trans (hC τ) (hquart τ)
      _ = C * (1 + τ ^ 2)⁻¹ := div_eq_mul_inv C _
  -- the driver's integrand is integrable (four-piece assembly, as in leg A)
  obtain ⟨h1, h2, h3, h4⟩ := driver_pieces_integrable x hx g hg (1+ε) hσ1
  have hpt : ∀ τ : ℝ,
      zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
          * logDeriv xi (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
        = zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
              * (1 / (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I))
          + zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
              * (1 / ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) - 1))
          + zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
              * logDeriv Gammaℝ (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
          - zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
              * ∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-((((1+ε:ℝ):ℂ))+(τ:ℂ)*Complex.I)) := by
    intro τ
    rw [logDeriv_xi_line_split (1+ε) hσ1 τ]
    ring
  have hDint : Integrable (fun τ : ℝ =>
      zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
        * logDeriv xi (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)) := by
    refine (((((h1.add h2).add h3).sub h4)).congr ?_)
    filter_upwards with τ
    exact (hpt τ).symm
  -- ξ is nonvanishing on the line Re = 1+ε (all its zeros have Re < 1)
  have hxine : ∀ τ : ℝ, xi (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) ≠ 0 := by
    intro τ h0
    have h' : riemannZeta (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) = 0
        ∧ 0 < ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)).re
        ∧ ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)).re < 1 := (xi_zero_iff _).mp h0
    have hre : ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)).re = 1+ε := by simp
    rw [hre] at h'
    linarith [h'.2.2]
  -- pointwise S4′ substitution
  have hsub : ∀ τ : ℝ,
      zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
          * logDeriv xi (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
        = B * zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
          + zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
            * ∑' u : XiZeros, ((xiDivisor u.val : ℂ)
                * (1 / ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) - u.val) + 1 / u.val)) := by
    intro τ
    rw [hBS4 _ (hxine τ)]
    ring
  -- the zero-series piece is integrable: driver integrand minus the constant leg
  have htsum_int : Integrable (fun τ : ℝ =>
      zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
        * ∑' u : XiZeros, ((xiDivisor u.val : ℂ)
            * (1 / ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) - u.val) + 1 / u.val))) := by
    refine ((hDint.sub (hAint.const_mul B)).congr ?_)
    filter_upwards with τ
    simp only [Pi.sub_apply]
    rw [hsub τ]
    ring
  -- split off the B-leg and swap the zero series with the integral
  have hswap := mellinWindow_zero_tsum_swap (x^2) hx2 (autocorr g) hgW (1+ε) hσ1
  simp only [mellinWindow_autocorr_eq] at hswap
  calc driver g (1+ε)
      = ∫ τ : ℝ, (B * zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
          + zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
            * ∑' u : XiZeros, ((xiDivisor u.val : ℂ)
                * (1 / ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) - u.val) + 1 / u.val))) :=
        MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hsub)
    _ = (∫ τ : ℝ, B * zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I))
        + ∫ τ : ℝ, zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
            * ∑' u : XiZeros, ((xiDivisor u.val : ℂ)
                * (1 / ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) - u.val) + 1 / u.val)) :=
        MeasureTheory.integral_add (hAint.const_mul B) htsum_int
    _ = B * lineMass g (1+ε)
        + ∑' ρ : XiZeros, (xiDivisor ρ.val:ℂ) * perZeroIntegral g (1+ε) ρ.val := by
        rw [MeasureTheory.integral_const_mul, hswap]
        rfl

section LegCBricks

/-- ξ's divisor is `ρ ↦ 1−ρ` symmetric — the functional equation `xi_one_sub`
carried through Mathlib's `analyticOrderAt_comp_of_deriv_ne_zero` at the affine
involution `z ↦ 1−z`. -/
private lemma xiDivisor_one_sub (ρ : ℂ) : xiDivisor (1 - ρ) = xiDivisor ρ := by
  have hord : analyticOrderAt xi (1 - ρ) = analyticOrderAt xi ρ := by
    have hganalytic : AnalyticAt ℂ (fun z : ℂ => 1 - z) ρ := by fun_prop
    have hg' : deriv (fun z : ℂ => 1 - z) ρ ≠ 0 := by
      have h : HasDerivAt (fun z : ℂ => (1:ℂ) - z) (-1) ρ := by
        exact ((hasDerivAt_const ρ (1:ℂ)).sub (hasDerivAt_id ρ)).congr_deriv (by simp)
      rw [h.deriv]
      norm_num
    have hcomp := analyticOrderAt_comp_of_deriv_ne_zero (f := xi) hganalytic hg'
    have hfun : xi ∘ (fun z : ℂ => 1 - z) = xi := funext fun z => xi_one_sub z
    rw [hfun] at hcomp
    exact hcomp.symm
  have hmero : MeromorphicOn xi (Set.univ : Set ℂ) :=
    fun w _ => (xi_differentiable.analyticAt w).meromorphicAt
  unfold xiDivisor
  rw [MeromorphicOn.divisor_apply hmero (Set.mem_univ _),
    MeromorphicOn.divisor_apply hmero (Set.mem_univ _),
    (xi_differentiable.analyticAt (1-ρ)).meromorphicOrderAt_eq,
    (xi_differentiable.analyticAt ρ).meromorphicOrderAt_eq, hord]

/-- The `ρ ↦ 1−ρ` involution on ξ's zero set (`xi_one_sub`). -/
private def xiZerosReflect : XiZeros ≃ XiZeros where
  toFun u := ⟨1 - u.val, by rw [xi_one_sub]; exact u.property⟩
  invFun u := ⟨1 - u.val, by rw [xi_one_sub]; exact u.property⟩
  left_inv u := Subtype.ext (by simp)
  right_inv u := Subtype.ext (by simp)

/-- S4′'s per-point absolute summability (Hadamard's inline block, exported):
for `s` off the zero set, `Σ_ρ m_ρ·(1/(s−ρ)+1/ρ)` converges absolutely. -/
private lemma S4_summable_at (s : ℂ) (hs : xi s ≠ 0) :
    Summable (fun u : XiZeros =>
      (xiDivisor u.val : ℂ) * (1 / (s - u.val) + 1 / u.val)) := by
  have hne : ∀ u : XiZeros, s ≠ u.val := fun u h => hs (h ▸ u.property)
  apply Summable.of_norm_bounded_eventually
    (g := fun u : XiZeros => (2 * ‖s‖) * ((xiDivisor u.val : ℝ) / ‖u.val‖ ^ 2))
    (xiZeros_summable_divisor_inv_sq.mul_left (2 * ‖s‖))
  rw [Filter.eventually_cofinite]
  apply Set.Finite.subset (xiZeros_finite_norm_le (2 * ‖s‖ + 2))
  intro u hu
  simp only [Set.mem_setOf_eq] at hu ⊢
  by_contra hN
  push_neg at hN
  apply hu
  have hu0 : (0 : ℝ) < ‖u.val‖ := by linarith [norm_nonneg s]
  have hsu' : (s : ℂ) - u.val ≠ 0 := sub_ne_zero.mpr (hne u)
  have hu0' : (u.val : ℂ) ≠ 0 := xiZero_ne_zero u
  have hcollapse : (1 / (s - u.val) + 1 / u.val) = s / (u.val * (s - u.val)) := by
    field_simp
    ring
  have hlower : ‖u.val‖ / 2 ≤ ‖s - u.val‖ := by
    have h1 : ‖s - u.val‖ ≥ ‖u.val‖ - ‖s‖ := by
      calc ‖s - u.val‖ = ‖u.val - s‖ := by rw [norm_sub_rev]
        _ ≥ ‖u.val‖ - ‖s‖ := norm_sub_norm_le _ _
    linarith [hN.le]
  have hZnn : (0 : ℝ) ≤ (xiDivisor u.val : ℝ) := xiDivisor_nonneg u.val
  calc ‖(xiDivisor u.val : ℂ) * (1 / (s - u.val) + 1 / u.val)‖
      = (xiDivisor u.val : ℝ) * ‖(1 / (s - u.val) + 1 / u.val)‖ := by
        rw [norm_mul]
        congr 1
        rw [show ((xiDivisor u.val : ℤ) : ℂ) = (((xiDivisor u.val : ℤ) : ℝ) : ℂ) by
            push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg hZnn]
    _ = (xiDivisor u.val : ℝ) * (‖s‖ / (‖u.val‖ * ‖s - u.val‖)) := by
        rw [hcollapse, norm_div, norm_mul]
    _ ≤ (xiDivisor u.val : ℝ) * (‖s‖ / (‖u.val‖ * (‖u.val‖ / 2))) := by
        apply mul_le_mul_of_nonneg_left _ hZnn
        apply div_le_div_of_nonneg_left (norm_nonneg s) (by positivity)
        exact mul_le_mul_of_nonneg_left hlower (norm_nonneg _)
    _ = (2 * ‖s‖) * ((xiDivisor u.val : ℝ) / ‖u.val‖ ^ 2) := by
        field_simp

/-- **(D3ρ) the moved-pole line-integral**: for `Re ρ < 1 < σ`,
`∫τ M_g(σ+iτ)·(1/(s−ρ)) = 2π·∫_{Ioi 0} g(u)·e^{(ρ−½)u} du` —
`PoleTerms.pole_lineIntegral_pos`'s Fubini re-run with the pole at `ρ`. -/
private lemma pole_lineIntegral_at (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g)
    (σ : ℝ) (hσ : 1 < σ) (ρ : ℂ) (hρ : ρ.re < 1) :
    (∫ τ : ℝ, mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)
        * (1 / (((σ:ℂ) + (τ:ℂ) * Complex.I) - ρ)))
      = ((2 * Real.pi : ℝ) : ℂ)
          * ∫ u in Set.Ioi (0:ℝ), (g u : ℂ) * Complex.exp ((ρ - 1/2) * (u:ℂ)) := by
  classical
  have hMcont : Continuous (fun τ : ℝ => mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)) :=
    mellinWindow_vert_continuous g hg σ
  obtain ⟨C, hC⟩ := mellinWindow_decay x hx g hg σ
  -- (D1ρ) the representation 1/(s−ρ) = ∫_{Ioi 0} e^{−(s−ρ)u} du
  have hrep : ∀ τ : ℝ, (1:ℂ) / (((σ:ℂ) + (τ:ℂ) * Complex.I) - ρ)
      = ∫ u in Set.Ioi (0:ℝ),
          Complex.exp (-(((σ:ℂ) + (τ:ℂ) * Complex.I) - ρ) * (u:ℂ)) := by
    intro τ
    have hare : (-(((σ:ℂ) + (τ:ℂ) * Complex.I) - ρ)).re < 0 := by
      simp only [Complex.neg_re, Complex.sub_re, Complex.add_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        mul_one, sub_zero, add_zero]
      linarith
    have h := integral_exp_mul_complex_Ioi hare (0:ℝ)
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h
    rw [h, neg_div_neg_eq]
  -- (D2ρ) the inner τ-integral, the pole factor pulled out
  have hinner : ∀ u : ℝ, (∫ τ : ℝ, mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)
      * Complex.exp (-(((σ:ℂ) + (τ:ℂ) * Complex.I) - ρ) * (u:ℂ)))
      = ((2 * Real.pi : ℝ) : ℂ) * (g u : ℂ) * Complex.exp ((ρ - 1/2) * (u:ℂ)) := by
    intro u
    have hpt : ∀ τ : ℝ, mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)
        * Complex.exp (-(((σ:ℂ) + (τ:ℂ) * Complex.I) - ρ) * (u:ℂ))
        = Complex.exp (ρ * (u:ℂ)) * (mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)
            * Complex.exp (-((σ:ℂ) + (τ:ℂ) * Complex.I) * (u:ℂ))) := by
      intro τ
      rw [show -(((σ:ℂ) + (τ:ℂ) * Complex.I) - ρ) * (u:ℂ)
            = ρ * (u:ℂ) + (-((σ:ℂ) + (τ:ℂ) * Complex.I) * (u:ℂ)) from by ring,
        Complex.exp_add]
      ring
    simp_rw [hpt]
    rw [MeasureTheory.integral_const_mul,
      RH.Thesis.PoleTerms.inner_tau_integral x hx g hg σ u]
    rw [show Complex.exp (ρ * (u:ℂ)) * (((2 * Real.pi : ℝ) : ℂ) * (g u : ℂ)
          * Complex.exp (-(u:ℂ) / 2))
        = ((2 * Real.pi : ℝ) : ℂ) * (g u : ℂ)
          * (Complex.exp (ρ * (u:ℂ)) * Complex.exp (-(u:ℂ) / 2)) from by ring,
      ← Complex.exp_add]
    congr 2
    ring
  -- Fubini domination
  have hInt : Integrable (Function.uncurry (fun (τ u : ℝ) =>
        mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)
          * Complex.exp (-(((σ:ℂ) + (τ:ℂ) * Complex.I) - ρ) * (u:ℂ))))
      (MeasureTheory.volume.prod (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ)))) := by
    have hφ : Integrable (fun τ : ℝ => C * (1 + τ ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.const_mul C
    have hψ : Integrable (fun u : ℝ => Real.exp (-(σ - ρ.re) * u))
        (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) :=
      exp_neg_integrableOn_Ioi 0 (by linarith)
    have hG := hφ.mul_prod hψ
    apply hG.mono'
    · apply Continuous.aestronglyMeasurable
      apply Continuous.mul
      · exact hMcont.comp continuous_fst
      · exact Complex.continuous_exp.comp (by fun_prop)
    · apply ae_of_all
      rintro ⟨τ, u⟩
      simp only [Function.uncurry]
      rw [norm_mul]
      have h1 : ‖mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)‖ ≤ C * (1 + τ ^ 2)⁻¹ := by
        have := hC τ; rwa [div_eq_mul_inv] at this
      have h2 : ‖Complex.exp (-(((σ:ℂ) + (τ:ℂ) * Complex.I) - ρ) * (u:ℂ))‖
          = Real.exp (-(σ - ρ.re) * u) := by
        rw [Complex.norm_exp]
        congr 1
        simp only [Complex.mul_re, Complex.neg_re, Complex.sub_re, Complex.add_re,
          Complex.mul_im, Complex.neg_im, Complex.sub_im, Complex.add_im, Complex.I_re,
          Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [h2]
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  -- assemble: rep → pull-in → swap → inner → scale
  simp_rw [show ∀ τ : ℝ, (1:ℂ) / (((σ:ℂ) + (τ:ℂ) * Complex.I) - ρ)
      = ∫ u in Set.Ioi (0:ℝ),
          Complex.exp (-(((σ:ℂ) + (τ:ℂ) * Complex.I) - ρ) * (u:ℂ)) from hrep,
    ← MeasureTheory.integral_const_mul]
  rw [MeasureTheory.integral_integral_swap hInt]
  simp_rw [hinner, mul_assoc]

/-- The per-zero integral splits into the moved-pole half-line and the `1/ρ`
moment: `perZero(ρ) = 2π·∫_{Ioi 0} A_g(u)e^{(ρ−½)u} du + (1/ρ)·lineMass`. -/
private lemma perZero_eq_halfline_add_moment (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ)
    (hg : IsWindow x g) (ε : ℝ) (hε : 0 < ε) (ρ : ℂ) (hρre : ρ.re < 1) :
    perZeroIntegral g (1+ε) ρ
      = ((2 * Real.pi : ℝ) : ℂ)
          * (∫ u in Set.Ioi (0:ℝ), (autocorr g u : ℂ) * Complex.exp ((ρ - 1/2) * (u:ℂ)))
        + (1/ρ) * lineMass g (1+ε) := by
  have hx2 : (1:ℝ) < x^2 := by nlinarith
  have hgW : IsWindow (x^2) (autocorr g) := autocorr_isWindow x hx g hg
  have hσ1 : (1:ℝ) < 1+ε := by linarith
  obtain ⟨C, hC0, hC⟩ := zeroTransform_line_decay x hx g hg (1+ε)
  have hAcont := zeroTransform_line_continuous x hx g hg (1+ε)
  have hquart : ∀ τ : ℝ, C / ((1 + τ ^ 2) ^ 2) ≤ C / (1 + τ ^ 2) := by
    intro τ
    exact div_le_div_of_nonneg_left hC0 (by positivity)
      (by nlinarith [sq_nonneg τ] : (1 + τ ^ 2) ≤ (1 + τ ^ 2) ^ 2)
  have hAint : Integrable (fun τ : ℝ =>
      zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)) := by
    refine Integrable.mono' (integrable_inv_one_add_sq.const_mul C)
      hAcont.aestronglyMeasurable ?_
    filter_upwards with τ
    calc ‖zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)‖
        ≤ C / (1 + τ ^ 2) := le_trans (hC τ) (hquart τ)
      _ = C * (1 + τ ^ 2)⁻¹ := div_eq_mul_inv C _
  have hline : Continuous (fun τ : ℝ => ((1+ε:ℝ):ℂ) + (τ:ℂ) * Complex.I) := by fun_prop
  have hsρne : ∀ τ : ℝ, (((1+ε:ℝ):ℂ) + (τ:ℂ) * Complex.I) - ρ ≠ 0 := by
    intro τ h
    have h2 : ((((1+ε:ℝ):ℂ) + (τ:ℂ) * Complex.I) - ρ).re = (1+ε) - ρ.re := by simp
    rw [h, Complex.zero_re] at h2
    linarith
  have hnormρ : ∀ τ : ℝ, (1+ε) - ρ.re ≤ ‖(((1+ε:ℝ):ℂ) + (τ:ℂ) * Complex.I) - ρ‖ := by
    intro τ
    have h := Complex.abs_re_le_norm ((((1+ε:ℝ):ℂ) + (τ:ℂ) * Complex.I) - ρ)
    have h2 : ((((1+ε:ℝ):ℂ) + (τ:ℂ) * Complex.I) - ρ).re = (1+ε) - ρ.re := by simp
    rwa [h2, abs_of_pos (by linarith)] at h
  have hI1 : Integrable (fun τ : ℝ => zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
      * (1 / ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) - ρ))) := by
    refine Integrable.mono'
      (integrable_inv_one_add_sq.const_mul (C * (1/((1+ε) - ρ.re))))
      ((hAcont.mul (Continuous.div continuous_const (hline.sub continuous_const)
        hsρne)).aestronglyMeasurable) ?_
    filter_upwards with τ
    rw [norm_mul]
    have hb : ‖(1:ℂ) / ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) - ρ)‖ ≤ 1/((1+ε) - ρ.re) := by
      rw [norm_div, norm_one]
      exact one_div_le_one_div_of_le (by linarith) (hnormρ τ)
    calc ‖zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)‖
          * ‖(1:ℂ) / ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) - ρ)‖
        ≤ (C / (1 + τ ^ 2)) * (1/((1+ε) - ρ.re)) :=
          mul_le_mul (le_trans (hC τ) (hquart τ)) hb (norm_nonneg _) (by positivity)
      _ = C * (1/((1+ε) - ρ.re)) * (1 + τ ^ 2)⁻¹ := by rw [div_eq_mul_inv]; ring
  have hI2 : Integrable (fun τ : ℝ =>
      zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) * (1/ρ)) := hAint.mul_const (1/ρ)
  have hpt : ∀ τ : ℝ, zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
      * (1 / ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) - ρ) + 1/ρ)
      = zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
          * (1 / ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) - ρ))
        + zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) * (1/ρ) := fun τ => by ring
  have hpole := pole_lineIntegral_at (x^2) hx2 (autocorr g) hgW (1+ε) hσ1 ρ hρre
  simp only [mellinWindow_autocorr_eq] at hpole
  have hlm : lineMass g (1+ε)
      = ∫ τ : ℝ, zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) := rfl
  calc perZeroIntegral g (1+ε) ρ
      = ∫ τ : ℝ, (zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
            * (1 / ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) - ρ))
          + zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) * (1/ρ)) :=
        MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt)
    _ = (∫ τ : ℝ, zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
            * (1 / ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) - ρ)))
        + ∫ τ : ℝ, zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) * (1/ρ) :=
        MeasureTheory.integral_add hI1 hI2
    _ = ((2 * Real.pi : ℝ) : ℂ)
          * (∫ u in Set.Ioi (0:ℝ), (autocorr g u : ℂ)
              * Complex.exp ((ρ - 1/2) * (u:ℂ)))
        + (1/ρ) * lineMass g (1+ε) := by
        rw [hpole, MeasureTheory.integral_mul_const, hlm]
        ring

/-- The two half-lines at `ρ` and `1−ρ` rebuild the full transform:
`∫_{Ioi 0} A e^{(ρ−½)u} + ∫_{Ioi 0} A e^{((1−ρ)−½)u} = zeroTransform g ρ`
(the `u ↦ −u` fold through `autocorr_neg`). -/
private lemma halfline_pair (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) (ρ : ℂ) :
    (∫ u in Set.Ioi (0:ℝ), (autocorr g u : ℂ) * Complex.exp ((ρ - 1/2) * (u:ℂ)))
      + (∫ u in Set.Ioi (0:ℝ), (autocorr g u : ℂ) * Complex.exp (((1 - ρ) - 1/2) * (u:ℂ)))
      = zeroTransform g ρ := by
  have hgW : IsWindow (x^2) (autocorr g) := autocorr_isWindow x hx g hg
  have hAcont : Continuous (autocorr g) := hgW.smooth.continuous
  have hAcs : HasCompactSupport (autocorr g) := by
    apply HasCompactSupport.of_support_subset_isCompact
      (K := Set.Icc (-(Real.log (x^2) / 2)) (Real.log (x^2) / 2)) isCompact_Icc
    intro w hw
    rw [Set.mem_Icc, ← abs_le]
    exact not_lt.mp (fun hlt => (Function.mem_support.mp hw) (hgW.support w hlt))
  have hfcont : Continuous (fun w : ℝ =>
      (autocorr g w : ℂ) * Complex.exp ((ρ - 1/2) * (w:ℂ))) :=
    (Complex.continuous_ofReal.comp hAcont).mul (Complex.continuous_exp.comp (by fun_prop))
  have hfcs : HasCompactSupport (fun w : ℝ =>
      (autocorr g w : ℂ) * Complex.exp ((ρ - 1/2) * (w:ℂ))) :=
    ((hAcs.comp_left (g := fun r : ℝ => (r:ℂ)) Complex.ofReal_zero)).mul_right
  have hfint : Integrable (fun w : ℝ =>
      (autocorr g w : ℂ) * Complex.exp ((ρ - 1/2) * (w:ℂ))) :=
    hfcont.integrable_of_hasCompactSupport hfcs
  have hsplit := intervalIntegral.integral_Iic_add_Ioi (b := (0:ℝ))
    hfint.integrableOn hfint.integrableOn
  have hrefl : (∫ w in Set.Iic (0:ℝ), (autocorr g w : ℂ)
        * Complex.exp ((ρ - 1/2) * (w:ℂ)))
      = ∫ u in Set.Ioi (0:ℝ), (autocorr g u : ℂ)
        * Complex.exp (((1 - ρ) - 1/2) * (u:ℂ)) := by
    have h := integral_comp_neg_Iic (0:ℝ)
      (fun u : ℝ => (autocorr g u : ℂ) * Complex.exp (((1 - ρ) - 1/2) * (u:ℂ)))
    simp only [neg_zero] at h
    rw [← h]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Iic
    intro w _
    simp only
    rw [show autocorr g (-w) = autocorr g w from autocorr_neg g w]
    congr 2
    push_cast
    ring
  rw [← hrefl, add_comm, hsplit]
  rfl

/-- **The Hadamard constant from the functional equation**:
`B = −(1/2)·Σ_ρ m_ρ·(1/ρ + 1/(1−ρ))` — S4′ evaluated at `s = 2` and `s = −1`,
the oddness `logDeriv ξ(1−s) = −logDeriv ξ(s)`, and the `ρ ↦ 1−ρ` reindex. -/
private lemma B_eq_neg_half_sum (B : ℂ)
    (hBS4 : ∀ s : ℂ, xi s ≠ 0 → logDeriv xi s = B + ∑' u : XiZeros,
      ((xiDivisor u.val : ℂ) * (1 / (s - u.val) + 1 / u.val))) :
    B = -(1/2) * ∑' u : XiZeros,
      (xiDivisor u.val : ℂ) * (1 / u.val + 1 / (1 - u.val)) := by
  have hxi2 : xi (2:ℂ) ≠ 0 := by
    intro h
    rw [xi_eq_completed (by norm_num) (by norm_num)] at h
    have h2 : completedRiemannZeta (2:ℂ) = 0 := by
      have he : ((2:ℂ) * (2 - 1) / 2) = 1 := by norm_num
      rw [he, one_mul] at h
      exact h
    exact RH.Thesis.PoleTerms.completedRiemannZeta_ne_zero_of_one_lt_re
      (by norm_num : (1:ℝ) < (2:ℂ).re) h2
  have hximinus : xi (-1:ℂ) ≠ 0 := by
    rw [show (-1:ℂ) = 1 - 2 by ring, xi_one_sub]
    exact hxi2
  have h2 := hBS4 2 hxi2
  have hm1 := hBS4 (-1) hximinus
  have hodd : logDeriv xi (-1:ℂ) = - logDeriv xi 2 := by
    rw [show (-1:ℂ) = 1 - 2 by ring]
    exact logDeriv_xi_one_sub 2
  have hS1 := S4_summable_at 2 hxi2
  have hS2 := S4_summable_at (-1) hximinus
  have hS2' : Summable (fun u : XiZeros =>
      (xiDivisor u.val : ℂ) * (1 / (u.val - 2) + 1 / (1 - u.val))) := by
    have h := (xiZerosReflect.summable_iff (f := fun u : XiZeros =>
      (xiDivisor u.val : ℂ) * (1 / ((-1:ℂ) - u.val) + 1 / u.val))).mpr hS2
    refine h.congr fun u => ?_
    simp only [Function.comp_apply]
    show (xiDivisor (xiZerosReflect u).val : ℂ)
        * (1 / ((-1:ℂ) - (xiZerosReflect u).val) + 1 / (xiZerosReflect u).val) = _
    rw [show (xiZerosReflect u).val = 1 - u.val from rfl, xiDivisor_one_sub,
      show (-1:ℂ) - (1 - u.val) = u.val - 2 from by ring]
  have hreidx : (∑' u : XiZeros,
        (xiDivisor u.val : ℂ) * (1 / ((-1:ℂ) - u.val) + 1 / u.val))
      = ∑' u : XiZeros,
        (xiDivisor u.val : ℂ) * (1 / (u.val - 2) + 1 / (1 - u.val)) := by
    rw [← Equiv.tsum_eq xiZerosReflect (fun u : XiZeros =>
      (xiDivisor u.val : ℂ) * (1 / ((-1:ℂ) - u.val) + 1 / u.val))]
    apply tsum_congr
    intro u
    rw [show (xiZerosReflect u).val = 1 - u.val from rfl, xiDivisor_one_sub,
      show (-1:ℂ) - (1 - u.val) = u.val - 2 from by ring]
  have hcomb : (∑' u : XiZeros,
        (xiDivisor u.val : ℂ) * (1 / ((2:ℂ) - u.val) + 1 / u.val))
      + (∑' u : XiZeros,
        (xiDivisor u.val : ℂ) * (1 / (u.val - 2) + 1 / (1 - u.val)))
      = ∑' u : XiZeros, (xiDivisor u.val : ℂ) * (1 / u.val + 1 / (1 - u.val)) := by
    rw [← Summable.tsum_add hS1 hS2']
    apply tsum_congr
    intro u
    have hkey : (1:ℂ) / (u.val - 2) = -(1 / ((2:ℂ) - u.val)) := by
      rw [show u.val - 2 = -((2:ℂ) - u.val) from by ring, one_div, inv_neg, one_div]
    rw [hkey]
    ring
  have h3 : logDeriv xi 2 + logDeriv xi (-1:ℂ) = 0 := by
    rw [hodd]
    ring
  rw [h2, hm1, hreidx] at h3
  have h4 : 2 * B + ((∑' u : XiZeros,
        (xiDivisor u.val : ℂ) * (1 / ((2:ℂ) - u.val) + 1 / u.val))
      + (∑' u : XiZeros,
        (xiDivisor u.val : ℂ) * (1 / (u.val - 2) + 1 / (1 - u.val)))) = 0 := by
    linear_combination h3
  rw [hcomb] at h4
  linear_combination h4 / 2

end LegCBricks

/-- **Leg (C) — the zero-line collapse (the genuinely NEW piece).**  Each per-zero
integral `∫τ M_A(σ+iτ)·(1/(s−ρ)+1/ρ)` evaluates, via
`1/(s−ρ) = ∫_{Ioi 0} e^{−(s−ρ)u}` (`Re(s−ρ) > 0`) + Fubini + the inner
`τ`-integral (`PoleTerms.inner_tau_integral` for the window `autocorr g`), to a
HALF-line Mellin root `2π·∫_{Ioi 0} A_g(u) e^{(ρ−½)u} du` plus a `1/ρ` moment.
The `ρ ↔ 1−ρ` reflection (`ExplicitFormulaWindows.zeroTransform_reflect`, and
`autocorr` evenness) pairs the half-line at `ρ` with the half-line at `1−ρ` to
rebuild the FULL-line transform `zeroTransform g ρ`, halving the count — so
`Σ_ρ m_ρ·(half-line) = ½·Σ_ρ m_ρ·zeroTransform g ρ`.  The `B`-term `B·I₀` and the
`1/ρ` moments `2π A_g(0)·Σ m_ρ/ρ` are the ξ-Hadamard constant terms; they cancel
(the `B + Σ m_ρ/ρ` bookkeeping of the completed ζ).  Net constant: `π`.

Stands on: `PoleTerms.pole_lineIntegral_pos`/`pole_lineIntegral_twin`,
`PoleTerms.inner_tau_integral`, `LineShift.lineShift_of_differentiable`,
`ExplicitFormulaWindows.zeroTransform_reflect`.

REMAINING (the whole content): the per-zero half-line evaluation, the
reflection pairing, the summability interchange, and the `B`/`1ρ` cancellation. -/
private lemma zeroLine_collapse (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g)
    (ε : ℝ) (hε : 0 < ε) (B : ℂ)
    (hBS4 : ∀ s : ℂ, xi s ≠ 0 →
      logDeriv xi s = B + ∑' u : XiZeros,
        ((xiDivisor u.val : ℂ) * (1 / (s - u.val) + 1 / u.val))) :
    B * lineMass g (1+ε)
      + ∑' ρ : XiZeros, (xiDivisor ρ.val:ℂ) * perZeroIntegral g (1+ε) ρ.val
      = (Real.pi:ℂ) * ∑' ρ : XiZeros, (xiDivisor ρ.val:ℂ) * zeroTransform g ρ.val := by
  have hx2 : (1:ℝ) < x^2 := by nlinarith
  have hgW : IsWindow (x^2) (autocorr g) := autocorr_isWindow x hx g hg
  have hσ1 : (1:ℝ) < 1+ε := by linarith
  -- the strip facts per zero
  have hstrip : ∀ u : XiZeros, 0 < (u.val).re ∧ (u.val).re < 1 := by
    intro u
    have h' : riemannZeta u.val = 0 ∧ 0 < (u.val).re ∧ (u.val).re < 1 :=
      (xi_zero_iff u.val).mp u.property
    exact ⟨h'.2.1, h'.2.2⟩
  -- Σ m·perZero converges absolutely (the swap machinery's L¹ masses)
  have hterm_val : ∀ u : XiZeros,
      (xiDivisor u.val : ℂ) * perZeroIntegral g (1+ε) u.val
        = ∫ τ : ℝ, zeroTerm (autocorr g) (1+ε) u τ := by
    intro u
    unfold perZeroIntegral zeroTerm
    rw [← MeasureTheory.integral_const_mul]
    congr 1
    funext τ
    simp only [mellinWindow_autocorr_eq]
    ring
  have hpersum : Summable (fun u : XiZeros =>
      (xiDivisor u.val : ℂ) * perZeroIntegral g (1+ε) u.val) := by
    refine Summable.of_norm_bounded
      (zeroTerm_summable_integral_norm (x^2) hx2 (autocorr g) hgW (1+ε) hσ1) ?_
    intro u
    rw [hterm_val u]
    exact norm_integral_le_integral_norm _
  have hfι : Summable (fun u : XiZeros =>
      (xiDivisor (xiZerosReflect u).val : ℂ)
        * perZeroIntegral g (1+ε) (xiZerosReflect u).val) :=
    (xiZerosReflect.summable_iff (f := fun u : XiZeros =>
      (xiDivisor u.val : ℂ) * perZeroIntegral g (1+ε) u.val)).mpr hpersum
  -- the pairing: Σ f = ½·Σ (f + f∘ι)
  have hpair : (∑' u : XiZeros, (xiDivisor u.val : ℂ) * perZeroIntegral g (1+ε) u.val)
      = (1/2) * ∑' u : XiZeros,
          ((xiDivisor u.val : ℂ) * perZeroIntegral g (1+ε) u.val
            + (xiDivisor (xiZerosReflect u).val : ℂ)
                * perZeroIntegral g (1+ε) (xiZerosReflect u).val) := by
    have hι : (∑' u : XiZeros, (xiDivisor (xiZerosReflect u).val : ℂ)
          * perZeroIntegral g (1+ε) (xiZerosReflect u).val)
        = ∑' u : XiZeros, (xiDivisor u.val : ℂ) * perZeroIntegral g (1+ε) u.val :=
      Equiv.tsum_eq xiZerosReflect (fun u : XiZeros =>
        (xiDivisor u.val : ℂ) * perZeroIntegral g (1+ε) u.val)
    have hadd : (∑' u : XiZeros,
          ((xiDivisor u.val : ℂ) * perZeroIntegral g (1+ε) u.val
            + (xiDivisor (xiZerosReflect u).val : ℂ)
                * perZeroIntegral g (1+ε) (xiZerosReflect u).val))
        = (∑' u : XiZeros, (xiDivisor u.val : ℂ) * perZeroIntegral g (1+ε) u.val)
          + ∑' u : XiZeros, (xiDivisor (xiZerosReflect u).val : ℂ)
              * perZeroIntegral g (1+ε) (xiZerosReflect u).val :=
      Summable.tsum_add hpersum hfι
    rw [hadd, hι]
    ring
  -- the per-pair evaluation: half-lines pair into the full transform
  have hpaireval : ∀ u : XiZeros,
      (xiDivisor u.val : ℂ) * perZeroIntegral g (1+ε) u.val
        + (xiDivisor (xiZerosReflect u).val : ℂ)
            * perZeroIntegral g (1+ε) (xiZerosReflect u).val
      = 2 * (Real.pi:ℂ) * ((xiDivisor u.val:ℂ) * zeroTransform g u.val)
        + lineMass g (1+ε) * ((xiDivisor u.val:ℂ) * (1/u.val + 1/(1 - u.val))) := by
    intro u
    rw [show (xiZerosReflect u).val = 1 - u.val from rfl, xiDivisor_one_sub]
    rw [perZero_eq_halfline_add_moment x hx g hg ε hε u.val (hstrip u).2,
      perZero_eq_halfline_add_moment x hx g hg ε hε (1 - u.val)
        (by rw [Complex.sub_re, Complex.one_re]; linarith [(hstrip u).1])]
    have hhp := halfline_pair x hx g hg u.val
    push_cast
    linear_combination (2 * (Real.pi:ℂ)) * ((xiDivisor u.val : ℂ)) * hhp
  -- the two split summabilities
  have hxi1 : xi (1:ℂ) ≠ 0 := by
    rw [show (1:ℂ) = 1 - 0 by ring, xi_one_sub, xi_zero]
    norm_num
  have hsuminv : Summable (fun u : XiZeros =>
      (xiDivisor u.val:ℂ) * (1/u.val + 1/(1 - u.val))) := by
    refine (S4_summable_at 1 hxi1).congr fun u => ?_
    ring
  -- Σ m·zT summable (the leg-2 window-decay bucket argument, re-run in place:
  -- `zeroSum_summable_complex` is declared below this lemma in file order)
  have hztsum : Summable (fun ρ : XiZeros =>
      (xiDivisor ρ.val:ℂ) * zeroTransform g ρ.val) := by
    obtain ⟨C, hC⟩ := mellinWindow_decay_uniform (x ^ 2) hx2 (autocorr g) hgW 0 1
    have hbound : ∀ ρ : XiZeros, ‖zeroTransform g ρ.val‖ ≤ C / ‖ρ.val‖ ^ 2 := by
      intro ρ
      obtain ⟨hre0, hre1⟩ := hstrip ρ
      have hmem : ρ.val.re ∈ Set.Icc (0:ℝ) 1 := ⟨hre0.le, hre1.le⟩
      have hz : (ρ.val.re : ℂ) + (ρ.val.im : ℂ) * Complex.I = ρ.val := Complex.re_add_im ρ.val
      have hstep := hC ρ.val.re hmem ρ.val.im
      rw [hz] at hstep
      have hCnn : 0 ≤ C := by
        have hnonneg : 0 ≤ C / (1 + ρ.val.im ^ 2) := le_trans (norm_nonneg _) hstep
        by_contra hneg
        push_neg at hneg
        exact absurd hnonneg (not_le.mpr (div_neg_of_neg_of_pos hneg (by positivity)))
      have hnormsq : ‖ρ.val‖ ^ 2 = ρ.val.re ^ 2 + ρ.val.im ^ 2 := by
        have h := Complex.sq_norm_sub_sq_re ρ.val
        linarith
      have hle : ‖ρ.val‖ ^ 2 ≤ 1 + ρ.val.im ^ 2 := by
        rw [hnormsq]
        nlinarith [hre0, hre1]
      have hnormpos : (0:ℝ) < ‖ρ.val‖ := norm_pos_iff.mpr (xiZero_ne_zero ρ)
      calc ‖zeroTransform g ρ.val‖ = ‖mellinWindow (autocorr g) ρ.val‖ := by
            rw [mellinWindow_autocorr_eq]
        _ ≤ C / (1 + ρ.val.im ^ 2) := hstep
        _ ≤ C / ‖ρ.val‖ ^ 2 := div_le_div_of_nonneg_left hCnn (pow_pos hnormpos 2) hle
    refine Summable.of_norm_bounded (xiZeros_summable_divisor_inv_sq.mul_left C) ?_
    intro ρ
    rw [norm_mul, Complex.norm_intCast, abs_of_nonneg (xiDivisor_nonneg ρ.val)]
    calc (xiDivisor ρ.val:ℝ) * ‖zeroTransform g ρ.val‖
        ≤ (xiDivisor ρ.val:ℝ) * (C / ‖ρ.val‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hbound ρ) (xiDivisor_nonneg ρ.val)
      _ = C * ((xiDivisor ρ.val:ℝ) / ‖ρ.val‖ ^ 2) := by ring
  have hsumzT : Summable (fun u : XiZeros =>
      2 * (Real.pi:ℂ) * ((xiDivisor u.val:ℂ) * zeroTransform g u.val)) :=
    hztsum.mul_left _
  -- assemble: pair, evaluate, split, and cancel the constant legs
  rw [hpair, tsum_congr hpaireval,
    Summable.tsum_add hsumzT (hsuminv.mul_left (lineMass g (1+ε))),
    tsum_mul_left, tsum_mul_left, B_eq_neg_half_sum B hBS4]
  ring

/-- **Leg (B)+(C) composed** — the zero-side value of the driver.  PROVED from
`driver_split_zeroLine` and `zeroLine_collapse`, threading the S4′ constant. -/
private lemma driver_eq_piZeroSum (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g)
    (ε : ℝ) (hε : 0 < ε) :
    driver g (1+ε)
      = (Real.pi:ℂ) * ∑' ρ : XiZeros, (xiDivisor ρ.val:ℂ) * zeroTransform g ρ.val := by
  obtain ⟨B, hBS4⟩ := logDeriv_xi_eq_add_tsum
  rw [driver_split_zeroLine x hx g hg ε hε B hBS4]
  exact zeroLine_collapse x hx g hg ε hε B hBS4

/-- **Arch leg** — `archLine` on `Re = 1+ε` equals the critical-line arch block
`∫_{Ioi 0} ĝ(τ)² k(τ)`.  The line shift `Re = 1+ε → ½`
(`LineShift.lineShift_of_differentiable`), the fold `ℝ → Ioi 0` with the real
part, and the pointwise weld `archKernel = 2 Re logDeriv Γℝ`
(`ArchWeldForm.archIntegral_eq_normSq_logDeriv`, `cosTransform_sq_eq_normSq_mellinWindow`).

REMAINING: the shift's analyticity + decay hypotheses (from
`mellinWindow_decay` / `GuinandWeil`), the half-line fold, and the real-part
identification through the weld. -/
private lemma archLine_eq_archBlock (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g)
    (ε : ℝ) (hε : 0 < ε) :
    archLine g ε
      = ((∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * archKernel τ : ℝ):ℂ) := by
  have hcast : ((1+ε:ℝ):ℂ) = (1+ε:ℂ) := by push_cast; ring
  have hhalf : ((1/2:ℝ):ℂ) = (1/2:ℂ) := by norm_num
  -- differentiability of the driving function on the closed strip
  have hd : ∀ z : ℂ, z.re ∈ Set.Icc (1/2:ℝ) (1+ε) →
      DifferentiableAt ℂ (fun z => (mellinWindow g z) ^ 2 * logDeriv Gammaℝ z) z := by
    intro z hz
    exact mellinWindow_mul_logDeriv_Gammaℝ_differentiableAt x hx g hg z
      (lt_of_lt_of_le (by norm_num) (Set.mem_Icc.mp hz).1)
  -- uniform strip decay: window decay² × Γ-growth
  obtain ⟨C₀, hC₀u⟩ := mellinWindow_decay_uniform x hx g hg (1/2) (1+ε)
  obtain ⟨C₁, hC₁0, hC₁⟩ := logDeriv_Gammaℝ_growth_wide (1+ε) (by linarith)
  have hC₀0 : 0 ≤ C₀ := by
    have h := hC₀u (1/2) (Set.mem_Icc.mpr ⟨le_rfl, by linarith⟩) 0
    norm_num at h
    exact le_trans (norm_nonneg _) h
  have hdecF : ∀ σ' ∈ Set.Icc (1/2:ℝ) (1+ε), ∀ τ : ℝ,
      ‖(mellinWindow g ((σ':ℂ)+(τ:ℂ)*Complex.I)) ^ 2
          * logDeriv Gammaℝ ((σ':ℂ)+(τ:ℂ)*Complex.I)‖
        ≤ (2*C₀^2*C₁) / (1 + τ^2) := by
    intro σ' hσ' τ
    obtain ⟨hσ'l, hσ'r⟩ := Set.mem_Icc.mp hσ'
    have hmw := hC₀u σ' hσ' τ
    have hgr := hC₁ σ' τ hσ'l hσ'r
    have ht : (0:ℝ) < 1 + τ^2 := by positivity
    have habs : 1 + |τ| ≤ 2*(1+τ^2) := by
      nlinarith [sq_nonneg (|τ| - 1), sq_abs τ]
    calc ‖(mellinWindow g ((σ':ℂ)+(τ:ℂ)*Complex.I)) ^ 2
            * logDeriv Gammaℝ ((σ':ℂ)+(τ:ℂ)*Complex.I)‖
        = ‖mellinWindow g ((σ':ℂ)+(τ:ℂ)*Complex.I)‖ ^ 2
            * ‖logDeriv Gammaℝ ((σ':ℂ)+(τ:ℂ)*Complex.I)‖ := by
          rw [norm_mul, norm_pow]
      _ ≤ (C₀/(1+τ^2))^2 * (C₁*(1+|τ|)) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hmw 2) hgr (norm_nonneg _)
            (by positivity)
      _ ≤ (2*C₀^2*C₁)/(1+τ^2) := by
          rw [div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) ht]
          have hkey : C₀^2 * (C₁*(1+|τ|)) ≤ C₀^2 * C₁ * (2*(1+τ^2)) := by
            have := mul_le_mul_of_nonneg_left habs (mul_nonneg (sq_nonneg C₀) hC₁0.le)
            nlinarith [this]
          have hkey2 := mul_le_mul_of_nonneg_right hkey ht.le
          nlinarith [hkey2]
  -- the line shift Re = 1/2 ↔ Re = 1+ε
  have hshift : (∫ τ:ℝ, (mellinWindow g (((1/2:ℝ):ℂ)+(τ:ℂ)*Complex.I))^2
        * logDeriv Gammaℝ (((1/2:ℝ):ℂ)+(τ:ℂ)*Complex.I))
      = ∫ τ:ℝ, (mellinWindow g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I))^2
        * logDeriv Gammaℝ (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) :=
    lineShift_of_differentiable (fun z => (mellinWindow g z)^2 * logDeriv Gammaℝ z)
      (1/2) (1+ε) (by linarith) hd ⟨2*C₀^2*C₁, hdecF⟩
  -- archLine is the right-line integral of the squared window against logDeriv Γℝ
  have harch : archLine g ε
      = ∫ τ:ℝ, (mellinWindow g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I))^2
        * logDeriv Gammaℝ (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) := by
    unfold archLine
    simp only [← hcast]
    congr 1
    funext τ
    rw [zeroTransform_sq x g hg]
  rw [harch, ← hshift]
  -- fold the critical line onto the half-line through the conjugation symmetry
  set H : ℝ → ℂ := fun τ => (mellinWindow g (((1/2:ℝ):ℂ)+(τ:ℂ)*Complex.I))^2
      * logDeriv Gammaℝ (((1/2:ℝ):ℂ)+(τ:ℂ)*Complex.I) with hHdef
  have hline2 : Continuous (fun τ:ℝ => ((1/2:ℝ):ℂ)+(τ:ℂ)*Complex.I) := by fun_prop
  have hHcont : Continuous H := by
    rw [hHdef]
    refine continuous_iff_continuousAt.mpr fun τ => ?_
    have hFat : ContinuousAt (fun z => (mellinWindow g z)^2 * logDeriv Gammaℝ z)
        ((fun τ:ℝ => ((1/2:ℝ):ℂ)+(τ:ℂ)*Complex.I) τ) := by
      refine (hd _ ?_).continuousAt
      have : ((((1/2:ℝ):ℂ)+(τ:ℂ)*Complex.I)).re = (1/2:ℝ) := by simp
      rw [this]
      exact Set.mem_Icc.mpr ⟨le_rfl, by linarith⟩
    exact ContinuousAt.comp (f := fun τ:ℝ => ((1/2:ℝ):ℂ)+(τ:ℂ)*Complex.I)
      hFat hline2.continuousAt
  have hHbd : ∀ τ : ℝ, ‖H τ‖ ≤ (2*C₀^2*C₁) / (1+τ^2) := by
    intro τ
    simp only [hHdef]
    exact hdecF (1/2) (Set.mem_Icc.mpr ⟨le_rfl, by linarith⟩) τ
  have hHint : Integrable H := by
    refine Integrable.mono' ((integrable_inv_one_add_sq).const_mul (2*C₀^2*C₁))
      hHcont.aestronglyMeasurable ?_
    filter_upwards with τ
    calc ‖H τ‖ ≤ (2*C₀^2*C₁) / (1+τ^2) := hHbd τ
      _ = (2*C₀^2*C₁) * (1+τ^2)⁻¹ := div_eq_mul_inv _ _
  have hHnegcont : Continuous (fun τ : ℝ => H (-τ)) := hHcont.comp continuous_neg
  have hHnegint : Integrable (fun τ : ℝ => H (-τ)) := by
    refine Integrable.mono' ((integrable_inv_one_add_sq).const_mul (2*C₀^2*C₁))
      hHnegcont.aestronglyMeasurable ?_
    filter_upwards with τ
    have h := hHbd (-τ)
    rw [show (1 + (-τ)^2 : ℝ) = 1 + τ^2 by ring] at h
    calc ‖H (-τ)‖ ≤ (2*C₀^2*C₁) / (1+τ^2) := h
      _ = (2*C₀^2*C₁) * (1+τ^2)⁻¹ := div_eq_mul_inv _ _
  -- the pointwise pairing: H(−τ) + H(τ) = ĝ(τ)²·k(τ), via the conjugation symmetry
  have hHadd : ∀ τ : ℝ, H (-τ) + H τ
      = ((cosTransform g τ^2 * archKernel τ : ℝ):ℂ) := by
    intro τ
    simp only [hHdef]
    rw [hhalf]
    have hzre : (0:ℝ) < ((1/2:ℂ)+(τ:ℂ)*Complex.I).re := by
      simp
    have hzconj := logDeriv_Gammaℝ_conj (s := (1/2:ℂ)+(τ:ℂ)*Complex.I) hzre
    have hconj_pt : (starRingEnd ℂ) ((1/2:ℂ)+(τ:ℂ)*Complex.I)
        = (1/2:ℂ)+((-τ:ℝ):ℂ)*Complex.I := by
      rw [map_add, map_mul, Complex.conj_I,
        show (starRingEnd ℂ) ((1/2:ℂ)) = (1/2:ℂ) from by
          rw [← hhalf, Complex.conj_ofReal],
        Complex.conj_ofReal]
      push_cast
      ring
    rw [hconj_pt] at hzconj
    rw [mellinWindow_critical x g hg (-τ), mellinWindow_critical x g hg τ,
      cosTransform_even g τ, hzconj]
    rw [show (((cosTransform g τ:ℝ):ℂ))^2
          * (starRingEnd ℂ) (logDeriv Gammaℝ ((1/2:ℂ)+(τ:ℂ)*Complex.I))
        + (((cosTransform g τ:ℝ):ℂ))^2 * logDeriv Gammaℝ ((1/2:ℂ)+(τ:ℂ)*Complex.I)
        = (((cosTransform g τ:ℝ):ℂ))^2 * (logDeriv Gammaℝ ((1/2:ℂ)+(τ:ℂ)*Complex.I)
            + (starRingEnd ℂ) (logDeriv Gammaℝ ((1/2:ℂ)+(τ:ℂ)*Complex.I))) from by ring,
      Complex.add_conj, RH.Thesis.ArchWeld.archKernel_eq_two_re_logDeriv_Gammaℝ τ]
    push_cast
    ring
  -- assemble: split at 0, reflect the left half, pair, and cast
  have hsplit := intervalIntegral.integral_Iic_add_Ioi (b := (0:ℝ))
    hHint.integrableOn hHint.integrableOn
  have hrefl : (∫ τ in Set.Iic (0:ℝ), H τ) = ∫ τ in Set.Ioi (0:ℝ), H (-τ) := by
    have h := integral_comp_neg_Iic (0:ℝ) (fun y => H (-y))
    simp only [neg_neg, neg_zero] at h
    exact h
  calc (∫ τ:ℝ, H τ)
      = (∫ τ in Set.Iic (0:ℝ), H τ) + ∫ τ in Set.Ioi (0:ℝ), H τ := hsplit.symm
    _ = (∫ τ in Set.Ioi (0:ℝ), H (-τ)) + ∫ τ in Set.Ioi (0:ℝ), H τ := by rw [hrefl]
    _ = ∫ τ in Set.Ioi (0:ℝ), (H (-τ) + H τ) :=
        (MeasureTheory.integral_add hHnegint.integrableOn hHint.integrableOn).symm
    _ = ∫ τ in Set.Ioi (0:ℝ), ((cosTransform g τ^2 * archKernel τ : ℝ):ℂ) :=
        MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun τ _ => hHadd τ)
    _ = ((∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * archKernel τ : ℝ):ℂ) :=
        integral_ofReal

/-- **Complex summability of the weighted zero transforms.**  Same dyadic-mass
bucket argument as `Hadamard.xiZeros_summable_divisor_inv_sq` /
`ZeroSideSwap.xiZeros_summable_divisor_log_inv_sq`, with the bounded transform
`‖zeroTransform g ρ‖` (window decay) in place of `1/‖ρ‖²`. -/
private lemma zeroSum_summable_complex (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) :
    Summable (fun ρ : XiZeros => (xiDivisor ρ.val:ℂ) * zeroTransform g ρ.val) := by
  have hx2 : 1 < x ^ 2 := by nlinarith
  have hgW : IsWindow (x ^ 2) (autocorr g) := autocorr_isWindow x hx g hg
  obtain ⟨C, hC⟩ := mellinWindow_decay_uniform (x ^ 2) hx2 (autocorr g) hgW 0 1
  have hbound : ∀ ρ : XiZeros, ‖zeroTransform g ρ.val‖ ≤ C / ‖ρ.val‖ ^ 2 := by
    intro ρ
    obtain ⟨_, hre0, hre1⟩ := (xi_zero_iff ρ.val).mp ρ.property
    have hmem : ρ.val.re ∈ Set.Icc (0:ℝ) 1 := ⟨hre0.le, hre1.le⟩
    have hz : (ρ.val.re : ℂ) + (ρ.val.im : ℂ) * Complex.I = ρ.val := Complex.re_add_im ρ.val
    have hstep := hC ρ.val.re hmem ρ.val.im
    rw [hz] at hstep
    have hCnn : 0 ≤ C := by
      have hnonneg : 0 ≤ C / (1 + ρ.val.im ^ 2) := le_trans (norm_nonneg _) hstep
      have hpos : (0:ℝ) < 1 + ρ.val.im ^ 2 := by positivity
      by_contra hneg
      push_neg at hneg
      exact absurd hnonneg (not_le.mpr (div_neg_of_neg_of_pos hneg hpos))
    have hnormsq : ‖ρ.val‖ ^ 2 = ρ.val.re ^ 2 + ρ.val.im ^ 2 := by
      have h := Complex.sq_norm_sub_sq_re ρ.val
      linarith
    have hre_sq_le : ρ.val.re ^ 2 ≤ 1 := by nlinarith [hre0, hre1]
    have hle : ‖ρ.val‖ ^ 2 ≤ 1 + ρ.val.im ^ 2 := by rw [hnormsq]; linarith
    have hρ_ne : ρ.val ≠ 0 := by
      intro h0
      rw [h0] at hre0
      simp at hre0
    have hnormpos : (0:ℝ) < ‖ρ.val‖ := norm_pos_iff.mpr hρ_ne
    have hposρ : (0:ℝ) < ‖ρ.val‖ ^ 2 := pow_pos hnormpos 2
    calc ‖zeroTransform g ρ.val‖ = ‖mellinWindow (autocorr g) ρ.val‖ := by
          rw [mellinWindow_autocorr_eq]
      _ ≤ C / (1 + ρ.val.im ^ 2) := hstep
      _ ≤ C / ‖ρ.val‖ ^ 2 := div_le_div_of_nonneg_left hCnn hposρ hle
  have hnormle : ∀ ρ : XiZeros, ‖(xiDivisor ρ.val:ℂ) * zeroTransform g ρ.val‖
      ≤ C * ((xiDivisor ρ.val:ℝ) / ‖ρ.val‖ ^ 2) := by
    intro ρ
    rw [norm_mul, Complex.norm_intCast, abs_of_nonneg (xiDivisor_nonneg ρ.val)]
    calc (xiDivisor ρ.val:ℝ) * ‖zeroTransform g ρ.val‖
        ≤ (xiDivisor ρ.val:ℝ) * (C / ‖ρ.val‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hbound ρ) (xiDivisor_nonneg ρ.val)
      _ = C * ((xiDivisor ρ.val:ℝ) / ‖ρ.val‖ ^ 2) := by ring
  exact Summable.of_norm_bounded (xiZeros_summable_divisor_inv_sq.mul_left C) hnormle

/-- **Real summability** — the frozen target's first conjunct.  PROVED: the real
part of the complex summand, via `Complex.reCLM`. -/
private lemma zeroSum_summable (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) :
    Summable (fun ρ : XiZeros => (xiDivisor ρ.val:ℝ) * (zeroTransform g ρ.val).re) := by
  have h := (zeroSum_summable_complex x hx g hg).map Complex.reCLM.toAddMonoidHom
    Complex.reCLM.continuous
  refine h.congr (fun ρ => ?_)
  simp [Complex.mul_re, Complex.intCast_re, Complex.intCast_im]

/-- **(D) value identity** — `((weilForm x g : ℝ) : ℂ) = Σ_ρ m_ρ·zeroTransform g ρ`.
PROVED: `(1/π)·(A) = weilForm` (the arch weld + `2π M₀² ↦ 2 M₀²`, `2π primeComb ↦
2 primeComb`) and `(1/π)·driver = Σ` (B+C), so both sides multiply `π` to the same
driver; cancel `π`. -/
private lemma weilForm_eq_zeroSum_complex (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g)
    (ε : ℝ) (hε : 0 < ε)
    (hΛ : ∀ τ : ℝ, completedRiemannZeta ((1+ε:ℂ)+(τ:ℂ)*Complex.I) ≠ 0) :
    ((weilForm x g : ℝ):ℂ)
      = ∑' ρ : XiZeros, (xiDivisor ρ.val:ℂ) * zeroTransform g ρ.val := by
  have hπ : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hA := driver_eq_rightLine x hx g hg ε hε hΛ
  have hB := driver_eq_piZeroSum x hx g hg ε hε
  have harch := archLine_eq_archBlock x hx g hg ε hε
  have hw : weilForm x g = 2 * poleMoment g ^ 2
      + (1 / Real.pi) * (∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * archKernel τ)
      - 2 * primeComb x g := rfl
  have key : (Real.pi:ℂ) * ((weilForm x g : ℝ):ℂ) = driver g (1+ε) := by
    rw [hA, harch, hw]; push_cast; field_simp
  rw [hB] at key
  exact (mul_left_cancel₀ hπ key)

/-- **THE RETIREMENT TARGET — proved modulo the five named legs.**  Byte-identical
to `ExplicitFormula.lean:28`.  Real summability from `zeroSum_summable`; the value
from `weilForm_eq_zeroSum_complex` at `ε = 1` (`completedRiemannZeta ≠ 0` on
`Re = 2` by `PoleTerms.completedRiemannZeta_ne_zero_of_one_lt_re`), taking real
parts through the complex tsum. -/
private theorem explicit_formula_windows_weighted :
    ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g →
      Summable (fun ρ : XiZeros =>
        (xiDivisor ρ.val : ℝ) * (zeroTransform g ρ.val).re) ∧
      weilForm x g = ∑' ρ : XiZeros,
        (xiDivisor ρ.val : ℝ) * (zeroTransform g ρ.val).re := by
  intro x hx g hg
  refine ⟨zeroSum_summable x hx g hg, ?_⟩
  have hΛ : ∀ τ : ℝ, completedRiemannZeta ((1+(1:ℝ):ℂ)+(τ:ℂ)*Complex.I) ≠ 0 := by
    intro τ
    apply RH.Thesis.PoleTerms.completedRiemannZeta_ne_zero_of_one_lt_re
    simp
  have hval := weilForm_eq_zeroSum_complex x hx g hg 1 one_pos hΛ
  have hre := congrArg Complex.re hval
  rw [Complex.ofReal_re, Complex.re_tsum (zeroSum_summable_complex x hx g hg)] at hre
  rw [hre]
  apply tsum_congr
  intro ρ
  rw [Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero]

end RH.Thesis.Assembly

end

section

open Complex Real MeasureTheory
open RH.Thesis RH.Thesis.ExplicitFormulaWindows RH.Thesis.Xi

namespace RH.Thesis

/-- The whole-line Mellin/Laplace transform of a bare Gaussian `e^{-a w²}` against the
character `e^{s w}` is the classical closed Gaussian form `√(π/a)·e^{s²/(4a)}`.
Stands on `integral_cexp_quadratic` (Mathlib Gaussian/FourierTransform.lean). -/
private theorem mellin_gaussian (a : ℝ) (ha : 0 < a) (s : ℂ) :
    (∫ w : ℝ, (Real.exp (-a * w ^ 2) : ℂ) * Complex.exp (s * (w : ℂ)))
      = (↑Real.pi / (a : ℂ)) ^ (1 / 2 : ℂ) * Complex.exp (s ^ 2 / (4 * a)) := by
  have hb : ((-a : ℂ)).re < 0 := by simp [ha]
  have key := integral_cexp_quadratic hb s 0
  -- Massage the integrand into the `cexp (b w² + c w + d)` shape.
  have hpt : ∀ w : ℝ, (Real.exp (-a * w ^ 2) : ℂ) * Complex.exp (s * (w : ℂ))
      = Complex.exp ((-a : ℂ) * (w : ℂ) ^ 2 + s * (w : ℂ) + 0) := by
    intro w
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hpt]
  rw [key]
  congr 1
  · norm_num
  · congr 1
    field_simp
    ring

/-- The **tuned width** `a₀ = |σγ|/π` (σ = ρ.re − ½, γ = ρ.im): the Gaussian width that
puts the transform's phase at ρ exactly at `±π/2`, i.e. makes it purely imaginary. -/
private noncomputable def tunedWidth (ρ : ℂ) : ℝ := |(ρ.re - 1/2) * ρ.im| / Real.pi

open scoped Topology

/-- Integrability of the shifted-Gaussian character `e^{-a w²}·e^{s w}` (whole line). -/
private theorem integrable_gaussChar (a : ℝ) (ha : 0 < a) (s : ℂ) :
    Integrable (fun w : ℝ => (Real.exp (-a * w ^ 2) : ℂ) * Complex.exp (s * (w : ℂ))) := by
  have hb : (0:ℝ) < (a:ℂ).re := by simpa using ha
  have hpt : (fun w : ℝ => (Real.exp (-a * w ^ 2):ℂ) * Complex.exp (s*(w:ℂ)))
      = (fun w:ℝ => Complex.exp ((-(a:ℂ))*(w:ℂ)^2 + s*(w:ℂ) + 0)) := by
    funext w; rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [hpt]; exact integrable_cexp_quadratic hb s 0

/-- The real Gaussian-character integrand `e^{-a w²}·e^{σ w}` is integrable on the line.
Stands on `integrable_gaussChar` (this file) via `Integrable.norm`. -/
private theorem integrable_gaussTail (a : ℝ) (ha : 0 < a) (σ : ℝ) :
    Integrable (fun w : ℝ => Real.exp (-a * w ^ 2) * Real.exp (σ * w)) := by
  have hI := (integrable_gaussChar a ha (σ : ℂ)).norm
  refine hI.congr ?_
  filter_upwards with w
  have hre : ((σ : ℂ) * (w : ℂ)).re = σ * w := by simp [Complex.mul_re]
  rw [norm_mul, Complex.norm_exp, hre, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]

/-- **Piece (a) — closed Gaussian form of the cos-modulated window (uncut).** The
Mellin/Laplace transform of `e^{-a w²}·cos(μ w)` against `e^{(ρ−½)w}` is a sum of two
frequency-shifted Gaussians `(√(π/a)/2)·(e^{(ρ−½+iμ)²/4a} + e^{(ρ−½−iμ)²/4a})`. -/
private theorem mellinWindow_gaussCos (a : ℝ) (ha : 0 < a) (μ : ℝ) (ρ : ℂ) :
    mellinWindow (fun w => Real.exp (-a*w^2) * Real.cos (μ*w)) ρ
      = (Real.sqrt (Real.pi/a) : ℂ)/2
          * (Complex.exp ((ρ - 1/2 + μ*Complex.I)^2/(4*a))
             + Complex.exp ((ρ - 1/2 - μ*Complex.I)^2/(4*a))) := by
  unfold mellinWindow
  have hcpow : (↑Real.pi / (a : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt (Real.pi / a) : ℂ) := by
    have hnn : (0 : ℝ) ≤ Real.pi / a := by positivity
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hnn]; push_cast; norm_num
  have hpt : ∀ w : ℝ,
      ((Real.exp (-a*w^2) * Real.cos (μ*w) : ℝ) : ℂ) * Complex.exp ((ρ - 1/2) * (w:ℂ))
      = (1/2) * ((Real.exp (-a*w^2):ℂ) * Complex.exp ((ρ - 1/2 + μ*Complex.I) * (w:ℂ)))
        + (1/2) * ((Real.exp (-a*w^2):ℂ) * Complex.exp ((ρ - 1/2 - μ*Complex.I) * (w:ℂ))) := by
    intro w
    have e1 : Complex.exp ((ρ - 1/2 + (μ:ℂ)*Complex.I) * (w:ℂ))
        = Complex.exp ((ρ-1/2)*(w:ℂ)) * Complex.exp (((μ*w:ℝ):ℂ)*Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have e2 : Complex.exp ((ρ - 1/2 - (μ:ℂ)*Complex.I) * (w:ℂ))
        = Complex.exp ((ρ-1/2)*(w:ℂ)) * Complex.exp (-((μ*w:ℝ):ℂ)*Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos, e1, e2]
    ring
  rw [MeasureTheory.integral_congr_ae (ae_of_all _ hpt), MeasureTheory.integral_add
      ((integrable_gaussChar a ha _).const_mul _) ((integrable_gaussChar a ha _).const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    mellin_gaussian a ha (ρ - 1/2 + μ*Complex.I), mellin_gaussian a ha (ρ - 1/2 - μ*Complex.I),
    hcpow]
  ring

/-- The **detuning**: `δ(ρ₀,a) = πa/σ` (`σ = ρ₀.re − ½`) — the exact shift
away from `γ = ρ₀.im` that puts the resonant half of the cos-modulated
transform's phase at EXACTLY `π/2`, for every width `a`. -/
private noncomputable def detuning (ρ₀ : ℂ) (a : ℝ) : ℝ := Real.pi * a / (ρ₀.re - 1 / 2)

/-- The **resonant frequency** `μ = γ − δ`. -/
private noncomputable def resFreq (ρ₀ : ℂ) (a : ℝ) : ℝ := ρ₀.im - detuning ρ₀ a

/-- The defining identity, EXACT (no leading-order slack): `σ·δ = πa`. -/
private theorem sigma_mul_detuning (ρ₀ : ℂ) (a : ℝ) (hσ : ρ₀.re ≠ 1 / 2) :
    (ρ₀.re - 1 / 2) * detuning ρ₀ a = Real.pi * a := by
  have hσ' : ρ₀.re - 1 / 2 ≠ 0 := sub_ne_zero.mpr hσ
  unfold detuning
  rw [mul_div_cancel₀]
  exact hσ'

/-- `|δ| < |γ|/2` once the width is below half the tuned width — the room
Stage D1's dominance argument spends (reuses `tunedWidth`, Phase 2). -/
private theorem detuning_abs_lt_half (ρ₀ : ℂ) (hσ : ρ₀.re ≠ 1 / 2)
    (a : ℝ) (ha : 0 < a) (haT : a < tunedWidth ρ₀ / 2) :
    |detuning ρ₀ a| < |ρ₀.im| / 2 := by
  have hσpos : 0 < |ρ₀.re - 1 / 2| := abs_pos.mpr (sub_ne_zero.mpr hσ)
  unfold detuning
  rw [abs_div, abs_of_pos (mul_pos Real.pi_pos ha), div_lt_iff₀ hσpos]
  have hTeq : tunedWidth ρ₀ * Real.pi = |ρ₀.re - 1 / 2| * |ρ₀.im| := by
    unfold tunedWidth
    rw [abs_mul]
    field_simp
  nlinarith [mul_lt_mul_of_pos_left haT Real.pi_pos, hTeq]

/-- **Real part of the cos-modulated window's transform, in closed real
form, at every `ρ` and `μ`** — the two-Gaussian sum's real part read off by
the same `Complex.exp_re` computation as `mellinWindow_gauss_re`, applied to
each of the two shifted-frequency exponents `mellinWindow_gaussCos` already
supplies. -/
private theorem mellinWindow_gaussCos_re (a : ℝ) (ha : 0 < a) (μ : ℝ) (ρ : ℂ) :
    (mellinWindow (fun w => Real.exp (-a * w ^ 2) * Real.cos (μ * w)) ρ).re
      = Real.sqrt (Real.pi / a) / 2 *
          (Real.exp (((ρ.re - 1/2)^2 - (ρ.im + μ)^2) / (4*a))
             * Real.cos ((2 * (ρ.re - 1/2) * (ρ.im + μ)) / (4*a))
           + Real.exp (((ρ.re - 1/2)^2 - (ρ.im - μ)^2) / (4*a))
             * Real.cos ((2 * (ρ.re - 1/2) * (ρ.im - μ)) / (4*a))) := by
  have hre1 : (ρ - 1/2 + (μ:ℂ)*Complex.I).re = ρ.re - 1/2 := by
    simp [Complex.add_re, Complex.sub_re]
  have him1 : (ρ - 1/2 + (μ:ℂ)*Complex.I).im = ρ.im + μ := by
    simp [Complex.add_im, Complex.sub_im]
  have hre2 : (ρ - 1/2 - (μ:ℂ)*Complex.I).re = ρ.re - 1/2 := by
    simp [Complex.sub_re]
  have him2 : (ρ - 1/2 - (μ:ℂ)*Complex.I).im = ρ.im - μ := by
    simp [Complex.sub_im]
  have hZre1 : ((ρ - 1/2 + (μ:ℂ)*Complex.I)^2/(4*(a:ℂ))).re
      = ((ρ.re-1/2)^2 - (ρ.im+μ)^2)/(4*a) := by
    rw [show (4*(a:ℂ)) = ((4*a:ℝ):ℂ) from by push_cast; ring, Complex.div_ofReal_re]
    congr 1
    rw [pow_two, Complex.mul_re, hre1, him1]; ring
  have hZim1 : ((ρ - 1/2 + (μ:ℂ)*Complex.I)^2/(4*(a:ℂ))).im
      = (2*(ρ.re-1/2)*(ρ.im+μ))/(4*a) := by
    rw [show (4*(a:ℂ)) = ((4*a:ℝ):ℂ) from by push_cast; ring, Complex.div_ofReal_im]
    congr 1
    rw [pow_two, Complex.mul_im, hre1, him1]; ring
  have hZre2 : ((ρ - 1/2 - (μ:ℂ)*Complex.I)^2/(4*(a:ℂ))).re
      = ((ρ.re-1/2)^2 - (ρ.im-μ)^2)/(4*a) := by
    rw [show (4*(a:ℂ)) = ((4*a:ℝ):ℂ) from by push_cast; ring, Complex.div_ofReal_re]
    congr 1
    rw [pow_two, Complex.mul_re, hre2, him2]; ring
  have hZim2 : ((ρ - 1/2 - (μ:ℂ)*Complex.I)^2/(4*(a:ℂ))).im
      = (2*(ρ.re-1/2)*(ρ.im-μ))/(4*a) := by
    rw [show (4*(a:ℂ)) = ((4*a:ℝ):ℂ) from by push_cast; ring, Complex.div_ofReal_im]
    congr 1
    rw [pow_two, Complex.mul_im, hre2, him2]; ring
  have hpre : (Real.sqrt (Real.pi/a) : ℂ)/2 = ((Real.sqrt (Real.pi/a)/2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [mellinWindow_gaussCos a ha μ ρ, hpre, Complex.re_ofReal_mul, Complex.add_re,
    Complex.exp_re, Complex.exp_re, hZre1, hZim1, hZre2, hZim2]

/-- **Imaginary part of the cos-modulated window's transform, in closed real
form** — the companion of `mellinWindow_gaussCos_re`. -/
private theorem mellinWindow_gaussCos_im (a : ℝ) (ha : 0 < a) (μ : ℝ) (ρ : ℂ) :
    (mellinWindow (fun w => Real.exp (-a * w ^ 2) * Real.cos (μ * w)) ρ).im
      = Real.sqrt (Real.pi / a) / 2 *
          (Real.exp (((ρ.re - 1/2)^2 - (ρ.im + μ)^2) / (4*a))
             * Real.sin ((2 * (ρ.re - 1/2) * (ρ.im + μ)) / (4*a))
           + Real.exp (((ρ.re - 1/2)^2 - (ρ.im - μ)^2) / (4*a))
             * Real.sin ((2 * (ρ.re - 1/2) * (ρ.im - μ)) / (4*a))) := by
  have hre1 : (ρ - 1/2 + (μ:ℂ)*Complex.I).re = ρ.re - 1/2 := by
    simp [Complex.add_re, Complex.sub_re]
  have him1 : (ρ - 1/2 + (μ:ℂ)*Complex.I).im = ρ.im + μ := by
    simp [Complex.add_im, Complex.sub_im]
  have hre2 : (ρ - 1/2 - (μ:ℂ)*Complex.I).re = ρ.re - 1/2 := by
    simp [Complex.sub_re]
  have him2 : (ρ - 1/2 - (μ:ℂ)*Complex.I).im = ρ.im - μ := by
    simp [Complex.sub_im]
  have hZre1 : ((ρ - 1/2 + (μ:ℂ)*Complex.I)^2/(4*(a:ℂ))).re
      = ((ρ.re-1/2)^2 - (ρ.im+μ)^2)/(4*a) := by
    rw [show (4*(a:ℂ)) = ((4*a:ℝ):ℂ) from by push_cast; ring, Complex.div_ofReal_re]
    congr 1
    rw [pow_two, Complex.mul_re, hre1, him1]; ring
  have hZim1 : ((ρ - 1/2 + (μ:ℂ)*Complex.I)^2/(4*(a:ℂ))).im
      = (2*(ρ.re-1/2)*(ρ.im+μ))/(4*a) := by
    rw [show (4*(a:ℂ)) = ((4*a:ℝ):ℂ) from by push_cast; ring, Complex.div_ofReal_im]
    congr 1
    rw [pow_two, Complex.mul_im, hre1, him1]; ring
  have hZre2 : ((ρ - 1/2 - (μ:ℂ)*Complex.I)^2/(4*(a:ℂ))).re
      = ((ρ.re-1/2)^2 - (ρ.im-μ)^2)/(4*a) := by
    rw [show (4*(a:ℂ)) = ((4*a:ℝ):ℂ) from by push_cast; ring, Complex.div_ofReal_re]
    congr 1
    rw [pow_two, Complex.mul_re, hre2, him2]; ring
  have hZim2 : ((ρ - 1/2 - (μ:ℂ)*Complex.I)^2/(4*(a:ℂ))).im
      = (2*(ρ.re-1/2)*(ρ.im-μ))/(4*a) := by
    rw [show (4*(a:ℂ)) = ((4*a:ℝ):ℂ) from by push_cast; ring, Complex.div_ofReal_im]
    congr 1
    rw [pow_two, Complex.mul_im, hre2, him2]; ring
  have hpre : (Real.sqrt (Real.pi/a) : ℂ)/2 = ((Real.sqrt (Real.pi/a)/2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [mellinWindow_gaussCos a ha μ ρ, hpre, Complex.im_ofReal_mul, Complex.add_im,
    Complex.exp_im, Complex.exp_im, hZre1, hZim1, hZre2, hZim2]

/-- At the resonant frequency `μ = resFreq ρ₀ a`, the SECOND (resonant)
term's phase argument is EXACTLY `π/2` — the exact identity `σδ = πa`
(`sigma_mul_detuning`) read through the cos/sin arguments. -/
private theorem resonant_arg_eq (ρ₀ : ℂ) (hσ : ρ₀.re ≠ 1 / 2) (a : ℝ) (ha : 0 < a) :
    (2 * (ρ₀.re - 1 / 2) * (ρ₀.im - resFreq ρ₀ a)) / (4 * a) = Real.pi / 2 := by
  unfold resFreq
  rw [show ρ₀.im - (ρ₀.im - detuning ρ₀ a) = detuning ρ₀ a from by ring,
    show (2 * (ρ₀.re - 1/2) * detuning ρ₀ a) = 2 * ((ρ₀.re - 1/2) * detuning ρ₀ a) from by ring,
    sigma_mul_detuning ρ₀ a hσ]
  have ha' : a ≠ 0 := ha.ne'
  field_simp
  ring

/-- The reverse-triangle bound `(3/2)|γ| < |2γ − δ|` once `|δ| < |γ|/2` —
the room between the resonant mismatch and the OTHER (non-resonant)
frequency `2γ − δ`. -/
private theorem nu_abs_gt (γ δ : ℝ) (hδabs : |δ| < |γ| / 2) : (3/2 : ℝ) * |γ| < |2 * γ - δ| := by
  have htri : |2 * γ| - |δ| ≤ |2 * γ - δ| := abs_sub_abs_le_abs_sub (2 * γ) δ
  have h2γ : |2 * γ| = 2 * |γ| := by rw [abs_mul]; norm_num
  rw [h2γ] at htri
  linarith [hδabs]

/-- **The resonant family, named** (extracted from
`exists_window_phase_dominant_detuned`'s inline `g0`): the bare cos-modulated
Gaussian `e^{-aw²}·cos(μw)`, as a standalone def so lemmas can be stated about
it directly. -/
private noncomputable def cosGaussWin (a μ : ℝ) : ℝ → ℝ := fun w => Real.exp (-a * w ^ 2) * Real.cos (μ * w)

private theorem cosGaussWin_apply (a μ w : ℝ) :
    cosGaussWin a μ w = Real.exp (-a * w ^ 2) * Real.cos (μ * w) := rfl

/-- **The critical-strip bound** (D2's structural gift): every zero of `ξ`
lies in the open strip `0 < Re < 1` (`xi_zero_iff` unpacks to
`IsNontrivialZero`, `Zeros.lean`), so `(Re ρ' − ½)² < ¼` for EVERY zero `ρ'`
— not just the distinguished off-line `ρ₀`. This is what turns "a bound at
one point" into "a bound uniform over the whole zero set." -/
private theorem xiZero_shift_sq_lt_quarter (u : XiZeros) : (u.val.re - 1 / 2) ^ 2 < 1 / 4 := by
  have h := (xi_zero_iff u.val).mp u.property
  unfold IsNontrivialZero at h
  obtain ⟨-, h0, h1⟩ := h
  nlinarith [mul_pos h0 (show (0 : ℝ) < 1 - u.val.re from by linarith)]

/-- **Conjugate symmetry.** `zeroTransform`'s window is real-valued (`autocorr g`),
so conjugating the integrand only conjugates the exponent's `ρ`:
`zeroTransform g (conj ρ) = conj (zeroTransform g ρ)`. Stands on
`MeasureTheory.integral_conj` (integration commutes with conjugation,
unconditionally) and `Complex.exp_conj`. -/
private theorem zeroTransform_conj (g : ℝ → ℝ) (ρ : ℂ) :
    zeroTransform g ((starRingEnd ℂ) ρ) = (starRingEnd ℂ) (zeroTransform g ρ) := by
  unfold zeroTransform
  rw [← integral_conj]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with w
  have hexp : (starRingEnd ℂ) ((ρ - 1 / 2) * (w : ℂ)) = ((starRingEnd ℂ) ρ - 1 / 2) * (w : ℂ) := by
    have h2 : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat _ 2
    simp [map_mul, map_sub, Complex.conj_ofReal, h2]
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, hexp]

/-- **Stage E2(c), closed: the orbit reinforcement.** The reflection-conjugate
partner `1 − conj ρ₀` of any zero pays EXACTLY the same real part as `ρ₀` itself:
`zeroTransform_reflect` (unconditional, `ExplicitFormulaWindows.lean`) gives the
`ρ ↔ 1−ρ` symmetry, `zeroTransform_conj` above gives the conjugate symmetry from
`g`'s realness, and `Complex.conj_re` closes the loop. The partner's payment
reinforces rather than dilutes `ρ₀`'s contribution — it never needs a separate
suppression estimate. -/
private theorem zeroTransform_orbit_partner_re_eq (g : ℝ → ℝ) (ρ₀ : ℂ) :
    (zeroTransform g (1 - (starRingEnd ℂ) ρ₀)).re = (zeroTransform g ρ₀).re := by
  have h1 : (1 : ℂ) - (starRingEnd ℂ) ρ₀ = (starRingEnd ℂ) (1 - ρ₀) := by
    rw [map_sub, map_one]
  rw [h1, zeroTransform_conj, zeroTransform_reflect]
  exact Complex.conj_re _

/-- **The completing-the-square identity** underlying the drift-tail bound: at
the point `p` with `σ := p - c/(2a)`, the gap between the tangent-linear upper
bound and the true quadratic-plus-linear exponent is exactly `a(w-p)²` — a
pure algebraic identity (no positivity used yet). -/
private lemma gaussDrift_identity (a c p σ w : ℝ) (ha : a ≠ 0) (hσ : σ = p - c / (2 * a)) :
    (c ^ 2 / (4 * a) - a * σ ^ 2 - 2 * a * σ * (w - p)) - (-a * w ^ 2 + c * w) = a * (w - p) ^ 2 := by
  subst hσ
  field_simp
  ring

/-- **The tangent-linear pointwise bound**, at a general reference point `p`:
`-aw²+cw ≤ [const] - 2aσ(w-p)`, `σ = p - c/(2a)` — the drop of the `a(w-p)²
≥ 0` term from the identity above. -/
private lemma gaussDrift_pointwise_le (a c p σ w : ℝ) (ha : 0 < a) (hσ : σ = p - c / (2 * a)) :
    -a * w ^ 2 + c * w ≤ c ^ 2 / (4 * a) - a * σ ^ 2 - 2 * a * σ * (w - p) := by
  have h := gaussDrift_identity a c p σ w ha.ne' hσ
  nlinarith [mul_nonneg ha.le (sq_nonneg (w - p))]

/-- **Right-tail pointwise bound**, `p = n`, `σ = s = n - c/(2a)`, expanded
into the "constant `+` linear-in-`w`" shape the exponential-tail integral
(`integral_exp_mul_Ioi`) consumes directly. -/
private lemma gaussDrift_pointwise_le_right (a c n s w : ℝ) (ha : 0 < a)
    (hs : s = n - c / (2 * a)) :
    -a * w ^ 2 + c * w ≤ (c ^ 2 / (4 * a) - a * s ^ 2 + 2 * a * s * n) - 2 * a * s * w := by
  have h := gaussDrift_pointwise_le a c n s w ha hs
  linarith [h, show 2 * a * s * (w - n) = 2 * a * s * w - 2 * a * s * n from by ring]

/-- **Left-tail pointwise bound**, `p = -n`, `σ = -t`, `t = n + c/(2a)`. -/
private lemma gaussDrift_pointwise_le_left (a c n t w : ℝ) (ha : 0 < a)
    (ht : t = n + c / (2 * a)) :
    -a * w ^ 2 + c * w ≤ (c ^ 2 / (4 * a) - a * t ^ 2 + 2 * a * t * n) + 2 * a * t * w := by
  have hσ : -t = -n - c / (2 * a) := by rw [ht]; ring
  have h := gaussDrift_pointwise_le a c (-n) (-t) w ha hσ
  linarith [h, show 2 * a * (-t) * (w - (-n)) = -(2 * a * t * w) - 2 * a * t * n from by ring]

/-- **Right-tail integral bound.** The drift-tilted Gaussian's mass on
`Ioi n` is controlled by the plain-exponential tail
(`integral_exp_mul_Ioi`/`integrableOn_exp_mul_Ioi`, `ImproperIntegrals.lean`)
via the pointwise comparison above. -/
private lemma gaussDrift_tail_Ioi_le (a c n s : ℝ) (ha : 0 < a) (hs : s = n - c / (2 * a))
    (hspos : 0 < s) :
    ∫ w in Set.Ioi n, Real.exp (-a * w ^ 2) * Real.exp (c * w)
      ≤ Real.exp (c ^ 2 / (4 * a) - a * s ^ 2) * (1 / (2 * a * s)) := by
  have hk : (-(2 * a * s) : ℝ) < 0 := by nlinarith
  set K : ℝ := c ^ 2 / (4 * a) - a * s ^ 2 + 2 * a * s * n with hKdef
  have hpt : ∀ w : ℝ, Real.exp (-a * w ^ 2) * Real.exp (c * w)
      ≤ Real.exp K * Real.exp (-(2 * a * s) * w) := by
    intro w
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by
      have h := gaussDrift_pointwise_le_right a c n s w ha hs
      linarith [h])
  have hfint : IntegrableOn (fun w : ℝ => Real.exp (-a * w ^ 2) * Real.exp (c * w)) (Set.Ioi n) :=
    (integrable_gaussTail a ha c).integrableOn
  have hbint : IntegrableOn (fun w : ℝ => Real.exp K * Real.exp (-(2 * a * s) * w)) (Set.Ioi n) :=
    (integrableOn_exp_mul_Ioi hk n).const_mul _
  have hmono : ∫ w in Set.Ioi n, Real.exp (-a * w ^ 2) * Real.exp (c * w)
      ≤ ∫ w in Set.Ioi n, Real.exp K * Real.exp (-(2 * a * s) * w) :=
    setIntegral_mono_on hfint hbint measurableSet_Ioi (fun w _ => hpt w)
  rw [integral_const_mul, integral_exp_mul_Ioi hk n] at hmono
  have hexp : Real.exp K * Real.exp (-(2 * a * s) * n) = Real.exp (c ^ 2 / (4 * a) - a * s ^ 2) := by
    rw [hKdef, ← Real.exp_add]; congr 1; ring
  have hval : Real.exp K * (-Real.exp (-(2 * a * s) * n) / -(2 * a * s))
      = Real.exp (c ^ 2 / (4 * a) - a * s ^ 2) * (1 / (2 * a * s)) := by
    rw [neg_div_neg_eq,
      show Real.exp K * (Real.exp (-(2 * a * s) * n) / (2 * a * s))
          = (Real.exp K * Real.exp (-(2 * a * s) * n)) * (1 / (2 * a * s)) from by ring,
      hexp]
  linarith [hmono, hval.ge, hval.le]

/-- **Left-tail integral bound.** Symmetric to the right-tail bound, via
`integral_exp_mul_Iic`/`integrableOn_exp_mul_Iic` on `Iic (-n)` (the true set
`Iio (-n)` is a subset, handled by `setIntegral_mono_set` using the
integrand's nonnegativity — no `Iio`/`Iic` ae-equality lemma needed). -/
private lemma gaussDrift_tail_Iio_le (a c n t : ℝ) (ha : 0 < a) (ht : t = n + c / (2 * a))
    (htpos : 0 < t) :
    ∫ w in Set.Iio (-n), Real.exp (-a * w ^ 2) * Real.exp (c * w)
      ≤ Real.exp (c ^ 2 / (4 * a) - a * t ^ 2) * (1 / (2 * a * t)) := by
  have hk : (0:ℝ) < 2 * a * t := by positivity
  set K : ℝ := c ^ 2 / (4 * a) - a * t ^ 2 + 2 * a * t * n with hKdef
  have hpt : ∀ w : ℝ, Real.exp (-a * w ^ 2) * Real.exp (c * w)
      ≤ Real.exp K * Real.exp ((2 * a * t) * w) := by
    intro w
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by
      have h := gaussDrift_pointwise_le_left a c n t w ha ht
      linarith [h])
  have hgnn : ∀ w : ℝ, 0 ≤ Real.exp K * Real.exp ((2 * a * t) * w) := fun w => by positivity
  have hbint_Iic : IntegrableOn (fun w : ℝ => Real.exp K * Real.exp ((2 * a * t) * w))
      (Set.Iic (-n)) :=
    (integrableOn_exp_mul_Iic hk (-n)).const_mul _
  have hbint_Iio : IntegrableOn (fun w : ℝ => Real.exp K * Real.exp ((2 * a * t) * w))
      (Set.Iio (-n)) :=
    hbint_Iic.mono_set Set.Iio_subset_Iic_self
  have hfint : IntegrableOn (fun w : ℝ => Real.exp (-a * w ^ 2) * Real.exp (c * w))
      (Set.Iio (-n)) := (integrable_gaussTail a ha c).integrableOn
  have hmono1 : ∫ w in Set.Iio (-n), Real.exp (-a * w ^ 2) * Real.exp (c * w)
      ≤ ∫ w in Set.Iio (-n), Real.exp K * Real.exp ((2 * a * t) * w) :=
    setIntegral_mono_on hfint hbint_Iio measurableSet_Iio (fun w _ => hpt w)
  have hmono2 : ∫ w in Set.Iio (-n), Real.exp K * Real.exp ((2 * a * t) * w)
      ≤ ∫ w in Set.Iic (-n), Real.exp K * Real.exp ((2 * a * t) * w) :=
    setIntegral_mono_set hbint_Iic (Filter.Eventually.of_forall hgnn)
      (Set.Iio_subset_Iic_self.eventuallyLE)
  rw [integral_const_mul] at hmono1
  rw [integral_const_mul, integral_const_mul, integral_exp_mul_Iic hk (-n)] at hmono2
  have hexp : Real.exp K * Real.exp ((2 * a * t) * -n) = Real.exp (c ^ 2 / (4 * a) - a * t ^ 2) := by
    rw [hKdef, ← Real.exp_add]; congr 1; ring
  have hval : Real.exp K * (Real.exp ((2 * a * t) * -n) / (2 * a * t))
      = Real.exp (c ^ 2 / (4 * a) - a * t ^ 2) * (1 / (2 * a * t)) := by
    rw [show Real.exp K * (Real.exp ((2 * a * t) * -n) / (2 * a * t))
          = (Real.exp K * Real.exp ((2 * a * t) * -n)) * (1 / (2 * a * t)) from by ring,
      hexp]
  linarith [hmono1, hmono2, hval.ge, hval.le]

/-- **Tail-value monotonicity**: the one-sided closed form
`exp(c²/4a − a·x²)·(1/(2ax))` is decreasing in `x` for `x > 0` — both factors
(the Gaussian suppression and the reciprocal) decrease as `x` grows. Used to
replace the two different radii `s, t` (right/left tails) by their common
lower bound `s₀ = n − |c|/(2a)`, giving ONE closed form for the whole
two-sided tail. -/
private lemma gaussDrift_tail_value_mono (a c s₀ x : ℝ) (ha : 0 < a) (hs₀ : 0 < s₀)
    (hle : s₀ ≤ x) :
    Real.exp (c ^ 2 / (4 * a) - a * x ^ 2) * (1 / (2 * a * x))
      ≤ Real.exp (c ^ 2 / (4 * a) - a * s₀ ^ 2) * (1 / (2 * a * s₀)) := by
  have hxpos : 0 < x := lt_of_lt_of_le hs₀ hle
  have h1 : Real.exp (c ^ 2 / (4 * a) - a * x ^ 2) ≤ Real.exp (c ^ 2 / (4 * a) - a * s₀ ^ 2) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul hle hle hs₀.le hxpos.le]
  have h2 : (1:ℝ) / (2 * a * x) ≤ 1 / (2 * a * s₀) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have h1nn : 0 ≤ Real.exp (c ^ 2 / (4 * a) - a * x ^ 2) := (Real.exp_pos _).le
  have h2nn : 0 ≤ (1:ℝ) / (2 * a * s₀) := by positivity
  calc Real.exp (c ^ 2 / (4 * a) - a * x ^ 2) * (1 / (2 * a * x))
      ≤ Real.exp (c ^ 2 / (4 * a) - a * x ^ 2) * (1 / (2 * a * s₀)) :=
        mul_le_mul_of_nonneg_left h2 h1nn
    _ ≤ Real.exp (c ^ 2 / (4 * a) - a * s₀ ^ 2) * (1 / (2 * a * s₀)) :=
        mul_le_mul_of_nonneg_right h1 h2nn

/-- **Stage T1, closed: the drift-tail estimate.** The two-sided tail of the
drift-tilted Gaussian `e^{-aw²+cw}` beyond radius `n` is bounded by an
EXPLICIT closed form in the drift-corrected radius `n − |c|/(2a)` — the
quantitative replacement for `gaussTail_tendsto_zero`'s qualitative limit.
`n − |c|/(2a) > 0` (`hn`) matches the map's `n₀(a) = |σ|/(2a) + √(K/a)`
recipe: the cutoff must clear the drift center `c/(2a)` with room `√(K/a)` to
spare (T-trap 1). -/
private theorem gaussTail_drift_bound (a c n : ℝ) (ha : 0 < a) (hn : |c| / (2 * a) < n) :
    ∫ w in {w : ℝ | n < |w|}, Real.exp (-a * w ^ 2) * Real.exp (c * w)
      ≤ (1 / (a * (n - |c| / (2 * a)))) * Real.exp (c ^ 2 / (4 * a))
          * Real.exp (-a * (n - |c| / (2 * a)) ^ 2) := by
  set s₀ : ℝ := n - |c| / (2 * a) with hs₀def
  have hs₀pos : 0 < s₀ := by rw [hs₀def]; linarith [hn]
  set s : ℝ := n - c / (2 * a) with hsdef
  set t : ℝ := n + c / (2 * a) with htdef
  have hspos0 : s₀ ≤ s := by
    have heq : s - s₀ = (|c| - c) / (2 * a) := by rw [hsdef, hs₀def]; ring
    have hnn : 0 ≤ (|c| - c) / (2 * a) := div_nonneg (by linarith [le_abs_self c]) (by positivity)
    linarith [heq, hnn]
  have htpos0 : s₀ ≤ t := by
    have heq : t - s₀ = (|c| + c) / (2 * a) := by rw [htdef, hs₀def]; ring
    have hnn : 0 ≤ (|c| + c) / (2 * a) := div_nonneg (by linarith [neg_abs_le c]) (by positivity)
    linarith [heq, hnn]
  have hspos : 0 < s := lt_of_lt_of_le hs₀pos hspos0
  have htpos : 0 < t := lt_of_lt_of_le hs₀pos htpos0
  have hn0 : (0:ℝ) < n := by
    have h2a : (0:ℝ) ≤ |c| / (2 * a) := by positivity
    linarith [hn, h2a]
  have hset : {w : ℝ | n < |w|} = Set.Ioi n ∪ Set.Iio (-n) := by
    ext w
    simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio]
    constructor
    · intro h
      rcases le_total 0 w with hw | hw
      · left; rwa [abs_of_nonneg hw] at h
      · right; rw [abs_of_nonpos hw] at h; linarith
    · rintro (h | h)
      · exact lt_of_lt_of_le h (le_abs_self w)
      · exact lt_of_lt_of_le (by linarith : n < -w) (neg_le_abs w)
  have hdisj : Disjoint (Set.Ioi n) (Set.Iio (-n)) := by
    rw [Set.disjoint_left]
    intro w hw1 hw2
    simp only [Set.mem_Ioi] at hw1
    simp only [Set.mem_Iio] at hw2
    linarith [hn0]
  have hfR : IntegrableOn (fun w : ℝ => Real.exp (-a * w ^ 2) * Real.exp (c * w)) (Set.Ioi n) :=
    (integrable_gaussTail a ha c).integrableOn
  have hfL : IntegrableOn (fun w : ℝ => Real.exp (-a * w ^ 2) * Real.exp (c * w)) (Set.Iio (-n)) :=
    (integrable_gaussTail a ha c).integrableOn
  have hsplit : ∫ w in {w : ℝ | n < |w|}, Real.exp (-a * w ^ 2) * Real.exp (c * w)
      = (∫ w in Set.Ioi n, Real.exp (-a * w ^ 2) * Real.exp (c * w))
        + ∫ w in Set.Iio (-n), Real.exp (-a * w ^ 2) * Real.exp (c * w) := by
    rw [hset]; exact setIntegral_union hdisj measurableSet_Iio hfR hfL
  have hR := gaussDrift_tail_Ioi_le a c n s ha hsdef hspos
  have hL := gaussDrift_tail_Iio_le a c n t ha htdef htpos
  have hRmono := gaussDrift_tail_value_mono a c s₀ s ha hs₀pos hspos0
  have hLmono := gaussDrift_tail_value_mono a c s₀ t ha hs₀pos htpos0
  have hexp2 : Real.exp (c ^ 2 / (4 * a)) * Real.exp (-a * s₀ ^ 2)
      = Real.exp (c ^ 2 / (4 * a) - a * s₀ ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have heq2 : 2 * (Real.exp (c ^ 2 / (4 * a) - a * s₀ ^ 2) * (1 / (2 * a * s₀)))
      = (1 / (a * s₀)) * Real.exp (c ^ 2 / (4 * a)) * Real.exp (-a * s₀ ^ 2) := by
    rw [show (1 / (a * s₀)) * Real.exp (c ^ 2 / (4 * a)) * Real.exp (-a * s₀ ^ 2)
          = (1 / (a * s₀)) * (Real.exp (c ^ 2 / (4 * a)) * Real.exp (-a * s₀ ^ 2)) from by ring,
      hexp2]
    ring_nf
  calc ∫ w in {w : ℝ | n < |w|}, Real.exp (-a * w ^ 2) * Real.exp (c * w)
      = (∫ w in Set.Ioi n, Real.exp (-a * w ^ 2) * Real.exp (c * w))
        + ∫ w in Set.Iio (-n), Real.exp (-a * w ^ 2) * Real.exp (c * w) := hsplit
    _ ≤ Real.exp (c ^ 2 / (4 * a) - a * s ^ 2) * (1 / (2 * a * s))
        + Real.exp (c ^ 2 / (4 * a) - a * t ^ 2) * (1 / (2 * a * t)) := add_le_add hR hL
    _ ≤ Real.exp (c ^ 2 / (4 * a) - a * s₀ ^ 2) * (1 / (2 * a * s₀))
        + Real.exp (c ^ 2 / (4 * a) - a * s₀ ^ 2) * (1 / (2 * a * s₀)) := add_le_add hRmono hLmono
    _ = 2 * (Real.exp (c ^ 2 / (4 * a) - a * s₀ ^ 2) * (1 / (2 * a * s₀))) := by ring
    _ = (1 / (a * s₀)) * Real.exp (c ^ 2 / (4 * a)) * Real.exp (-a * s₀ ^ 2) := heq2

/-- Every genuine zero of ξ has divisor (multiplicity) at least 1 — ξ is entire and
not identically zero (`ξ(0) = ½`, `Xi.xi_zero`), so its analytic order at a zero is a
finite, positive natural number. Adapts `Hadamard.card_le_of_zeros_in_ball`'s inline
argument (there run on a bounded ball's divisor) to the whole-plane `xiDivisor`. -/
private theorem xiDivisor_pos_of_zero {z : ℂ} (hz : xi z = 0) : 0 < xiDivisor z := by
  have hA : AnalyticAt ℂ xi z := xi_differentiable.analyticAt z
  have hne_top : analyticOrderAt xi z ≠ ⊤ := by
    intro htop
    have hev : xi =ᶠ[nhds z] 0 := analyticOrderAt_eq_top.mp htop
    have hall : Set.EqOn xi 0 Set.univ :=
      AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (fun w _ => xi_differentiable.analyticAt w) isPreconnected_univ
        (Set.mem_univ z) hev
    have h0 := hall (Set.mem_univ (0 : ℂ))
    rw [xi_zero] at h0
    norm_num at h0
  have hne_zero : analyticOrderAt xi z ≠ 0 := analyticOrderAt_ne_zero.mpr ⟨hA, hz⟩
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hne_top
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | h1
    · exact absurd (by rw [← hn, h0]; rfl) hne_zero
    · exact h1
  have hmero : MeromorphicOn xi (Set.univ : Set ℂ) :=
    fun w _ => (xi_differentiable.analyticAt w).meromorphicAt
  have hxiDz : xiDivisor z = (n : ℤ) := by
    unfold xiDivisor
    rw [MeromorphicOn.divisor_apply hmero (Set.mem_univ z), hA.meromorphicOrderAt_eq, ← hn]
    rfl
  rw [hxiDz]
  exact_mod_cast hn1

end RH.Thesis

end

section

namespace RH.Thesis.Xi

open Complex MeasureTheory Set

/-- **Real-base cpow conjugates by negating the exponent's imaginary part alone**: for a
nonnegative real `r`, `conj (r^w) = r^(conj w)`. The branch-cut hypothesis of
`Complex.cpow_conj` (`arg ≠ π`) is automatic for a nonnegative real base
(`Complex.arg_ofReal_of_nonneg` gives `arg = 0 ≠ π`). Used twice below: for the Mellin
variable `t > 0` and for the constant `π`. -/
private theorem ofReal_cpow_conj {r : ℝ} (hr : 0 ≤ r) (w : ℂ) :
    starRingEnd ℂ ((r : ℂ) ^ w) = (r : ℂ) ^ (starRingEnd ℂ w) := by
  have harg : (r : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hr]; exact Real.pi_pos.ne
  have h := Complex.cpow_conj (r : ℂ) w harg
  rw [Complex.conj_ofReal] at h
  exact h.symm

/-- **Mellin transform of a pointwise-real integrand commutes with conjugation.**
Unconditional: `MeasureTheory.integral_conj` is unconditional (a non-integrable Bochner
integral is junk-0, and `conj 0 = 0`), and the `t^(s-1)` factor conjugates termwise via
`ofReal_cpow_conj` since `t ∈ Ioi 0` has nonnegative real part. This is the Route-B
engine: no analytic continuation is used anywhere, since `mellin f` (unlike a Dirichlet
series) is already defined at every `s`. -/
private theorem mellin_conj_of_real {f : ℝ → ℂ} (hf : ∀ t : ℝ, 0 < t → starRingEnd ℂ (f t) = f t)
    (s : ℂ) : starRingEnd ℂ (mellin f s) = mellin f (starRingEnd ℂ s) := by
  unfold mellin
  rw [← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [Set.mem_Ioi] at ht
  have hcp : starRingEnd ℂ ((t : ℂ) ^ (s - 1)) = (t : ℂ) ^ (starRingEnd ℂ s - 1) := by
    rw [ofReal_cpow_conj ht.le, map_sub, map_one]
  simp only [smul_eq_mul, map_mul, hf t ht, hcp]

/-- **Λ₀ is conjugate-symmetric on the nose** — `completedRiemannZeta₀ (conj s)
= conj (completedRiemannZeta₀ s)` for EVERY `s`, no exceptional points. Definition-chase:
`completedRiemannZeta₀ w = mellin P.f_modif (w/2) / 2` where `P = hurwitzEvenFEPair 0`
(`completedRiemannZeta₀ = completedHurwitzZetaEven₀ 0`, itself `(hurwitzEvenFEPair
0).Λ₀ (·/2) / 2`, `Λ₀ := mellin f_modif` — all `rfl`-transparent, matching the local
unfolding already used in `Xi.completedRiemannZeta₀_growth_on_strip`); `P.f_modif` is
built from `P.f = ofReal ∘ evenKernel 0`, `P.f₀ = if (0:UnitAddCircle) = 0 then 1 else 0
= 1`, `P.ε = 1`, `P.g₀ = 1` — an indicator-glued combination of real casts, hence
pointwise fixed by `conj`. -/
private theorem completedRiemannZeta₀_conj (s : ℂ) :
    completedRiemannZeta₀ (starRingEnd ℂ s) = starRingEnd ℂ (completedRiemannZeta₀ s) := by
  set P : WeakFEPair ℂ := HurwitzZeta.hurwitzEvenFEPair (0 : UnitAddCircle) with hPdef
  have hPf : ∀ t : ℝ, P.f t = (HurwitzZeta.evenKernel (0 : UnitAddCircle) t : ℂ) := by
    intro t; rw [hPdef]; rfl
  have hPf0 : P.f₀ = (1 : ℂ) := by rw [hPdef]; exact if_pos rfl
  have hPg0 : P.g₀ = (1 : ℂ) := by rw [hPdef]; rfl
  have hPeps : P.ε = (1 : ℂ) := by rw [hPdef]; rfl
  have hreal : ∀ t : ℝ, starRingEnd ℂ (P.f_modif t) = P.f_modif t := by
    intro t
    unfold WeakFEPair.f_modif
    simp only [Pi.add_apply, map_add, Set.indicator_apply, apply_ite (starRingEnd ℂ), map_zero]
    split_ifs with h1 h2 <;>
      simp [hPf, hPf0, hPeps, hPg0, smul_eq_mul, Complex.conj_ofReal]
  have hval : ∀ w : ℂ, completedRiemannZeta₀ w = mellin P.f_modif (w / 2) / 2 := by
    intro w; rw [hPdef]; rfl
  have hmc := mellin_conj_of_real (fun t (_ : 0 < t) => hreal t) (s / 2)
  have hs2 : starRingEnd ℂ (s / 2) = starRingEnd ℂ s / 2 := by
    rw [map_div₀, map_ofNat]
  rw [hval, hval, map_div₀, ← hs2, ← hmc, map_ofNat]

/-- **ξ is conjugate-symmetric — the mirror-band brick, promoted to ξ.** Direct from
`xi`'s own definition (`s(s−1)/2 · Λ₀(s) + ½`, `Xi.xi` line 38) and
`completedRiemannZeta₀_conj`: every factor is either a ring-hom-transparent polynomial in
`s` or `completedRiemannZeta₀ s`, and `½` is real. No case split on `s = 0, 1` is needed
(unlike `xi_eq_completed`) because `completedRiemannZeta₀_conj` already holds
everywhere. -/
private theorem xi_conj (s : ℂ) : xi (starRingEnd ℂ s) = starRingEnd ℂ (xi s) := by
  unfold xi
  simp only [map_add, map_mul, map_div₀, map_sub, map_one, map_ofNat, completedRiemannZeta₀_conj]

/-- **Every zero of ξ has a conjugate zero** — the mirror-band's raison d'être: if `ρ` is
a nontrivial zero, so is `conj ρ`. One line from `xi_conj`. -/
private theorem xi_zero_conj {ρ : ℂ} (h : xi ρ = 0) : xi (starRingEnd ℂ ρ) = 0 := by
  rw [xi_conj, h, map_zero]

end RH.Thesis.Xi

end

section

namespace RH.Thesis

open Filter Topology Finset

/-- **The paired eta series**: `Σ_k ((2k+1)^{-s} − (2k+2)^{-s})`. Absolutely convergent on
`{Re s > 0}`, equal to `(1 − 2^{1−s})·ζ(s)` there (proved on `Re s > 1` directly, extended by
the identity theorem). -/
private noncomputable def pairedEta (s : ℂ) : ℂ :=
  ∑' k : ℕ, ((2 * (k : ℂ) + 1) ^ (-s) - (2 * (k : ℂ) + 2) ^ (-s))

/-- **The bracket bound** (the single estimate both summability results stand on): for
`Re s ≥ 0`, `‖(2k+1)^{-s} − (2k+2)^{-s}‖ ≤ ‖s‖·(k+1)^{-Re s − 1}`. Proof: the mean value
inequality (`norm_image_sub_le_of_norm_deriv_le_segment'`) for `t ↦ exp(−s·t)` on the segment
`[log(2k+1), log(2k+2)]`, whose derivative has norm `‖s‖·e^{−Re s·t} ≤ ‖s‖·(2k+1)^{−Re s}`,
and the segment has length `log((2k+2)/(2k+1)) ≤ 1/(2k+1)` (`Real.log_le_sub_one_of_pos`). -/
private lemma paired_term_norm_le (k : ℕ) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖(2 * (k : ℂ) + 1) ^ (-s) - (2 * (k : ℂ) + 2) ^ (-s)‖
      ≤ ‖s‖ * ((k : ℝ) + 1) ^ (-s.re - 1) := by
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have ha0 : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
  have hb0 : (0 : ℝ) < 2 * (k : ℝ) + 2 := by positivity
  have hab : (2 * (k : ℝ) + 1 : ℝ) ≤ 2 * (k : ℝ) + 2 := by linarith
  have hLab : Real.log (2 * (k : ℝ) + 1) ≤ Real.log (2 * (k : ℝ) + 2) :=
    Real.log_le_log ha0 hab
  -- the two cpow's as values of `t ↦ exp (−s·t)` at the logs of the bases
  have hcast_a : (2 * (k : ℂ) + 1) = ((2 * (k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
  have hcast_b : (2 * (k : ℂ) + 2) = ((2 * (k : ℝ) + 2 : ℝ) : ℂ) := by push_cast; ring
  have hexp_a : (2 * (k : ℂ) + 1) ^ (-s)
      = Complex.exp (-s * (Real.log (2 * (k : ℝ) + 1) : ℂ)) := by
    rw [hcast_a, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha0.ne') (-s),
      ← Complex.ofReal_log ha0.le, mul_comm]
  have hexp_b : (2 * (k : ℂ) + 2) ^ (-s)
      = Complex.exp (-s * (Real.log (2 * (k : ℝ) + 2) : ℂ)) := by
    rw [hcast_b, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hb0.ne') (-s),
      ← Complex.ofReal_log hb0.le, mul_comm]
  -- derivative of the interpolating path (restriction of an entire function to ℝ)
  have hderiv : ∀ t : ℝ, HasDerivAt (fun u : ℝ => Complex.exp (-s * u))
      (Complex.exp (-s * t) * (-s)) t := by
    intro t
    have hC : HasDerivAt (fun w : ℂ => Complex.exp (-s * w))
        (Complex.exp (-s * (t : ℂ)) * (-s)) (t : ℂ) := by
      simpa using ((hasDerivAt_id ((t : ℝ) : ℂ)).const_mul (-s)).cexp
    exact hC.comp_ofReal
  -- derivative bound on the segment
  have hbound : ∀ t ∈ Set.Ico (Real.log (2 * (k : ℝ) + 1)) (Real.log (2 * (k : ℝ) + 2)),
      ‖Complex.exp (-s * t) * (-s)‖ ≤ (2 * (k : ℝ) + 1) ^ (-s.re) * ‖s‖ := by
    intro t ht
    rw [norm_mul, norm_neg, Complex.norm_exp]
    have hre : (-s * (t : ℂ)).re = -(s.re * t) := by
      simp [Complex.mul_re]
    rw [hre]
    have hexp_le : Real.exp (-(s.re * t)) ≤ (2 * (k : ℝ) + 1) ^ (-s.re) := by
      rw [Real.rpow_def_of_pos ha0]
      apply Real.exp_le_exp.mpr
      nlinarith [ht.1, hs]
    exact mul_le_mul_of_nonneg_right hexp_le (norm_nonneg s)
  -- mean value inequality on the segment
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun u : ℝ => Complex.exp (-s * u))
    (f' := fun u : ℝ => Complex.exp (-s * u) * (-s))
    (a := Real.log (2 * (k : ℝ) + 1)) (b := Real.log (2 * (k : ℝ) + 2))
    (C := (2 * (k : ℝ) + 1) ^ (-s.re) * ‖s‖)
    (fun t _ => (hderiv t).hasDerivWithinAt) hbound
    (Real.log (2 * (k : ℝ) + 2)) (Set.right_mem_Icc.mpr hLab)
  -- the segment is short: `log(b/a) ≤ b/a − 1 = 1/a`
  have hlog : Real.log (2 * (k : ℝ) + 2) - Real.log (2 * (k : ℝ) + 1)
      ≤ 1 / (2 * (k : ℝ) + 1) := by
    rw [← Real.log_div hb0.ne' ha0.ne']
    have h2 : (2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 1) - 1 = 1 / (2 * (k : ℝ) + 1) := by
      field_simp
      ring
    calc Real.log ((2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 1))
        ≤ (2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 1) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
      _ = 1 / (2 * (k : ℝ) + 1) := h2
  have hchain : ‖(2 * (k : ℂ) + 1) ^ (-s) - (2 * (k : ℂ) + 2) ^ (-s)‖
      ≤ ((2 * (k : ℝ) + 1) ^ (-s.re) * ‖s‖) * (1 / (2 * (k : ℝ) + 1)) := by
    rw [hexp_a, hexp_b, norm_sub_rev]
    exact le_trans hmvt (mul_le_mul_of_nonneg_left hlog (by positivity))
  -- pass to the `(k+1)`-majorant: base-antitone rpow + antitone reciprocal
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hka : (k : ℝ) + 1 ≤ 2 * (k : ℝ) + 1 := by linarith
  have hf1 : (2 * (k : ℝ) + 1) ^ (-s.re) ≤ ((k : ℝ) + 1) ^ (-s.re) :=
    Real.rpow_le_rpow_of_nonpos hk1 hka (neg_nonpos.mpr hs)
  have hf2 : 1 / (2 * (k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
    one_div_le_one_div_of_le hk1 hka
  calc ‖(2 * (k : ℂ) + 1) ^ (-s) - (2 * (k : ℂ) + 2) ^ (-s)‖
      ≤ ((2 * (k : ℝ) + 1) ^ (-s.re) * ‖s‖) * (1 / (2 * (k : ℝ) + 1)) := hchain
    _ ≤ (((k : ℝ) + 1) ^ (-s.re) * ‖s‖) * (1 / ((k : ℝ) + 1)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hf1 (norm_nonneg s)) hf2
          (by positivity) (by positivity)
    _ = ‖s‖ * (((k : ℝ) + 1) ^ (-s.re) * ((k : ℝ) + 1) ^ (-1 : ℝ)) := by
        rw [Real.rpow_neg_one, one_div]; ring
    _ = ‖s‖ * ((k : ℝ) + 1) ^ (-s.re - 1) := by
        rw [← Real.rpow_add hk1]
        congr 1

/-- The summable majorant `k ↦ (k+1)^{−c−1}` for `c > 0` (shifted `p`-series, `p = c+1 > 1`). -/
private lemma summable_paired_majorant {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℕ => ((k : ℝ) + 1) ^ (-c - 1)) := by
  have h1 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (c + 1)) :=
    Real.summable_one_div_nat_rpow.mpr (by linarith)
  have h2 : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ (c + 1)) :=
    (summable_nat_add_iff 1).mpr h1
  refine h2.congr fun k => ?_
  push_cast
  rw [show (-c - 1 : ℝ) = -(c + 1) by ring,
    Real.rpow_neg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1), one_div]

/-- Cast bridge: the real bracket coincides with the complex bracket at real `σ`. -/
private lemma paired_term_cast (σ : ℝ) (k : ℕ) :
    (((2 * (k : ℝ) + 1) ^ (-σ) - (2 * (k : ℝ) + 2) ^ (-σ) : ℝ) : ℂ)
      = (2 * (k : ℂ) + 1) ^ (-(σ : ℂ)) - (2 * (k : ℂ) + 2) ^ (-(σ : ℂ)) := by
  have h1 : (0 : ℝ) ≤ 2 * (k : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) ≤ 2 * (k : ℝ) + 2 := by positivity
  rw [Complex.ofReal_sub, Complex.ofReal_cpow h1, Complex.ofReal_cpow h2]
  push_cast
  ring_nf

/-- **Stage 1a — strict bracket positivity** at real `σ > 0`: `t ↦ t^{−σ}` is strictly
decreasing on `(0,∞)`, so each paired difference is strictly positive. -/
private lemma real_paired_pos {σ : ℝ} (hσ : 0 < σ) (k : ℕ) :
    0 < (2 * (k : ℝ) + 1) ^ (-σ) - (2 * (k : ℝ) + 2) ^ (-σ) := by
  have h1 : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < 2 * (k : ℝ) + 2 := by positivity
  have h3 : (2 * (k : ℝ) + 2) ^ (-σ) < (2 * (k : ℝ) + 1) ^ (-σ) := by
    rw [Real.rpow_neg h1.le, Real.rpow_neg h2.le]
    exact (inv_lt_inv₀ (Real.rpow_pos_of_pos h2 σ) (Real.rpow_pos_of_pos h1 σ)).mpr
      (Real.rpow_lt_rpow h1.le (by linarith) hσ)
  linarith

/-- The real bracket obeys the same majorant (via the cast bridge and the norm bound). -/
private lemma real_paired_le_majorant {σ : ℝ} (hσ : 0 < σ) (k : ℕ) :
    (2 * (k : ℝ) + 1) ^ (-σ) - (2 * (k : ℝ) + 2) ^ (-σ)
      ≤ σ * ((k : ℝ) + 1) ^ (-σ - 1) := by
  have h := paired_term_norm_le (s := (σ : ℂ)) k (by simpa using hσ.le)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hσ] at h
  simp only [Complex.ofReal_re] at h
  calc (2 * (k : ℝ) + 1) ^ (-σ) - (2 * (k : ℝ) + 2) ^ (-σ)
      ≤ |(2 * (k : ℝ) + 1) ^ (-σ) - (2 * (k : ℝ) + 2) ^ (-σ)| := le_abs_self _
    _ = ‖(((2 * (k : ℝ) + 1) ^ (-σ) - (2 * (k : ℝ) + 2) ^ (-σ) : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
    _ = ‖(2 * (k : ℂ) + 1) ^ (-(σ : ℂ)) - (2 * (k : ℂ) + 2) ^ (-(σ : ℂ))‖ := by
        rw [paired_term_cast]
    _ ≤ σ * ((k : ℝ) + 1) ^ (-σ - 1) := h

/-- The real paired series is summable for `σ > 0`. -/
private lemma real_paired_summable {σ : ℝ} (hσ : 0 < σ) :
    Summable (fun k : ℕ => (2 * (k : ℝ) + 1) ^ (-σ) - (2 * (k : ℝ) + 2) ^ (-σ)) :=
  Summable.of_nonneg_of_le (fun k => (real_paired_pos hσ k).le)
    (fun k => real_paired_le_majorant hσ k) ((summable_paired_majorant hσ).mul_left σ)

/-- **Stage 1 — positivity of the real paired sum** for `σ > 0`. -/
private lemma real_paired_tsum_pos {σ : ℝ} (hσ : 0 < σ) :
    0 < ∑' k : ℕ, ((2 * (k : ℝ) + 1) ^ (-σ) - (2 * (k : ℝ) + 2) ^ (-σ)) :=
  (real_paired_summable hσ).tsum_pos (fun k => (real_paired_pos hσ k).le) 0
    (real_paired_pos hσ 0)

/-- At real `σ`, `pairedEta σ` is the cast of the real paired sum. -/
private lemma pairedEta_ofReal (σ : ℝ) :
    pairedEta (σ : ℂ)
      = ((∑' k : ℕ, ((2 * (k : ℝ) + 1) ^ (-σ) - (2 * (k : ℝ) + 2) ^ (-σ)) : ℝ) : ℂ) := by
  unfold pairedEta
  rw [Complex.ofReal_tsum]
  exact tsum_congr fun k => (paired_term_cast σ k).symm

/-- **Stage 2 — holomorphy** of `pairedEta` on `{Re s > 0}`: Weierstrass M-test on the open
slab `{Re s > Re s₀/2} ∩ ball 0 (‖s₀‖+1)` with majorant `(‖s₀‖+1)·(k+1)^{−Re s₀/2 − 1}`, then
the locally-uniform-limit theorem (`TendstoLocallyUniformlyOn.differentiableOn`) — the
`Hadamard.xiProduct_differentiable` pattern with sums in place of products. -/
private lemma pairedEta_differentiableAt {s₀ : ℂ} (hs₀ : 0 < s₀.re) :
    DifferentiableAt ℂ pairedEta s₀ := by
  have hε : 0 < s₀.re / 2 := half_pos hs₀
  have hVopen : IsOpen ({s : ℂ | s₀.re / 2 < s.re} ∩ Metric.ball 0 (‖s₀‖ + 1)) :=
    (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
  have hs₀V : s₀ ∈ {s : ℂ | s₀.re / 2 < s.re} ∩ Metric.ball 0 (‖s₀‖ + 1) :=
    ⟨half_lt_self hs₀, by simp [Metric.mem_ball, dist_zero_right]⟩
  have hu : Summable (fun k : ℕ => (‖s₀‖ + 1) * ((k : ℝ) + 1) ^ (-(s₀.re / 2) - 1)) :=
    (summable_paired_majorant hε).mul_left _
  have hfu : ∀ (k : ℕ), ∀ s ∈ {s : ℂ | s₀.re / 2 < s.re} ∩ Metric.ball 0 (‖s₀‖ + 1),
      ‖(2 * (k : ℂ) + 1) ^ (-s) - (2 * (k : ℂ) + 2) ^ (-s)‖
        ≤ (‖s₀‖ + 1) * ((k : ℝ) + 1) ^ (-(s₀.re / 2) - 1) := by
    intro k s hs
    have h1 : s₀.re / 2 < s.re := hs.1
    have h2 : ‖s‖ < ‖s₀‖ + 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using hs.2
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    calc ‖(2 * (k : ℂ) + 1) ^ (-s) - (2 * (k : ℂ) + 2) ^ (-s)‖
        ≤ ‖s‖ * ((k : ℝ) + 1) ^ (-s.re - 1) := paired_term_norm_le k (by linarith)
      _ ≤ (‖s₀‖ + 1) * ((k : ℝ) + 1) ^ (-(s₀.re / 2) - 1) := by
          apply mul_le_mul h2.le
            (Real.rpow_le_rpow_of_exponent_le hk1 (by linarith))
            (by positivity) (by positivity)
  have htu := tendstoUniformlyOn_tsum_nat hu hfu
  have hdiff : DifferentiableOn ℂ
      (fun s : ℂ => ∑' k : ℕ, ((2 * (k : ℂ) + 1) ^ (-s) - (2 * (k : ℂ) + 2) ^ (-s)))
      ({s : ℂ | s₀.re / 2 < s.re} ∩ Metric.ball 0 (‖s₀‖ + 1)) := by
    refine htu.tendstoLocallyUniformlyOn.differentiableOn
      (Filter.Eventually.of_forall fun N => ?_) hVopen
    refine (Differentiable.fun_sum fun k _ => ?_).differentiableOn
    have hb1 : (2 * (k : ℂ) + 1) ≠ 0 := by
      have h0 : (2 * k + 1 : ℕ) ≠ 0 := by omega
      have h := Nat.cast_ne_zero (R := ℂ) |>.mpr h0
      push_cast at h
      exact h
    have hb2 : (2 * (k : ℂ) + 2) ≠ 0 := by
      have h0 : (2 * k + 2 : ℕ) ≠ 0 := by omega
      have h := Nat.cast_ne_zero (R := ℂ) |>.mpr h0
      push_cast at h
      exact h
    exact (differentiable_id.neg.const_cpow (Or.inl hb1)).sub
      (differentiable_id.neg.const_cpow (Or.inl hb2))
  exact hdiff.differentiableAt (hVopen.mem_nhds hs₀V)

/-- The shifted zeta series `Σ (n+1)^{-s}` is summable for `Re s > 1`. -/
private lemma summable_shifted_zeta {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ => ((n : ℂ) + 1) ^ (-s)) := by
  have h0 : Summable (fun n : ℕ => 1 / (n : ℂ) ^ s) := Complex.summable_one_div_nat_cpow.mpr hs
  have h1 : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℂ) ^ s) :=
    (summable_nat_add_iff 1).mpr h0
  refine h1.congr fun n => ?_
  push_cast
  rw [Complex.cpow_neg, one_div]

/-- `ζ(s)` as the shifted series in `cpow_neg` form, `Re s > 1`. -/
private lemma zeta_eq_tsum_shifted {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = ∑' n : ℕ, ((n : ℂ) + 1) ^ (-s) := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  exact tsum_congr fun n => by rw [Complex.cpow_neg, one_div]

/-- **Stage 3 — the identity on `{Re s > 1}`**: `pairedEta s = (1 − 2^{1−s})·ζ(s)`, by the
even/odd split of the absolutely convergent zeta series (`tsum_even_add_odd`) and the factor
`(2m)^{-s} = 2^{-s}·m^{-s}` (`Complex.mul_cpow_ofReal_nonneg`). -/
private lemma pairedEta_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    pairedEta s = (1 - 2 ^ ((1 : ℂ) - s)) * riemannZeta s := by
  have hsum := summable_shifted_zeta hs
  have hinj2 : Function.Injective (fun k : ℕ => 2 * k) := fun a b h => by
    have h' : 2 * a = 2 * b := h
    omega
  have hinj2' : Function.Injective (fun k : ℕ => 2 * k + 1) := fun a b h => by
    have h' : 2 * a + 1 = 2 * b + 1 := h
    omega
  have he : Summable (fun k : ℕ => (((2 * k : ℕ) : ℂ) + 1) ^ (-s)) :=
    hsum.comp_injective hinj2
  have ho : Summable (fun k : ℕ => (((2 * k + 1 : ℕ) : ℂ) + 1) ^ (-s)) :=
    hsum.comp_injective hinj2'
  have e1 : ∀ k : ℕ, (((2 * k : ℕ) : ℂ) + 1) = 2 * (k : ℂ) + 1 := fun k => by push_cast; ring
  have e2 : ∀ k : ℕ, (((2 * k + 1 : ℕ) : ℂ) + 1) = 2 * (k : ℂ) + 2 := fun k => by
    push_cast; ring
  have hsplit : (∑' k : ℕ, (((2 * k : ℕ) : ℂ) + 1) ^ (-s))
      + (∑' k : ℕ, (((2 * k + 1 : ℕ) : ℂ) + 1) ^ (-s))
      = ∑' n : ℕ, ((n : ℂ) + 1) ^ (-s) :=
    tsum_even_add_odd (f := fun n : ℕ => ((n : ℂ) + 1) ^ (-s)) he ho
  -- the odd half is `2^{-s}·ζ(s)`
  have hodd_val : (∑' k : ℕ, (((2 * k + 1 : ℕ) : ℂ) + 1) ^ (-s))
      = 2 ^ (-s) * riemannZeta s := by
    have e3 : ∀ k : ℕ, (((2 * k + 1 : ℕ) : ℂ) + 1) ^ (-s)
        = 2 ^ (-s) * ((k : ℂ) + 1) ^ (-s) := by
      intro k
      have hmul : (((2 * k + 1 : ℕ) : ℂ) + 1) = ((2 : ℝ) : ℂ) * (((k : ℝ) + 1 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hmul, Complex.mul_cpow_ofReal_nonneg (by norm_num) (by positivity)]
      norm_cast
    calc (∑' k : ℕ, (((2 * k + 1 : ℕ) : ℂ) + 1) ^ (-s))
        = ∑' k : ℕ, 2 ^ (-s) * ((k : ℂ) + 1) ^ (-s) := tsum_congr e3
      _ = 2 ^ (-s) * ∑' k : ℕ, ((k : ℂ) + 1) ^ (-s) := tsum_mul_left
      _ = 2 ^ (-s) * riemannZeta s := by rw [← zeta_eq_tsum_shifted hs]
  -- hence the even half is `ζ(s) − 2^{-s}·ζ(s)`
  have heven_val : (∑' k : ℕ, (((2 * k : ℕ) : ℂ) + 1) ^ (-s))
      = riemannZeta s - 2 ^ (-s) * riemannZeta s := by
    have h := hsplit
    rw [hodd_val, ← zeta_eq_tsum_shifted hs] at h
    exact eq_sub_of_add_eq h
  unfold pairedEta
  calc (∑' k : ℕ, ((2 * (k : ℂ) + 1) ^ (-s) - (2 * (k : ℂ) + 2) ^ (-s)))
      = ∑' k : ℕ, ((((2 * k : ℕ) : ℂ) + 1) ^ (-s) - (((2 * k + 1 : ℕ) : ℂ) + 1) ^ (-s)) :=
        tsum_congr fun k => by rw [e1 k, e2 k]
    _ = (∑' k : ℕ, (((2 * k : ℕ) : ℂ) + 1) ^ (-s))
        - (∑' k : ℕ, (((2 * k + 1 : ℕ) : ℂ) + 1) ^ (-s)) := Summable.tsum_sub he ho
    _ = (riemannZeta s - 2 ^ (-s) * riemannZeta s) - 2 ^ (-s) * riemannZeta s := by
        rw [heven_val, hodd_val]
    _ = (1 - 2 ^ ((1 : ℂ) - s)) * riemannZeta s := by
        have h2 : (2 : ℂ) ^ ((1 : ℂ) - s) = 2 * 2 ^ (-s) := by
          rw [show (1 : ℂ) - s = 1 + (-s) by ring,
            Complex.cpow_add _ _ two_ne_zero, Complex.cpow_one]
        rw [h2]; ring

/-- **Stage 4 — the identity extended across `s = 1` to the real segment**: both sides are
analytic on the union of three overlapping convex open slabs
`{0 < Re < 1} ∪ {Re > 0, Im > 0} ∪ {Re > 1}` (which avoids `1` and is preconnected as a
chained union of convex sets), they agree near `2` by Stage 3, so the identity theorem
(`AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`) propagates the identity to `σ ∈ (0,1)`. -/
private lemma pairedEta_eq_mul_zeta_of_mem_Ioo {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    pairedEta (σ : ℂ) = (1 - 2 ^ ((1 : ℂ) - (σ : ℂ))) * riemannZeta (σ : ℂ) := by
  -- the three slabs
  have hAopen : IsOpen ({s : ℂ | 0 < s.re} ∩ {s : ℂ | s.re < 1}) :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hBopen : IsOpen ({s : ℂ | 0 < s.re} ∩ {s : ℂ | 0 < s.im}) :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  have hCopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hWopen : IsOpen (({s : ℂ | 0 < s.re} ∩ {s : ℂ | s.re < 1})
      ∪ ({s : ℂ | 0 < s.re} ∩ {s : ℂ | 0 < s.im}) ∪ {s : ℂ | 1 < s.re}) :=
    (hAopen.union hBopen).union hCopen
  -- membership facts
  have hWre : ∀ s ∈ (({s : ℂ | 0 < s.re} ∩ {s : ℂ | s.re < 1})
      ∪ ({s : ℂ | 0 < s.re} ∩ {s : ℂ | 0 < s.im}) ∪ {s : ℂ | 1 < s.re}), 0 < s.re := by
    rintro s ((⟨h, -⟩ | ⟨h, -⟩) | h)
    · exact h
    · exact h
    · have h1s : (1 : ℝ) < s.re := h
      linarith
  have hWne1 : ∀ s ∈ (({s : ℂ | 0 < s.re} ∩ {s : ℂ | s.re < 1})
      ∪ ({s : ℂ | 0 < s.re} ∩ {s : ℂ | 0 < s.im}) ∪ {s : ℂ | 1 < s.re}), s ≠ 1 := by
    rintro s ((⟨-, h⟩ | ⟨-, h⟩) | h) rfl <;> simp at h
  -- preconnected: chained union of convex slabs through `1/2 + I` and `2 + I`
  have hApc : IsPreconnected ({s : ℂ | 0 < s.re} ∩ {s : ℂ | s.re < 1}) :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)).isPreconnected
  have hBpc : IsPreconnected ({s : ℂ | 0 < s.re} ∩ {s : ℂ | 0 < s.im}) :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hCpc : IsPreconnected {s : ℂ | 1 < s.re} :=
    (convex_halfSpace_re_gt 1).isPreconnected
  have hx1A : ((1 / 2 : ℝ) : ℂ) + Complex.I ∈ {s : ℂ | 0 < s.re} ∩ {s : ℂ | s.re < 1} := by
    constructor <;> norm_num [Complex.add_re, Complex.ofReal_re, Complex.I_re]
  have hx1B : ((1 / 2 : ℝ) : ℂ) + Complex.I ∈ {s : ℂ | 0 < s.re} ∩ {s : ℂ | 0 < s.im} := by
    constructor
    · norm_num [Complex.add_re, Complex.ofReal_re, Complex.I_re]
    · norm_num [Complex.add_im, Complex.ofReal_im, Complex.I_im]
  have hx2B : (2 : ℂ) + Complex.I ∈ {s : ℂ | 0 < s.re} ∩ {s : ℂ | 0 < s.im} := by
    constructor
    · norm_num [Complex.add_re, Complex.I_re]
    · norm_num [Complex.add_im, Complex.I_im]
  have hx2C : (2 : ℂ) + Complex.I ∈ {s : ℂ | 1 < s.re} := by
    norm_num [Complex.add_re, Complex.I_re]
  have hABpc : IsPreconnected (({s : ℂ | 0 < s.re} ∩ {s : ℂ | s.re < 1})
      ∪ ({s : ℂ | 0 < s.re} ∩ {s : ℂ | 0 < s.im})) :=
    IsPreconnected.union _ hx1A hx1B hApc hBpc
  have hWpc : IsPreconnected (({s : ℂ | 0 < s.re} ∩ {s : ℂ | s.re < 1})
      ∪ ({s : ℂ | 0 < s.re} ∩ {s : ℂ | 0 < s.im}) ∪ {s : ℂ | 1 < s.re}) :=
    IsPreconnected.union _ (Or.inr hx2B) hx2C hABpc hCpc
  -- both sides analytic on the union
  have hfdiff : DifferentiableOn ℂ pairedEta (({s : ℂ | 0 < s.re} ∩ {s : ℂ | s.re < 1})
      ∪ ({s : ℂ | 0 < s.re} ∩ {s : ℂ | 0 < s.im}) ∪ {s : ℂ | 1 < s.re}) :=
    fun s hs => (pairedEta_differentiableAt (hWre s hs)).differentiableWithinAt
  have hfan : AnalyticOnNhd ℂ pairedEta (({s : ℂ | 0 < s.re} ∩ {s : ℂ | s.re < 1})
      ∪ ({s : ℂ | 0 < s.re} ∩ {s : ℂ | 0 < s.im}) ∪ {s : ℂ | 1 < s.re}) :=
    hfdiff.analyticOnNhd hWopen
  have hgan : AnalyticOnNhd ℂ (fun z : ℂ => (1 - 2 ^ ((1 : ℂ) - z)) * riemannZeta z)
      (({s : ℂ | 0 < s.re} ∩ {s : ℂ | s.re < 1})
      ∪ ({s : ℂ | 0 < s.re} ∩ {s : ℂ | 0 < s.im}) ∪ {s : ℂ | 1 < s.re}) := by
    refine DifferentiableOn.analyticOnNhd (fun s hs => DifferentiableAt.differentiableWithinAt ?_)
      hWopen
    exact ((differentiableAt_const (1 : ℂ)).sub
      (((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).const_cpow
        (Or.inl two_ne_zero))).mul (differentiableAt_riemannZeta (hWne1 s hs))
  -- agreement near `2 ∈ {Re > 1}` from Stage 3
  have h2C : (2 : ℂ) ∈ {s : ℂ | 1 < s.re} := by norm_num
  have hev : pairedEta =ᶠ[nhds (2 : ℂ)] fun z : ℂ => (1 - 2 ^ ((1 : ℂ) - z)) * riemannZeta z :=
    Filter.eventuallyEq_of_mem (hCopen.mem_nhds h2C) fun z hz =>
      pairedEta_eq_of_one_lt_re hz
  -- identity theorem, evaluated at σ
  have hEq := hfan.eqOn_of_preconnected_of_eventuallyEq hgan hWpc (Or.inr h2C) hev
  exact hEq (Or.inl (Or.inl ⟨by simpa using h0, by simpa using h1⟩))

/-- **The former missing bridge — CLOSED (2026-07-06, paired-series route)**: `ζ` has no zeros
on the real segment `(0,1)`. At `σ ∈ (0,1)`: `pairedEta σ = (1 − 2^{1−σ})·ζ(σ)`
(`pairedEta_eq_mul_zeta_of_mem_Ioo`, Stages 2–4) while `pairedEta σ` is the cast of a strictly
positive real sum (`pairedEta_ofReal` + `real_paired_tsum_pos`, Stage 1), so `ζ(σ) = 0` would
force `pairedEta σ = 0` — contradiction. (Historical note: the first pass staked this with the
eta route blocked on Mathlib's missing eta continuation — see the corpus-search section in the
module docstring; the paired series sidesteps that gap by absolute convergence.) -/
private theorem riemannZeta_ne_zero_of_mem_Ioo {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    riemannZeta (σ : ℂ) ≠ 0 := by
  intro hζ
  have hid := pairedEta_eq_mul_zeta_of_mem_Ioo h0 h1
  rw [hζ, mul_zero, pairedEta_ofReal] at hid
  exact Complex.ofReal_ne_zero.mpr (real_paired_tsum_pos h0).ne' hid

/-- **The `hγ`-killer.** A zero of `ξ` never sits on the real axis: if `ξ(ρ) = 0` then `ρ` is a
nontrivial zero of `ζ` (`Xi.xi_zero_iff`), i.e. `0 < ρ.re < 1` and `ζ(ρ) = 0`; if in addition
`ρ.im = 0` then `ρ = (ρ.re : ℂ)` is real with `ρ.re ∈ (0,1)`, contradicting
`riemannZeta_ne_zero_of_mem_Ioo`. Consumed by `Retirement.lean`'s domination socket. -/
private theorem xiZero_im_ne_zero {ρ : ℂ} (hξ : Xi.xi ρ = 0) : ρ.im ≠ 0 := by
  rw [Xi.xi_zero_iff] at hξ
  obtain ⟨hζ, hre0, hre1⟩ := hξ
  intro him
  have hρeq : ρ = (ρ.re : ℂ) := by
    have h := Complex.re_add_im ρ
    rw [him, Complex.ofReal_zero, zero_mul, add_zero] at h
    exact h.symm
  rw [hρeq] at hζ
  exact riemannZeta_ne_zero_of_mem_Ioo hre0 hre1 hζ

end RH.Thesis

end

section

namespace RH.Thesis

open Complex Real MeasureTheory
open RH.Thesis.ExplicitFormulaWindows RH.Thesis.Xi

/-- **ξ's reflection functional equation.** `ξ(1−s) = ξ(s)` for every `s`, from
`completedRiemannZeta₀_one_sub` (Mathlib) and the polynomial prefactor's own
symmetry `(1−s)((1−s)−1) = s(s−1)`. -/
private theorem xi_reflect (s : ℂ) : xi (1 - s) = xi s := by
  unfold xi
  have hpoly : (1 - s) * ((1 - s) - 1) = s * (s - 1) := by ring
  rw [hpoly, completedRiemannZeta₀_one_sub]

/-- The bare reflection of a zero of ξ is a zero of ξ. -/
private theorem xi_zero_reflect {ρ : ℂ} (h : xi ρ = 0) : xi (1 - ρ) = 0 := by
  rw [xi_reflect]; exact h

/-- The reflect-then-conjugate orbit partner of a zero of ξ is a zero of ξ (stated
here as membership, so the tsum split below can use it directly). -/
private theorem xi_zero_reflect_conj {ρ : ℂ} (h : xi ρ = 0) : xi (1 - (starRingEnd ℂ) ρ) = 0 := by
  rw [xi_reflect, xi_conj, h, map_zero]

/-- The real part of `zeroTransform g ·` is fixed by conjugating the evaluation point
(`zeroTransform_conj`, Phase 10, plus `Complex.conj_re`). -/
private theorem zeroTransform_re_eq_of_conj (g : ℝ → ℝ) (ρ : ℂ) :
    (zeroTransform g ((starRingEnd ℂ) ρ)).re = (zeroTransform g ρ).re := by
  rw [zeroTransform_conj]; exact Complex.conj_re _

/-- The real part of `zeroTransform g ·` is fixed by the bare reflection `1 − ρ`
(`zeroTransform_reflect`, unconditional, exact equality — not merely of real parts). -/
private theorem zeroTransform_re_eq_of_reflect (g : ℝ → ℝ) (ρ : ℂ) :
    (zeroTransform g (1 - ρ)).re = (zeroTransform g ρ).re := by
  rw [zeroTransform_reflect]

/-- Conjugation on `XiZeros`, as a genuine involutive self-map. -/
private noncomputable def xiZerosConj (ρ' : XiZeros) : XiZeros :=
  ⟨(starRingEnd ℂ) ρ'.val, xi_zero_conj ρ'.property⟩

private theorem xiZerosConj_val (ρ' : XiZeros) : (xiZerosConj ρ').val = (starRingEnd ℂ) ρ'.val := rfl

private theorem xiZerosConj_involutive : Function.Involutive xiZerosConj := by
  intro ρ'
  apply Subtype.ext
  rw [xiZerosConj_val, xiZerosConj_val, Complex.conj_conj]

private theorem xiZerosConj_injective : Function.Injective xiZerosConj :=
  xiZerosConj_involutive.injective

/-- The reflect-then-conjugate orbit partner, as a self-map of `XiZeros`. -/
private noncomputable def orbitPartner (ρ' : XiZeros) : XiZeros :=
  ⟨1 - (starRingEnd ℂ) ρ'.val, xi_zero_reflect_conj ρ'.property⟩

private theorem orbitPartner_val (ρ' : XiZeros) :
    (orbitPartner ρ').val = 1 - (starRingEnd ℂ) ρ'.val := rfl

/-- The bare reflection, as a self-map of `XiZeros`. -/
private noncomputable def orbitReflect (ρ' : XiZeros) : XiZeros :=
  ⟨1 - ρ'.val, xi_zero_reflect ρ'.property⟩

private theorem orbitReflect_val (ρ' : XiZeros) : (orbitReflect ρ').val = 1 - ρ'.val := rfl

/-- The four-point orbit of `ρ_max`, as a `Set`. -/
private def orbitSet (ρ_max : XiZeros) : Set XiZeros :=
  {ρ_max, orbitPartner ρ_max, xiZerosConj ρ_max, orbitReflect ρ_max}

/-- **The quantitative resonance margin.** Same hypotheses as
`gaussCos_resonant_dominant_core`; concludes the genuine SIZE bound
`E₀·(E₀ − 2·E₊) ≤ Im² − Re²` on the two-Gaussian sum (`E₀ = exp((σ²−δ²)/(4a))`,
`E₊ = exp((σ²−ν²)/(4a))`), not merely the sign `|Re| < |Im|`. -/
private theorem gaussCos_resonant_dominant_margin (γ : ℝ) (hγ : γ ≠ 0) (a : ℝ) (ha : 0 < a)
    (ν δ σ : ℝ) (hνabs : (3 / 2 : ℝ) * |γ| < |ν|) (hδabs : |δ| < |γ| / 2)
    (haγ : a ≤ γ ^ 2 / (2 * Real.log 2)) :
    Real.exp ((σ ^ 2 - δ ^ 2) / (4 * a))
        * (Real.exp ((σ ^ 2 - δ ^ 2) / (4 * a)) - 2 * Real.exp ((σ ^ 2 - ν ^ 2) / (4 * a)))
      ≤ (Real.exp ((σ ^ 2 - ν ^ 2) / (4 * a)) * Real.sin ((2 * σ * ν) / (4 * a))
          + Real.exp ((σ ^ 2 - δ ^ 2) / (4 * a))) ^ 2
        - (Real.exp ((σ ^ 2 - ν ^ 2) / (4 * a)) * Real.cos ((2 * σ * ν) / (4 * a))) ^ 2 := by
  set Eplus := Real.exp ((σ ^ 2 - ν ^ 2) / (4 * a)) with hEplusdef
  set E0 := Real.exp ((σ ^ 2 - δ ^ 2) / (4 * a)) with hE0def
  have hEpluspos : 0 < Eplus := Real.exp_pos _
  have hE0pos : 0 < E0 := Real.exp_pos _
  have hγpos : 0 < |γ| := abs_pos.mpr hγ
  have hνnn : 0 ≤ (3 / 2 : ℝ) * |γ| := by positivity
  have hν2 : (9 / 4 : ℝ) * γ ^ 2 < ν ^ 2 := by
    have h1 : ((3 / 2 : ℝ) * |γ|) ^ 2 < |ν| ^ 2 := sq_lt_sq' (by nlinarith) hνabs
    have h2 : |ν| ^ 2 = ν ^ 2 := sq_abs ν
    have h3 : |γ| ^ 2 = γ ^ 2 := sq_abs γ
    nlinarith [h1, h2, h3]
  have hδnn : 0 ≤ |δ| := abs_nonneg δ
  have hδ2 : δ ^ 2 < (1 / 4 : ℝ) * γ ^ 2 := by
    have h1 : |δ| ^ 2 < (|γ| / 2) ^ 2 := sq_lt_sq' (by nlinarith) hδabs
    have h2 : |δ| ^ 2 = δ ^ 2 := sq_abs δ
    have h3 : |γ| ^ 2 = γ ^ 2 := sq_abs γ
    nlinarith [h1, h2, h3]
  have hgap : 2 * γ ^ 2 < ν ^ 2 - δ ^ 2 := by nlinarith [hν2, hδ2]
  have hlog2pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hcross : a * (2 * Real.log 2) ≤ γ ^ 2 :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log 2)).mp haγ
  have hstep2 : Real.log 2 * (4 * a) < ν ^ 2 - δ ^ 2 := by nlinarith [hcross, hgap]
  have hstep : Real.log 2 < (ν ^ 2 - δ ^ 2) / (4 * a) :=
    (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * a)).mpr hstep2
  have hE0Eplus : 2 * Eplus < E0 := by
    have hexp2 : Real.exp (Real.log 2) < Real.exp ((ν ^ 2 - δ ^ 2) / (4 * a)) :=
      Real.exp_lt_exp.mpr hstep
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hexp2
    have hE0eq : E0 = Eplus * Real.exp ((ν ^ 2 - δ ^ 2) / (4 * a)) := by
      rw [hE0def, hEplusdef, ← Real.exp_add]; congr 1; ring
    rw [hE0eq]
    nlinarith [hexp2, hEpluspos]
  set θ := (2 * σ * ν) / (4 * a) with hθdef
  have hcos : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
  have hsin : -1 ≤ Real.sin θ := Real.neg_one_le_sin θ
  have hReabs : |Eplus * Real.cos θ| ≤ Eplus := by
    rw [abs_mul, abs_of_pos hEpluspos]
    calc Eplus * |Real.cos θ| ≤ Eplus * 1 := mul_le_mul_of_nonneg_left hcos hEpluspos.le
      _ = Eplus := mul_one _
  have hImge : E0 - Eplus ≤ Eplus * Real.sin θ + E0 := by nlinarith [hsin]
  have hImnn : 0 ≤ E0 - Eplus := by linarith [hE0Eplus, hEpluspos]
  have hResq : (Eplus * Real.cos θ) ^ 2 ≤ Eplus ^ 2 :=
    sq_le_sq' (neg_le_of_abs_le hReabs) (le_of_abs_le hReabs)
  have hImsq : (E0 - Eplus) ^ 2 ≤ (Eplus * Real.sin θ + E0) ^ 2 :=
    pow_le_pow_left₀ hImnn hImge 2
  nlinarith [hImsq, hResq]

end RH.Thesis

end

section

namespace RH.Thesis.AnnihilatorTail

open Complex Real MeasureTheory
open RH.Thesis.ExplicitFormulaWindows RH.Thesis.Xi RH.Thesis.Annihilator

/-- The annihilator's multiplier polynomial, named (matches `Annihilator.
mellinWindow_annihilatorOp`'s RHS multiplier exactly, by `rfl`). -/
private noncomputable def annihilatorPoly (rs : List ℂ) (ρ : ℂ) : ℂ :=
  (rs.map (fun r => ((ρ - 1 / 2) ^ 2 - r) * ((ρ - 1 / 2) ^ 2 - (starRingEnd ℂ) r))).prod

private theorem annihilatorPoly_apply (rs : List ℂ) (ρ : ℂ) :
    annihilatorPoly rs ρ
      = (rs.map (fun r => ((ρ - 1 / 2) ^ 2 - r)
          * ((ρ - 1 / 2) ^ 2 - (starRingEnd ℂ) r))).prod := rfl

/-- The FIXED (ρ-independent) constant of the polynomial's crude norm bound:
the product of each root's own contribution `(1+‖r‖)²`. -/
private noncomputable def annihilatorPolyBoundConst (rs : List ℂ) : ℝ :=
  (rs.map (fun r => (1 + ‖r‖) ^ 2)).prod

private theorem annihilatorPolyBoundConst_nonneg (rs : List ℂ) : 0 ≤ annihilatorPolyBoundConst rs := by
  unfold annihilatorPolyBoundConst
  induction rs with
  | nil => simp
  | cons r rs ih => rw [List.map_cons, List.prod_cons]; positivity

/-- The crude norm bound: `Crs · (‖ρ‖+1)^(4·rs.length)`. -/
private noncomputable def annihilatorPolyBound (rs : List ℂ) (ρ : ℂ) : ℝ :=
  annihilatorPolyBoundConst rs * (‖ρ‖ + 1) ^ (4 * rs.length)

private theorem annihilatorPolyBound_nonneg (rs : List ℂ) (ρ : ℂ) : 0 ≤ annihilatorPolyBound rs ρ := by
  unfold annihilatorPolyBound
  have h1 := annihilatorPolyBoundConst_nonneg rs
  positivity

private lemma norm_ofReal_half : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real]
  norm_num

private lemma norm_shift_half_sq_le (ρ : ℂ) : ‖(ρ - 1 / 2) ^ 2‖ ≤ (‖ρ‖ + 1) ^ 2 := by
  have h1 : ‖ρ - 1 / 2‖ ≤ ‖ρ‖ + 1 / 2 := by
    calc ‖ρ - 1 / 2‖ ≤ ‖ρ‖ + ‖(1 / 2 : ℂ)‖ := norm_sub_le _ _
      _ = ‖ρ‖ + 1 / 2 := by rw [norm_ofReal_half]
  have h2 : ‖ρ - 1 / 2‖ ≤ ‖ρ‖ + 1 := by linarith
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h2 2

private lemma quadratic_root_factor_norm_le (r ρ : ℂ) :
    ‖(ρ - 1 / 2) ^ 2 - r‖ ≤ (‖ρ‖ + 1) ^ 2 * (1 + ‖r‖) := by
  have hbase : ‖(ρ - 1 / 2) ^ 2 - r‖ ≤ (‖ρ‖ + 1) ^ 2 + ‖r‖ :=
    le_trans (norm_sub_le _ _) (add_le_add (norm_shift_half_sq_le ρ) le_rfl)
  have h1 : (1 : ℝ) ≤ (‖ρ‖ + 1) ^ 2 := by nlinarith [norm_nonneg ρ]
  nlinarith [norm_nonneg r, h1, hbase]

private lemma quarticRootFactor_norm_le (r ρ : ℂ) :
    ‖((ρ - 1 / 2) ^ 2 - r) * ((ρ - 1 / 2) ^ 2 - (starRingEnd ℂ) r)‖
      ≤ (‖ρ‖ + 1) ^ 4 * (1 + ‖r‖) ^ 2 := by
  rw [norm_mul]
  have h1 := quadratic_root_factor_norm_le r ρ
  have h2 := quadratic_root_factor_norm_le ((starRingEnd ℂ) r) ρ
  rw [Complex.norm_conj] at h2
  calc ‖(ρ - 1 / 2) ^ 2 - r‖ * ‖(ρ - 1 / 2) ^ 2 - (starRingEnd ℂ) r‖
      ≤ ((‖ρ‖ + 1) ^ 2 * (1 + ‖r‖)) * ((‖ρ‖ + 1) ^ 2 * (1 + ‖r‖)) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = (‖ρ‖ + 1) ^ 4 * (1 + ‖r‖) ^ 2 := by ring

/-- **The polynomial dressing's crude norm bound.** `‖Prs(ρ)‖ ≤ Crs·(‖ρ‖+1)^(4n)`,
by induction on the root list (each `cons` step multiplies the bound by one
quartic factor's own `quarticRootFactor_norm_le`). -/
private theorem annihilatorPoly_norm_le (rs : List ℂ) (ρ : ℂ) :
    ‖annihilatorPoly rs ρ‖ ≤ annihilatorPolyBound rs ρ := by
  induction rs with
  | nil =>
    simp [annihilatorPoly_apply, annihilatorPolyBound, annihilatorPolyBoundConst]
  | cons r rs ih =>
    have hcons : annihilatorPoly (r :: rs) ρ
        = ((ρ - 1 / 2) ^ 2 - r) * ((ρ - 1 / 2) ^ 2 - (starRingEnd ℂ) r) * annihilatorPoly rs ρ := by
      rw [annihilatorPoly_apply, annihilatorPoly_apply, List.map_cons, List.prod_cons]
    have hbound : annihilatorPolyBound (r :: rs) ρ
        = (‖ρ‖ + 1) ^ 4 * (1 + ‖r‖) ^ 2 * annihilatorPolyBound rs ρ := by
      unfold annihilatorPolyBound annihilatorPolyBoundConst
      rw [List.map_cons, List.prod_cons, List.length_cons]
      have hlen : 4 * (rs.length + 1) = 4 * rs.length + 4 := by ring
      rw [hlen, pow_add]
      ring
    rw [hcons, hbound, norm_mul]
    have hstep := quarticRootFactor_norm_le r ρ
    calc ‖((ρ - 1 / 2) ^ 2 - r) * ((ρ - 1 / 2) ^ 2 - (starRingEnd ℂ) r)‖ * ‖annihilatorPoly rs ρ‖
        ≤ ((‖ρ‖ + 1) ^ 4 * (1 + ‖r‖) ^ 2) * annihilatorPolyBound rs ρ :=
          mul_le_mul hstep ih (norm_nonneg _) (by positivity)
      _ = (‖ρ‖ + 1) ^ 4 * (1 + ‖r‖) ^ 2 * annihilatorPolyBound rs ρ := by ring

/-- Real part of a complex square is bounded by the square of the norm
(reproved: `KnifeConstruction.abs_re_sq_le_normSq` is `private` upstream). -/
private lemma abs_re_sq_le_normSq (z : ℂ) : |(z ^ 2).re| ≤ ‖z‖ ^ 2 := by
  have hre : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by
    rw [pow_two, pow_two, Complex.mul_re]; ring
  have hnormsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    have := Complex.sq_norm_sub_sq_re z; linarith
  rw [hre, abs_le]
  constructor <;> nlinarith [sq_nonneg z.re, sq_nonneg z.im]

/-- **The dressed structural bridge**: for ANY window `g` and ANY root list
`rs`, `zeroTransform (annihilatorOp rs g)` at any `ρ` is still a genuine
square (`Annihilator.isWindow_annihilatorOp` + `zeroTransform_sq`), so its
real part is bounded by the dressed window's own transform norm squared. -/
private theorem zeroTransform_annihilator_re_abs_le {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g)
    (rs : List ℂ) (ρ : ℂ) :
    |(zeroTransform (annihilatorOp rs g) ρ).re| ≤ ‖mellinWindow (annihilatorOp rs g) ρ‖ ^ 2 := by
  rw [zeroTransform_sq x _ (isWindow_annihilatorOp hg rs) ρ]
  exact abs_re_sq_le_normSq _

/-- **The multiplier's norm identity**: `‖mellinWindow (annihilatorOp rs g) ρ‖
= ‖Prs(ρ)‖ · ‖mellinWindow g ρ‖ ≤ annihilatorPolyBound rs ρ · ‖mellinWindow g ρ‖`
(`Annihilator.mellinWindow_annihilatorOp` + Stage 0's polynomial bound). -/
private theorem mellinWindow_annihilatorOp_norm_le {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g)
    (rs : List ℂ) (ρ : ℂ) :
    ‖mellinWindow (annihilatorOp rs g) ρ‖ ≤ annihilatorPolyBound rs ρ * ‖mellinWindow g ρ‖ := by
  have heq : mellinWindow (annihilatorOp rs g) ρ = annihilatorPoly rs ρ * mellinWindow g ρ :=
    mellinWindow_annihilatorOp hg rs ρ
  rw [heq, norm_mul]
  exact mul_le_mul_of_nonneg_right (annihilatorPoly_norm_le rs ρ) (norm_nonneg _)

/-- **KEY STRUCTURE, assembled.** The dispatch's headline per-zero bound:
`|Re(zeroTransform (annihilatorOp rs g) ρ)| ≤ (annihilatorPolyBound rs ρ)² ·
‖mellinWindow g ρ‖²` — the polynomial's growth is now an explicit factor
multiplying the UNDRESSED window's own transform-norm bound, for ANY window. -/
private theorem zeroTransform_annihilator_dressed_bound {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g)
    (rs : List ℂ) (ρ : ℂ) :
    |(zeroTransform (annihilatorOp rs g) ρ).re|
      ≤ (annihilatorPolyBound rs ρ) ^ 2 * ‖mellinWindow g ρ‖ ^ 2 := by
  calc |(zeroTransform (annihilatorOp rs g) ρ).re|
      ≤ ‖mellinWindow (annihilatorOp rs g) ρ‖ ^ 2 := zeroTransform_annihilator_re_abs_le hg rs ρ
    _ ≤ (annihilatorPolyBound rs ρ * ‖mellinWindow g ρ‖) ^ 2 := by
        apply pow_le_pow_left₀ (norm_nonneg _) (mellinWindow_annihilatorOp_norm_le hg rs ρ)
    _ = (annihilatorPolyBound rs ρ) ^ 2 * ‖mellinWindow g ρ‖ ^ 2 := by ring

private lemma xiZero_re_bounds (ρ' : XiZeros) : 0 < ρ'.val.re ∧ ρ'.val.re < 1 := by
  have hstrip := xiZero_shift_sq_lt_quarter ρ'
  have h1 : (ρ'.val.re - 1 / 2) ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith [hstrip]
  have h2 : |ρ'.val.re - 1 / 2| < 1 / 2 := abs_lt_of_sq_lt_sq h1 (by norm_num)
  rw [abs_lt] at h2
  exact ⟨by linarith [h2.1], by linarith [h2.2]⟩

private lemma xiZero_re_sq_le_one (ρ' : XiZeros) : ρ'.val.re ^ 2 ≤ 1 := by
  obtain ⟨h1, h2⟩ := xiZero_re_bounds ρ'
  nlinarith

/-- The strip cap turns into a norm comparison: `‖ρ‖² ≤ 1+γ'²` for every zero
of ξ. -/
private lemma xiZero_norm_sq_le_one_add_im_sq (ρ' : XiZeros) :
    ‖ρ'.val‖ ^ 2 ≤ 1 + ρ'.val.im ^ 2 := by
  have heq := Complex.sq_norm_sub_sq_im ρ'.val
  have hre := xiZero_re_sq_le_one ρ'
  linarith [heq, hre]

/-- **The sqrt-free norm-squared bound**: `(‖ρ‖+1)² ≤ 4(1+γ'²)` for every zero
of ξ — via AM-GM (`2‖ρ‖ ≤ ‖ρ‖²+1`) against the strip-cap norm comparison, no
`Real.sqrt` needed. -/
private lemma xiZero_norm_add_one_sq_le (ρ' : XiZeros) :
    (‖ρ'.val‖ + 1) ^ 2 ≤ 4 * (1 + ρ'.val.im ^ 2) := by
  have hns := xiZero_norm_sq_le_one_add_im_sq ρ'
  nlinarith [sq_nonneg (‖ρ'.val‖ - 1), norm_nonneg ρ'.val, sq_nonneg ρ'.val.im]

/-- **The polynomial-dressing's squared growth bound**, extracted from Stage
4's own inline derivation (`hpoly1`/`hpoly2` there) as a standalone reusable
fact: `(annihilatorPolyBound rs ρ')² ≤ Crs²·4^(4n)·(1+γ'²)^(4n)`. -/
private theorem annihilatorPolyBound_sq_le (rs : List ℂ) (ρ' : XiZeros) :
    (annihilatorPolyBound rs ρ'.val) ^ 2
      ≤ (annihilatorPolyBoundConst rs) ^ 2 * (4 : ℝ) ^ (4 * rs.length)
          * (1 + ρ'.val.im ^ 2) ^ (4 * rs.length) := by
  set n : ℕ := rs.length with hndef
  have hCrsnn := annihilatorPolyBoundConst_nonneg rs
  have hpoly1 : annihilatorPolyBound rs ρ'.val
      ≤ annihilatorPolyBoundConst rs * (4 : ℝ) ^ (2 * n) * (1 + ρ'.val.im ^ 2) ^ (2 * n) := by
    unfold annihilatorPolyBound
    rw [← hndef]
    have hsq := xiZero_norm_add_one_sq_le ρ'
    have hstep : (‖ρ'.val‖ + 1) ^ (4 * n) ≤ (4 * (1 + ρ'.val.im ^ 2)) ^ (2 * n) := by
      have h4n : 4 * n = 2 * (2 * n) := by ring
      rw [h4n, pow_mul]
      exact pow_le_pow_left₀ (by positivity) hsq (2 * n)
    calc annihilatorPolyBoundConst rs * (‖ρ'.val‖ + 1) ^ (4 * n)
        ≤ annihilatorPolyBoundConst rs * (4 * (1 + ρ'.val.im ^ 2)) ^ (2 * n) :=
          mul_le_mul_of_nonneg_left hstep hCrsnn
      _ = annihilatorPolyBoundConst rs * (4 : ℝ) ^ (2 * n) * (1 + ρ'.val.im ^ 2) ^ (2 * n) := by
          rw [mul_pow]; ring
  have hbnn : 0 ≤ annihilatorPolyBound rs ρ'.val := annihilatorPolyBound_nonneg rs ρ'.val
  have hsq := pow_le_pow_left₀ hbnn hpoly1 2
  calc (annihilatorPolyBound rs ρ'.val) ^ 2
      ≤ (annihilatorPolyBoundConst rs * (4 : ℝ) ^ (2 * n) * (1 + ρ'.val.im ^ 2) ^ (2 * n)) ^ 2 := hsq
    _ = (annihilatorPolyBoundConst rs) ^ 2 * (4 : ℝ) ^ (4 * n) * (1 + ρ'.val.im ^ 2) ^ (4 * n) := by
        have e1 : ((4 : ℝ) ^ (2 * n)) ^ 2 = (4 : ℝ) ^ (4 * n) := by
          rw [← pow_mul]; congr 1; ring
        have e2 : ((1 + ρ'.val.im ^ 2) ^ (2 * n)) ^ 2 = (1 + ρ'.val.im ^ 2) ^ (4 * n) := by
          rw [← pow_mul]; congr 1; ring
        calc (annihilatorPolyBoundConst rs * (4 : ℝ) ^ (2 * n) * (1 + ρ'.val.im ^ 2) ^ (2 * n)) ^ 2
            = (annihilatorPolyBoundConst rs) ^ 2 * ((4 : ℝ) ^ (2 * n)) ^ 2
                * ((1 + ρ'.val.im ^ 2) ^ (2 * n)) ^ 2 := by ring
          _ = (annihilatorPolyBoundConst rs) ^ 2 * (4 : ℝ) ^ (4 * n)
                * (1 + ρ'.val.im ^ 2) ^ (4 * n) := by rw [e1, e2]

end RH.Thesis.AnnihilatorTail

end

section

namespace RH.Thesis

open Real

/-- **The fixed transition width**: `δ = 3/20`, matching `Payment.mirrorBump`'s
own fixed width (`Payment.lean:68–83`, `δ = min(L/4, 3/20)`, which equals
`3/20` once `L ≥ 4·(3/20) = 3/5`, i.e. `x ≥ e^{3/5}` — the taper built here
is the SAME fixed-width design, made concrete). -/
private noncomputable def taperδ : ℝ := 3 / 20

private theorem taperδ_pos : (0 : ℝ) < taperδ := by unfold taperδ; norm_num

/-- The left factor: `Real.smoothTransition ((L/2 − w)/δ)`, `= 1` for
`w ≤ L/2 − δ`, `= 0` for `w ≥ L/2`. -/
private noncomputable def taperFactor1 (L w : ℝ) : ℝ := Real.smoothTransition ((L / 2 - w) / taperδ)

/-- The right factor: `Real.smoothTransition ((L/2 + w)/δ)`, `= 1` for
`w ≥ −(L/2 − δ)`, `= 0` for `w ≤ −L/2`. -/
private noncomputable def taperFactor2 (L w : ℝ) : ℝ := Real.smoothTransition ((L / 2 + w) / taperδ)

/-- **The explicit taper**: flat at `1` on `|w| ≤ L/2 − δ`, vanishing on
`|w| ≥ L/2`, transition width EXACTLY `δ = 3/20` on both sides — the concrete
replacement for `Payment.mirrorBump (x := exp L) _`. -/
private noncomputable def taper (L w : ℝ) : ℝ := taperFactor1 L w * taperFactor2 L w

private theorem taperFactor1_contDiff (L : ℝ) {n : ℕ∞} : ContDiff ℝ n (taperFactor1 L) := by
  unfold taperFactor1
  have haff : ContDiff ℝ n (fun w : ℝ => (L / 2 - w) / taperδ) := by fun_prop
  exact Real.smoothTransition.contDiff.comp haff

private theorem taperFactor2_contDiff (L : ℝ) {n : ℕ∞} : ContDiff ℝ n (taperFactor2 L) := by
  unfold taperFactor2
  have haff : ContDiff ℝ n (fun w : ℝ => (L / 2 + w) / taperδ) := by fun_prop
  exact Real.smoothTransition.contDiff.comp haff

private theorem taper_contDiff (L : ℝ) {n : ℕ∞} : ContDiff ℝ n (taper L) :=
  (taperFactor1_contDiff L).mul (taperFactor2_contDiff L)

private theorem taper_even (L w : ℝ) : taper L (-w) = taper L w := by
  unfold taper taperFactor1 taperFactor2
  have e1 : (L / 2 - -w) / taperδ = (L / 2 + w) / taperδ := by ring
  have e2 : (L / 2 + -w) / taperδ = (L / 2 - w) / taperδ := by ring
  rw [e1, e2, mul_comm]

private theorem taper_eq_one (L w : ℝ) (h : |w| ≤ L / 2 - taperδ) : taper L w = 1 := by
  have hw1 : w ≤ L / 2 - taperδ := (abs_le.mp h).2
  have hw2 : -(L / 2 - taperδ) ≤ w := (abs_le.mp h).1
  unfold taper taperFactor1 taperFactor2
  have h1 : (1 : ℝ) ≤ (L / 2 - w) / taperδ := by
    rw [le_div_iff₀ taperδ_pos]; linarith
  have h2 : (1 : ℝ) ≤ (L / 2 + w) / taperδ := by
    rw [le_div_iff₀ taperδ_pos]; linarith
  rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2, mul_one]

private theorem taper_support (L w : ℝ) (h : L / 2 < |w|) : taper L w = 0 := by
  unfold taper taperFactor1 taperFactor2
  rw [lt_abs] at h
  rcases h with h | h
  · have h1 : (L / 2 - w) / taperδ ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ taperδ_pos.le
      linarith
    rw [Real.smoothTransition.zero_of_nonpos h1, zero_mul]
  · have h2 : (L / 2 + w) / taperδ ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ taperδ_pos.le
      linarith
    rw [Real.smoothTransition.zero_of_nonpos h2, mul_zero]

private theorem taper_nonneg (L w : ℝ) : 0 ≤ taper L w :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private theorem taper_le_one (L w : ℝ) : taper L w ≤ 1 := by
  have h1 := Real.smoothTransition.le_one ((L / 2 - w) / taperδ)
  have h2 := Real.smoothTransition.le_one ((L / 2 + w) / taperδ)
  have h2' := Real.smoothTransition.nonneg ((L / 2 + w) / taperδ)
  calc taperFactor1 L w * taperFactor2 L w ≤ 1 * 1 := mul_le_mul h1 h2 h2' zero_le_one
    _ = 1 := by ring

/-- **`Real.smoothTransition`'s own derivatives are bounded, uniformly in the
evaluation point, at every order.** Route: `smoothTransition` is constant
outside `[0,1]` (`zero_of_nonpos`/`one_of_one_le`), so `iteratedDeriv n`
(`n ≥ 1`) vanishes on the open sets `Iio 0`/`Ioi 1`
(`Set.EqOn.iteratedDeriv_of_isOpen` + `iteratedDeriv_const`); continuity of
`iteratedDeriv n smoothTransition` (`ContDiff.continuous_iteratedDeriv`) on
the compact `Icc 0 1` then gives a global bound
(`IsCompact.exists_bound_of_continuousOn`). The `n = 0` case is `nonneg`/
`le_one` directly. -/
private theorem smoothTransition_iteratedDeriv_bounded (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, |iteratedDeriv n Real.smoothTransition t| ≤ B := by
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · subst hn0
    refine ⟨1, zero_le_one, fun t => ?_⟩
    rw [iteratedDeriv_zero, abs_le]
    exact ⟨by linarith [Real.smoothTransition.nonneg t], Real.smoothTransition.le_one t⟩
  · have hzero_left : Set.EqOn (iteratedDeriv n Real.smoothTransition) (fun _ => 0) (Set.Iio 0) := by
      have heq : Set.EqOn Real.smoothTransition (fun _ => (0 : ℝ)) (Set.Iio 0) :=
        fun t ht => Real.smoothTransition.zero_of_nonpos (le_of_lt ht)
      have hderiv := heq.iteratedDeriv_of_isOpen isOpen_Iio n
      intro t ht
      rw [hderiv ht, iteratedDeriv_const]
      simp [hnpos.ne']
    have hzero_right : Set.EqOn (iteratedDeriv n Real.smoothTransition) (fun _ => 0) (Set.Ioi 1) := by
      have heq : Set.EqOn Real.smoothTransition (fun _ => (1 : ℝ)) (Set.Ioi 1) :=
        fun t ht => Real.smoothTransition.one_of_one_le (le_of_lt ht)
      have hderiv := heq.iteratedDeriv_of_isOpen isOpen_Ioi n
      intro t ht
      rw [hderiv ht, iteratedDeriv_const]
      simp [hnpos.ne']
    have hcont : Continuous (iteratedDeriv n Real.smoothTransition) :=
      (Real.smoothTransition.contDiff (n := ⊤)).continuous_iteratedDeriv n (by exact_mod_cast le_top)
    obtain ⟨M, hM⟩ := IsCompact.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) 1)
      isCompact_Icc hcont.continuousOn
    have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (by norm_num))
    refine ⟨M, hM0, fun t => ?_⟩
    rcases lt_or_ge t 0 with ht | ht
    · rw [hzero_left ht]; simpa using hM0
    rcases lt_or_ge 1 t with ht1 | ht1
    · rw [hzero_right ht1]; simpa using hM0
    · exact hM t ⟨ht, ht1⟩

/-- **Chain rule for `smoothTransition` under a fixed affine reparametrization**
`w ↦ c + b·w`: `iteratedDeriv n (fun w => T(c + b·w)) w = b^n · iteratedDeriv n
T (c + b·w)`. Built from `iteratedDeriv_comp_const_mul` (precompose by `b·`)
and `iteratedDeriv_comp_const_add` (precompose by `c+`), composed. -/
private theorem smoothTransition_affine_iteratedDeriv (c b : ℝ) (n : ℕ) (w : ℝ) :
    iteratedDeriv n (fun w => Real.smoothTransition (c + b * w)) w
      = b ^ n * iteratedDeriv n Real.smoothTransition (c + b * w) := by
  have hS : ContDiff ℝ (n : ℕ∞) (fun u => Real.smoothTransition (c + u)) := by
    have h1 : ContDiff ℝ (n : ℕ∞) (fun u : ℝ => c + u) := contDiff_const.add contDiff_id
    exact (Real.smoothTransition.contDiff (n := (n : ℕ∞))).comp h1
  have hstep1 : iteratedDeriv n (fun w => (fun u => Real.smoothTransition (c + u)) (b * w)) w
      = b ^ n * iteratedDeriv n (fun u => Real.smoothTransition (c + u)) (b * w) :=
    congrFun (iteratedDeriv_comp_const_mul hS b) w
  have hstep2 : iteratedDeriv n (fun u => Real.smoothTransition (c + u)) (b * w)
      = iteratedDeriv n Real.smoothTransition (c + b * w) :=
    congrFun (iteratedDeriv_comp_const_add n Real.smoothTransition c) (b * w)
  rw [← hstep2]
  exact hstep1

private theorem taperFactor1_iteratedDeriv (L : ℝ) (n : ℕ) (w : ℝ) :
    iteratedDeriv n (taperFactor1 L) w
      = (-(1 / taperδ)) ^ n * iteratedDeriv n Real.smoothTransition ((L / 2 - w) / taperδ) := by
  unfold taperFactor1
  have heq : (fun w => Real.smoothTransition ((L / 2 - w) / taperδ))
      = (fun w => Real.smoothTransition ((L / (2 * taperδ)) + (-(1 / taperδ)) * w)) := by
    funext w; congr 1; ring
  rw [heq, smoothTransition_affine_iteratedDeriv]
  congr 2
  ring

private theorem taperFactor2_iteratedDeriv (L : ℝ) (n : ℕ) (w : ℝ) :
    iteratedDeriv n (taperFactor2 L) w
      = (1 / taperδ) ^ n * iteratedDeriv n Real.smoothTransition ((L / 2 + w) / taperδ) := by
  unfold taperFactor2
  have heq : (fun w => Real.smoothTransition ((L / 2 + w) / taperδ))
      = (fun w => Real.smoothTransition ((L / (2 * taperδ)) + (1 / taperδ) * w)) := by
    funext w; congr 1; ring
  rw [heq, smoothTransition_affine_iteratedDeriv]
  congr 2
  ring

/-- **THE `x`-UNIFORM DERIVATIVE BOUND (the campaign's foundation).** Every
derivative of `taper L` is bounded by a constant depending on the order `n`
ALONE — no dependence on `L` (hence none on the window level `x = exp L`) or
on the evaluation point `w`. Leibniz (`iteratedDeriv_fun_mul`, the product
rule stated directly for `iteratedDeriv`) plus the two factor bounds above. -/
private theorem taper_iteratedDeriv_bounded (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ L w : ℝ, ‖iteratedDeriv n (taper L) w‖ ≤ M := by
  choose B hB0 hB using smoothTransition_iteratedDeriv_bounded
  set M : ℝ := ∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * ((1 / taperδ) ^ i * B i) * ((1 / taperδ) ^ (n - i) * B (n - i))
    with hMdef
  have hδnn : (0 : ℝ) ≤ 1 / taperδ := le_of_lt (div_pos one_pos taperδ_pos)
  have hM0 : 0 ≤ M := by
    apply Finset.sum_nonneg
    intro i _
    have h1 : (0 : ℝ) ≤ (1 / taperδ) ^ i * B i := mul_nonneg (pow_nonneg hδnn i) (hB0 i)
    have h2 : (0 : ℝ) ≤ (1 / taperδ) ^ (n - i) * B (n - i) :=
      mul_nonneg (pow_nonneg hδnn (n - i)) (hB0 (n - i))
    have h3 : (0 : ℝ) ≤ (n.choose i : ℝ) := Nat.cast_nonneg _
    exact mul_nonneg (mul_nonneg h3 h1) h2
  refine ⟨M, hM0, fun L w => ?_⟩
  have hmul : iteratedDeriv n (taper L) w
      = ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * iteratedDeriv i (taperFactor1 L) w
          * iteratedDeriv (n - i) (taperFactor2 L) w :=
    iteratedDeriv_fun_mul (taperFactor1_contDiff L).contDiffAt (taperFactor2_contDiff L).contDiffAt
  rw [hmul]
  refine le_trans (norm_sum_le _ _) ?_
  rw [hMdef]
  apply Finset.sum_le_sum
  intro i _
  have e1 : ‖(n.choose i : ℝ) * iteratedDeriv i (taperFactor1 L) w
      * iteratedDeriv (n - i) (taperFactor2 L) w‖
      = (n.choose i : ℝ) * ‖iteratedDeriv i (taperFactor1 L) w‖
        * ‖iteratedDeriv (n - i) (taperFactor2 L) w‖ := by
    rw [norm_mul, norm_mul, Real.norm_natCast]
  rw [e1]
  have hf1 : ‖iteratedDeriv i (taperFactor1 L) w‖ ≤ (1 / taperδ) ^ i * B i := by
    rw [taperFactor1_iteratedDeriv, Real.norm_eq_abs, abs_mul]
    have hbabs : |(-(1 / taperδ)) ^ i| = (1 / taperδ) ^ i := by
      rw [abs_pow, abs_neg, abs_of_pos (div_pos one_pos taperδ_pos)]
    rw [hbabs]
    exact mul_le_mul_of_nonneg_left (hB i _) (pow_nonneg hδnn i)
  have hf2 : ‖iteratedDeriv (n - i) (taperFactor2 L) w‖ ≤ (1 / taperδ) ^ (n - i) * B (n - i) := by
    rw [taperFactor2_iteratedDeriv, Real.norm_eq_abs, abs_mul]
    have hbabs : |(1 / taperδ) ^ (n - i)| = (1 / taperδ) ^ (n - i) := by
      rw [abs_pow, abs_of_pos (div_pos one_pos taperδ_pos)]
    rw [hbabs]
    exact mul_le_mul_of_nonneg_left (hB (n - i) _) (pow_nonneg hδnn (n - i))
  have hnn : (0 : ℝ) ≤ (n.choose i : ℝ) := Nat.cast_nonneg _
  calc (n.choose i : ℝ) * ‖iteratedDeriv i (taperFactor1 L) w‖
        * ‖iteratedDeriv (n - i) (taperFactor2 L) w‖
      ≤ (n.choose i : ℝ) * ((1 / taperδ) ^ i * B i) * ‖iteratedDeriv (n - i) (taperFactor2 L) w‖ := by
        gcongr
    _ ≤ (n.choose i : ℝ) * ((1 / taperδ) ^ i * B i) * ((1 / taperδ) ^ (n - i) * B (n - i)) := by
        gcongr
        exact mul_nonneg hnn (mul_nonneg (pow_nonneg hδnn i) (hB0 i))

/-- **The taper window**: the resonant family `cosGaussWin a μ` cut by the
EXPLICIT taper at level `x` (`L := log x`), replacing `Payment.mirrorBump`. -/
private noncomputable def taperWindow (a μ x : ℝ) (_hx : 1 < x) : ℝ → ℝ :=
  fun w => cosGaussWin a μ w * taper (Real.log x) w

private theorem taperWindow_apply (a μ x : ℝ) (hx : 1 < x) (w : ℝ) :
    taperWindow a μ x hx w = cosGaussWin a μ w * taper (Real.log x) w := rfl

/-- **The taper window is a genuine window**, at every `(a, μ, x)` — the same
smoothness/evenness/support argument as `KnifeConstruction.detunedWindow_
isWindow`, with `taper`'s own smoothness/evenness/support (proved above from
`Real.smoothTransition` directly, no `ContDiffBump` opacity) standing in for
`Payment.mirrorBump`'s. -/
private theorem isWindow_taperWindow (a μ x : ℝ) (hx : 1 < x) :
    IsWindow x (taperWindow a μ x hx) := by
  have hg0_contDiff : ContDiff ℝ (⊤ : ℕ∞) (cosGaussWin a μ) := by
    show ContDiff ℝ (⊤ : ℕ∞) (fun w => Real.exp (-a * w ^ 2) * Real.cos (μ * w))
    exact (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.pow 2))).mul
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  have hg0_even : ∀ w, cosGaussWin a μ (-w) = cosGaussWin a μ w := by
    intro w
    rw [cosGaussWin_apply, cosGaussWin_apply, neg_sq, show μ * (-w) = -(μ * w) from by ring,
      Real.cos_neg]
  refine ⟨?_, ?_, ?_⟩
  · show ContDiff ℝ (⊤ : ℕ∞) (fun w => cosGaussWin a μ w * taper (Real.log x) w)
    exact hg0_contDiff.mul (taper_contDiff (Real.log x))
  · intro w
    rw [taperWindow_apply, taperWindow_apply, taper_even (Real.log x) w, hg0_even w]
  · intro w hw
    rw [taperWindow_apply]
    have hz : taper (Real.log x) w = 0 := taper_support (Real.log x) w hw
    rw [hz, mul_zero]

end RH.Thesis

end

section

namespace RH.Thesis

open RH.Thesis.ExplicitFormulaWindows

/-- **The Hermite-coupled ladder**: `hermiteLadder a μ j = (P, Q)` where `P, Q`
are the polynomials appearing in `iteratedDeriv j (cosGaussWin a μ) w =
exp(-a·w²)·(P.eval w·cos(μw) + Q.eval w·sin(μw))` (`iteratedDeriv_cosGaussWin_eq`
below). Recursion: `P₀ = 1, Q₀ = 0`;
`P_{j+1} = C(-2a)·X·P_j + P_j' + C(μ)·Q_j`,
`Q_{j+1} = C(-2a)·X·Q_j - C(μ)·P_j + Q_j'`. -/
private noncomputable def hermiteLadder (a μ : ℝ) : ℕ → Polynomial ℝ × Polynomial ℝ
  | 0 => (1, 0)
  | n + 1 =>
      let P := (hermiteLadder a μ n).1
      let Q := (hermiteLadder a μ n).2
      (Polynomial.C (-2 * a) * Polynomial.X * P + Polynomial.derivative P + Polynomial.C μ * Q,
        Polynomial.C (-2 * a) * Polynomial.X * Q - Polynomial.C μ * P + Polynomial.derivative Q)

/-- **The closed-form ladder identity**, every order `j` at once: exactly
H3e item (i)'s request, proved by induction on `j` via the same
`HasDerivAt.mul`/`.add` combinator chain `KnifeT2.lean`'s hand orders-1/2
computation uses, generalized through `Polynomial.hasDerivAt` (Mathlib,
`Analysis/Calculus/Deriv/Polynomial.lean`) for the polynomial factors. -/
private theorem iteratedDeriv_cosGaussWin_eq (a μ : ℝ) (j : ℕ) (w : ℝ) :
    iteratedDeriv j (cosGaussWin a μ) w =
      Real.exp (-a * w ^ 2) * ((hermiteLadder a μ j).1.eval w * Real.cos (μ * w)
        + (hermiteLadder a μ j).2.eval w * Real.sin (μ * w)) := by
  induction j generalizing w with
  | zero =>
      simp [iteratedDeriv_zero, cosGaussWin, hermiteLadder]
  | succ n ih =>
      set P := (hermiteLadder a μ n).1 with hP
      set Q := (hermiteLadder a μ n).2 with hQ
      have hfun : iteratedDeriv n (cosGaussWin a μ) =
          fun w => Real.exp (-a * w ^ 2)
            * (P.eval w * Real.cos (μ * w) + Q.eval w * Real.sin (μ * w)) :=
        funext ih
      rw [iteratedDeriv_succ, hfun]
      have hExp : HasDerivAt (fun w : ℝ => Real.exp (-a * w ^ 2))
          (Real.exp (-a * w ^ 2) * (-a * (2 * w ^ 1))) w :=
        ((hasDerivAt_pow 2 w).const_mul (-a)).exp
      have hcosinner : HasDerivAt (fun w : ℝ => μ * w) μ w := by
        simpa using (hasDerivAt_id w).const_mul μ
      have hcos : HasDerivAt (fun w : ℝ => Real.cos (μ * w)) (-Real.sin (μ * w) * μ) w :=
        hcosinner.cos
      have hsin : HasDerivAt (fun w : ℝ => Real.sin (μ * w)) (Real.cos (μ * w) * μ) w :=
        hcosinner.sin
      have hP' : HasDerivAt (fun w : ℝ => P.eval w) (P.derivative.eval w) w := P.hasDerivAt w
      have hQ' : HasDerivAt (fun w : ℝ => Q.eval w) (Q.derivative.eval w) w := Q.hasDerivAt w
      have hPcos : HasDerivAt (fun w : ℝ => P.eval w * Real.cos (μ * w))
          (P.derivative.eval w * Real.cos (μ * w) + P.eval w * (-Real.sin (μ * w) * μ)) w :=
        hP'.mul hcos
      have hQsin : HasDerivAt (fun w : ℝ => Q.eval w * Real.sin (μ * w))
          (Q.derivative.eval w * Real.sin (μ * w) + Q.eval w * (Real.cos (μ * w) * μ)) w :=
        hQ'.mul hsin
      have hSum : HasDerivAt
          (fun w : ℝ => P.eval w * Real.cos (μ * w) + Q.eval w * Real.sin (μ * w))
          (P.derivative.eval w * Real.cos (μ * w) + P.eval w * (-Real.sin (μ * w) * μ) +
            (Q.derivative.eval w * Real.sin (μ * w) + Q.eval w * (Real.cos (μ * w) * μ))) w :=
        hPcos.add hQsin
      have hProd : HasDerivAt
          (fun w : ℝ => Real.exp (-a * w ^ 2)
            * (P.eval w * Real.cos (μ * w) + Q.eval w * Real.sin (μ * w)))
          (Real.exp (-a * w ^ 2) * (-a * (2 * w ^ 1)) *
              (P.eval w * Real.cos (μ * w) + Q.eval w * Real.sin (μ * w)) +
            Real.exp (-a * w ^ 2) *
              (P.derivative.eval w * Real.cos (μ * w) + P.eval w * (-Real.sin (μ * w) * μ) +
                (Q.derivative.eval w * Real.sin (μ * w) + Q.eval w * (Real.cos (μ * w) * μ)))) w :=
        hExp.mul hSum
      rw [hProd.deriv]
      show Real.exp (-a * w ^ 2) * (-a * (2 * w ^ 1)) *
            (P.eval w * Real.cos (μ * w) + Q.eval w * Real.sin (μ * w)) +
          Real.exp (-a * w ^ 2) *
            (P.derivative.eval w * Real.cos (μ * w) + P.eval w * (-Real.sin (μ * w) * μ) +
              (Q.derivative.eval w * Real.sin (μ * w) + Q.eval w * (Real.cos (μ * w) * μ))) =
        Real.exp (-a * w ^ 2) *
          ((Polynomial.C (-2 * a) * Polynomial.X * P + Polynomial.derivative P
              + Polynomial.C μ * Q).eval w * Real.cos (μ * w) +
            (Polynomial.C (-2 * a) * Polynomial.X * Q - Polynomial.C μ * P
              + Polynomial.derivative Q).eval w * Real.sin (μ * w))
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      ring

/-- The ladder's degree bound: `deg P_j, deg Q_j ≤ j`, exactly the docstring's
"`deg P, deg Q` increasing by `≤ 1` each step" claim, made precise. -/
private theorem hermiteLadder_natDegree_le (a μ : ℝ) (j : ℕ) :
    (hermiteLadder a μ j).1.natDegree ≤ j ∧ (hermiteLadder a μ j).2.natDegree ≤ j := by
  induction j with
  | zero => simp [hermiteLadder]
  | succ n ih =>
      obtain ⟨ihP, ihQ⟩ := ih
      set P := (hermiteLadder a μ n).1
      set Q := (hermiteLadder a μ n).2
      have hCX : (Polynomial.C (-2 * a) * Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by
        calc (Polynomial.C (-2 * a) * Polynomial.X : Polynomial ℝ).natDegree
            ≤ (Polynomial.C (-2 * a) : Polynomial ℝ).natDegree
                + (Polynomial.X : Polynomial ℝ).natDegree := Polynomial.natDegree_mul_le
          _ ≤ 0 + 1 := by
              gcongr
              · rw [Polynomial.natDegree_C]
              · exact Polynomial.natDegree_X_le
          _ = 1 := by norm_num
      have hCXP : (Polynomial.C (-2 * a) * Polynomial.X * P).natDegree ≤ n + 1 := by
        calc (Polynomial.C (-2 * a) * Polynomial.X * P).natDegree
            ≤ (Polynomial.C (-2 * a) * Polynomial.X : Polynomial ℝ).natDegree
                + P.natDegree := Polynomial.natDegree_mul_le
          _ ≤ 1 + n := add_le_add hCX ihP
          _ = n + 1 := by ring
      have hCXQ : (Polynomial.C (-2 * a) * Polynomial.X * Q).natDegree ≤ n + 1 := by
        calc (Polynomial.C (-2 * a) * Polynomial.X * Q).natDegree
            ≤ (Polynomial.C (-2 * a) * Polynomial.X : Polynomial ℝ).natDegree
                + Q.natDegree := Polynomial.natDegree_mul_le
          _ ≤ 1 + n := add_le_add hCX ihQ
          _ = n + 1 := by ring
      have hderivP : P.derivative.natDegree ≤ n + 1 :=
        (le_trans (Polynomial.natDegree_derivative_le P)
          (le_trans (Nat.sub_le _ _) ihP)).trans (by omega)
      have hderivQ : Q.derivative.natDegree ≤ n + 1 :=
        (le_trans (Polynomial.natDegree_derivative_le Q)
          (le_trans (Nat.sub_le _ _) ihQ)).trans (by omega)
      have hCmuQ : (Polynomial.C μ * Q).natDegree ≤ n + 1 := by
        calc (Polynomial.C μ * Q).natDegree
            ≤ (Polynomial.C μ : Polynomial ℝ).natDegree + Q.natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ 0 + n := by rw [Polynomial.natDegree_C]; omega
          _ ≤ n + 1 := by omega
      have hCmuP : (Polynomial.C μ * P).natDegree ≤ n + 1 := by
        calc (Polynomial.C μ * P).natDegree
            ≤ (Polynomial.C μ : Polynomial ℝ).natDegree + P.natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ 0 + n := by rw [Polynomial.natDegree_C]; omega
          _ ≤ n + 1 := by omega
      refine ⟨?_, ?_⟩
      · calc (Polynomial.C (-2 * a) * Polynomial.X * P + Polynomial.derivative P
              + Polynomial.C μ * Q).natDegree
            ≤ max (Polynomial.C (-2 * a) * Polynomial.X * P + Polynomial.derivative P).natDegree
                (Polynomial.C μ * Q).natDegree := Polynomial.natDegree_add_le _ _
          _ ≤ n + 1 := by
              apply max_le _ hCmuQ
              exact le_trans (Polynomial.natDegree_add_le _ _) (max_le hCXP hderivP)
      · calc (Polynomial.C (-2 * a) * Polynomial.X * Q - Polynomial.C μ * P
              + Polynomial.derivative Q).natDegree
            ≤ max (Polynomial.C (-2 * a) * Polynomial.X * Q - Polynomial.C μ * P).natDegree
                (Polynomial.derivative Q).natDegree := Polynomial.natDegree_add_le _ _
          _ ≤ n + 1 := by
              apply max_le _ hderivQ
              exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le hCXQ hCmuP)

/-- A polynomial of `natDegree ≤ n` is bounded, at every real point, by
`(sum of |coeff|) · (1 + |w|)^n` — the generic coefficient-sum envelope used
to turn the ladder's structural shape into a numeric bound. -/
private theorem Polynomial.abs_eval_le_of_natDegree_le (P : Polynomial ℝ) (n : ℕ)
    (hn : P.natDegree ≤ n) (w : ℝ) :
    |P.eval w| ≤ (∑ i ∈ Finset.range (n + 1), |P.coeff i|) * (1 + |w|) ^ n := by
  have hlt : P.natDegree < n + 1 := Nat.lt_succ_of_le hn
  rw [Polynomial.eval_eq_sum_range' hlt w]
  calc |∑ i ∈ Finset.range (n + 1), P.coeff i * w ^ i|
      ≤ ∑ i ∈ Finset.range (n + 1), |P.coeff i * w ^ i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (n + 1), |P.coeff i| * (1 + |w|) ^ n := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul, abs_pow]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        have hij : i ≤ n := by
          simpa using Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        calc |w| ^ i ≤ (1 + |w|) ^ i :=
              pow_le_pow_left₀ (abs_nonneg w) (by linarith [abs_nonneg w]) i
          _ ≤ (1 + |w|) ^ n := pow_le_pow_right₀ (by linarith [abs_nonneg w]) hij
    _ = (∑ i ∈ Finset.range (n + 1), |P.coeff i|) * (1 + |w|) ^ n := by rw [Finset.sum_mul]

private theorem iteratedDeriv_cosGaussWin_le (a μ : ℝ) (j : ℕ) (w : ℝ) :
    |iteratedDeriv j (cosGaussWin a μ) w| ≤
      Real.exp (-a * w ^ 2) *
        ((∑ i ∈ Finset.range (j + 1), |(hermiteLadder a μ j).1.coeff i|)
          + (∑ i ∈ Finset.range (j + 1), |(hermiteLadder a μ j).2.coeff i|))
        * (1 + |w|) ^ j := by
  obtain ⟨hPdeg, hQdeg⟩ := hermiteLadder_natDegree_le a μ j
  set P := (hermiteLadder a μ j).1
  set Q := (hermiteLadder a μ j).2
  rw [iteratedDeriv_cosGaussWin_eq]
  have hPbound := Polynomial.abs_eval_le_of_natDegree_le P j hPdeg w
  have hQbound := Polynomial.abs_eval_le_of_natDegree_le Q j hQdeg w
  calc |Real.exp (-a * w ^ 2) * (P.eval w * Real.cos (μ * w) + Q.eval w * Real.sin (μ * w))|
      = Real.exp (-a * w ^ 2) * |P.eval w * Real.cos (μ * w) + Q.eval w * Real.sin (μ * w)| := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    _ ≤ Real.exp (-a * w ^ 2) * (|P.eval w| * |Real.cos (μ * w)| + |Q.eval w| * |Real.sin (μ * w)|) := by
        gcongr
        calc |P.eval w * Real.cos (μ * w) + Q.eval w * Real.sin (μ * w)|
            ≤ |P.eval w * Real.cos (μ * w)| + |Q.eval w * Real.sin (μ * w)| := abs_add_le _ _
          _ = |P.eval w| * |Real.cos (μ * w)| + |Q.eval w| * |Real.sin (μ * w)| := by
              rw [abs_mul, abs_mul]
    _ ≤ Real.exp (-a * w ^ 2) * (|P.eval w| * 1 + |Q.eval w| * 1) := by
        gcongr
        · exact Real.abs_cos_le_one _
        · exact Real.abs_sin_le_one _
    _ = Real.exp (-a * w ^ 2) * (|P.eval w| + |Q.eval w|) := by ring
    _ ≤ Real.exp (-a * w ^ 2) *
          ((∑ i ∈ Finset.range (j + 1), |P.coeff i|) * (1 + |w|) ^ j
            + (∑ i ∈ Finset.range (j + 1), |Q.coeff i|) * (1 + |w|) ^ j) := by
        gcongr
    _ = Real.exp (-a * w ^ 2) *
          ((∑ i ∈ Finset.range (j + 1), |P.coeff i|) + (∑ i ∈ Finset.range (j + 1), |Q.coeff i|))
          * (1 + |w|) ^ j := by ring

end RH.Thesis

end

section

namespace RH.Thesis

open Real

/-- **Inner vanishing**: on the OPEN flat core `|w| < L/2 − δ` (strict, so
`Set.EqOn.iteratedDeriv_of_isOpen` applies — `taper_eq_one` itself only needs the non-strict
`≤`, so the strict hypothesis here is consumed via `le_of_lt`), every derivative of `taper L` of
order `n ≥ 1` vanishes: `taper L` is constant (`≡ 1`) on this open set. -/
private theorem taper_iteratedDeriv_eq_zero_of_lt (L w : ℝ) (n : ℕ) (hn : 1 ≤ n)
    (h : |w| < L / 2 - taperδ) : iteratedDeriv n (taper L) w = 0 := by
  have hopen : IsOpen {x : ℝ | |x| < L / 2 - taperδ} := isOpen_Iio.preimage continuous_abs
  have heq : Set.EqOn (taper L) (fun _ => (1 : ℝ)) {x : ℝ | |x| < L / 2 - taperδ} :=
    fun x hx => taper_eq_one L x (le_of_lt hx)
  have hderiv := heq.iteratedDeriv_of_isOpen hopen n
  rw [hderiv h, iteratedDeriv_const]
  simp [Nat.one_le_iff_ne_zero.mp hn]

/-- **Outer vanishing**: on the OPEN dead zone `L/2 < |w|`, every derivative of `taper L` of
order `n ≥ 1` vanishes: `taper L` is constant (`≡ 0`) on this open set. -/
private theorem taper_iteratedDeriv_eq_zero_of_gt (L w : ℝ) (n : ℕ) (hn : 1 ≤ n)
    (h : L / 2 < |w|) : iteratedDeriv n (taper L) w = 0 := by
  have hopen : IsOpen {x : ℝ | L / 2 < |x|} := isOpen_Ioi.preimage continuous_abs
  have heq : Set.EqOn (taper L) (fun _ => (0 : ℝ)) {x : ℝ | L / 2 < |x|} :=
    fun x hx => taper_support L x hx
  have hderiv := heq.iteratedDeriv_of_isOpen hopen n
  rw [hderiv h, iteratedDeriv_const]
  simp [Nat.one_le_iff_ne_zero.mp hn]

/-- **Combined statement**: every derivative of `taper L` of order `n ≥ 1` vanishes outside the
annulus `L/2 − δ ≤ |w| ≤ L/2` — i.e. `taper`'s derivatives are supported IN the annulus, exactly
the fact `AnnihilatorAssembly.lean`'s item (ii) needs to restrict the Leibniz expansion of
`iteratedDeriv (2k) taperWindow`'s cutoff-differentiated terms to that annulus. -/
private theorem taper_iteratedDeriv_eq_zero_of_not_mem_annulus (L w : ℝ) (n : ℕ) (hn : 1 ≤ n)
    (h : ¬ (L / 2 - taperδ ≤ |w| ∧ |w| ≤ L / 2)) : iteratedDeriv n (taper L) w = 0 := by
  rw [not_and_or, not_le, not_le] at h
  rcases h with h | h
  · exact taper_iteratedDeriv_eq_zero_of_lt L w n hn h
  · exact taper_iteratedDeriv_eq_zero_of_gt L w n hn h

end RH.Thesis

end

section

namespace RH.Thesis.TaperDrift

open MeasureTheory
open RH.Thesis.ExplicitFormulaWindows

private theorem cosGaussWin_contDiff (a μ : ℝ) {n : ℕ∞} : ContDiff ℝ n (cosGaussWin a μ) := by
  show ContDiff ℝ n (fun w => Real.exp (-a * w ^ 2) * Real.cos (μ * w))
  exact (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.pow 2))).mul
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))

/-- **The completing-the-square closed form on the whole line.**
`∫ e^{-a w²} e^{d w} dw = √(π/a) · e^{d²/(4a)}` — Mathlib's `integral_gaussian` transported
by the translation `w ↦ w − d/(2a)` (`integral_sub_right_eq_self`). -/
private theorem integral_gaussDrift_closed (a d : ℝ) (ha : 0 < a) :
    ∫ w : ℝ, Real.exp (-a * w ^ 2) * Real.exp (d * w)
      = Real.sqrt (Real.pi / a) * Real.exp (d ^ 2 / (4 * a)) := by
  have key : (fun w : ℝ => Real.exp (-a * w ^ 2) * Real.exp (d * w))
      = fun w : ℝ => Real.exp (d ^ 2 / (4 * a))
          * (fun u : ℝ => Real.exp (-a * u ^ 2)) (w - d / (2 * a)) := by
    funext w
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [key, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_sub_right_eq_self (fun u : ℝ => Real.exp (-a * u ^ 2)) (d / (2 * a)),
    integral_gaussian]
  ring

/-- **Explicit polynomial-vs-exponential bound**: `y^k ≤ (k!/β^k)·e^{β y}` for `y ≥ 0`,
`β > 0`. The explicit-constant form of the corpus's `exists_bound_pow_mul_exp_neg_mul`. -/
private theorem pow_le_factorial_div_pow_mul_exp (β : ℝ) (hβ : 0 < β) (k : ℕ) (y : ℝ) (hy : 0 ≤ y) :
    y ^ k ≤ (k.factorial : ℝ) / β ^ k * Real.exp (β * y) := by
  have hsum := Real.sum_le_exp_of_nonneg (mul_nonneg hβ.le hy) (k + 1)
  have hterm : (β * y) ^ k / (k.factorial : ℝ)
      ≤ ∑ i ∈ Finset.range (k + 1), (β * y) ^ i / (i.factorial : ℝ) := by
    refine Finset.single_le_sum (f := fun i => (β * y) ^ i / (i.factorial : ℝ)) ?_
      (Finset.self_mem_range_succ k)
    intro i _
    positivity
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hbk : (0 : ℝ) < β ^ k := pow_pos hβ k
  have h1 : (β * y) ^ k / (k.factorial : ℝ) ≤ Real.exp (β * y) := le_trans hterm hsum
  rw [div_le_iff₀ hfac] at h1
  rw [show (k.factorial : ℝ) / β ^ k * Real.exp (β * y)
      = ((k.factorial : ℝ) * Real.exp (β * y)) / β ^ k from by ring, le_div_iff₀ hbk]
  calc y ^ k * β ^ k = (β * y) ^ k := by rw [mul_pow]; ring
    _ ≤ Real.exp (β * y) * (k.factorial : ℝ) := h1
    _ = (k.factorial : ℝ) * Real.exp (β * y) := by ring

/-- `e^{β|w|} ≤ e^{βw} + e^{−βw}`: the two-sided split that turns the absorbed polynomial into
two drifted Gaussians (drifts `c + β` and `c − β`). -/
private theorem exp_mul_abs_le (β w : ℝ) :
    Real.exp (β * |w|) ≤ Real.exp (β * w) + Real.exp (β * (-w)) := by
  rcases abs_cases w with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
    linarith [Real.exp_pos (β * (-w))]
  · rw [h, show β * -w = β * (-w) from by ring]
    linarith [Real.exp_pos (β * w)]

/-- **The ladder's coefficient constant** at order `j`: the sum of the absolute values of the
coefficients of both components of `hermiteLadder a μ j`, i.e. exactly the constant appearing
in item (i)'s `iteratedDeriv_cosGaussWin_le`. Computable in `(a, μ, j)` by unrolling the
ladder recursion; never an opaque `∃C`. -/
private noncomputable def cgCoeff (a μ : ℝ) (j : ℕ) : ℝ :=
  (∑ i ∈ Finset.range (j + 1), |(hermiteLadder a μ j).1.coeff i|)
    + ∑ i ∈ Finset.range (j + 1), |(hermiteLadder a μ j).2.coeff i|

private theorem cgCoeff_nonneg (a μ : ℝ) (j : ℕ) : 0 ≤ cgCoeff a μ j :=
  add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-- Item (i)'s envelope, restated through `cgCoeff`. -/
private theorem abs_iteratedDeriv_cosGaussWin_le (a μ : ℝ) (j : ℕ) (w : ℝ) :
    |iteratedDeriv j (cosGaussWin a μ) w|
      ≤ Real.exp (-a * w ^ 2) * cgCoeff a μ j * (1 + |w|) ^ j :=
  iteratedDeriv_cosGaussWin_le a μ j w

/-- **The main (whole-line) constant.** `cgCoeff a μ k · (k!/β^k) · e^β · √(π/a) ·
(e^{(c+β)²/(4a)} + e^{(c−β)²/(4a)})`: the completed square, exact in the Gaussian rate,
with the free absorption parameter `β > 0` exposed for item (v) (take `β ∝ a`). -/
private noncomputable def mainConst (a μ c β : ℝ) (k : ℕ) : ℝ :=
  cgCoeff a μ k * ((k.factorial : ℝ) / β ^ k) * Real.exp β * Real.sqrt (Real.pi / a)
    * (Real.exp ((c + β) ^ 2 / (4 * a)) + Real.exp ((c - β) ^ 2 / (4 * a)))

/-- **The annulus (cutoff-leg) constant.** The `L`-decaying remainder: the ladder/taper
coefficient sum over the differentiated-taper terms, times the Gaussian evaluated AT the
support radius `e^{-a(L/2−δ)²}`, times the annulus's polynomial and drift tolls
`(1+L/2)^k · e^{|c|L/2}`. The quadratic-in-`L` Gaussian suppression beats both tolls — this is
precisely the `exp(K·L)` toll the economy route pays and this route does not. -/
private noncomputable def annulusConst (a μ c L : ℝ) (k : ℕ) (Mt : ℕ → ℝ) : ℝ :=
  (∑ i ∈ Finset.range k, (k.choose i : ℝ) * cgCoeff a μ i * Mt (k - i))
    * (Real.exp (-a * (L / 2 - taperδ) ^ 2) * (1 + L / 2) ^ k * Real.exp (|c| * (L / 2)))

private theorem annulusConst_nonneg (a μ c L : ℝ) (k : ℕ) (Mt : ℕ → ℝ) (hMt0 : ∀ n, 0 ≤ Mt n)
    (hL : 0 ≤ L) : 0 ≤ annulusConst a μ c L k Mt := by
  unfold annulusConst
  have h1 : 0 ≤ ∑ i ∈ Finset.range k, (k.choose i : ℝ) * cgCoeff a μ i * Mt (k - i) := by
    refine Finset.sum_nonneg fun i _ => ?_
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (cgCoeff_nonneg a μ i)) (hMt0 _)
  have h2 : (0 : ℝ) ≤ 1 + L / 2 := by linarith
  positivity

/-- **The dominating function.** `mainConst`'s integrand plus the annulus indicators. -/
private noncomputable def domFun (a μ c β L : ℝ) (k : ℕ) (Mt : ℕ → ℝ) : ℝ → ℝ := fun w =>
  cgCoeff a μ k * ((k.factorial : ℝ) / β ^ k) * Real.exp β
      * (Real.exp (-a * w ^ 2) * Real.exp ((c + β) * w)
        + Real.exp (-a * w ^ 2) * Real.exp ((c - β) * w))
    + ((Set.Icc (L / 2 - taperδ) (L / 2)).indicator (fun _ => annulusConst a μ c L k Mt) w
      + (Set.Icc (-(L / 2)) (-(L / 2 - taperδ))).indicator
          (fun _ => annulusConst a μ c L k Mt) w)

private theorem integrable_domFun (a μ c β L : ℝ) (k : ℕ) (Mt : ℕ → ℝ) (ha : 0 < a) :
    Integrable (domFun a μ c β L k Mt) := by
  have hg : Integrable (fun w : ℝ => Real.exp (-a * w ^ 2) * Real.exp ((c + β) * w)
      + Real.exp (-a * w ^ 2) * Real.exp ((c - β) * w)) :=
    (integrable_gaussTail a ha (c + β)).add (integrable_gaussTail a ha (c - β))
  have hi1 : Integrable (fun w : ℝ =>
      (Set.Icc (L / 2 - taperδ) (L / 2)).indicator (fun _ => annulusConst a μ c L k Mt) w) :=
    (integrable_indicator_iff measurableSet_Icc).mpr continuous_const.integrableOn_Icc
  have hi2 : Integrable (fun w : ℝ =>
      (Set.Icc (-(L / 2)) (-(L / 2 - taperδ))).indicator
        (fun _ => annulusConst a μ c L k Mt) w) :=
    (integrable_indicator_iff measurableSet_Icc).mpr continuous_const.integrableOn_Icc
  exact (hg.const_mul _).add (hi1.add hi2)

/-- **The dominating function's integral, in closed form**: the main term is the completed
square (`integral_gaussDrift_closed`, exact), the remainder is the annulus constant times the
annulus's measure `2δ` (exactly, via `Real.volume_real_Icc` — the two components of the annulus
each have length `δ`). -/
private theorem integral_domFun (a μ c β L : ℝ) (k : ℕ) (Mt : ℕ → ℝ) (ha : 0 < a) :
    ∫ w : ℝ, domFun a μ c β L k Mt w
      = mainConst a μ c β k + 2 * taperδ * annulusConst a μ c L k Mt := by
  have hg1 : Integrable (fun w : ℝ => Real.exp (-a * w ^ 2) * Real.exp ((c + β) * w)) :=
    integrable_gaussTail a ha (c + β)
  have hg2 : Integrable (fun w : ℝ => Real.exp (-a * w ^ 2) * Real.exp ((c - β) * w)) :=
    integrable_gaussTail a ha (c - β)
  have hg : Integrable (fun w : ℝ => Real.exp (-a * w ^ 2) * Real.exp ((c + β) * w)
      + Real.exp (-a * w ^ 2) * Real.exp ((c - β) * w)) := hg1.add hg2
  have hi1 : Integrable (fun w : ℝ =>
      (Set.Icc (L / 2 - taperδ) (L / 2)).indicator (fun _ => annulusConst a μ c L k Mt) w) :=
    (integrable_indicator_iff measurableSet_Icc).mpr continuous_const.integrableOn_Icc
  have hi2 : Integrable (fun w : ℝ =>
      (Set.Icc (-(L / 2)) (-(L / 2 - taperδ))).indicator
        (fun _ => annulusConst a μ c L k Mt) w) :=
    (integrable_indicator_iff measurableSet_Icc).mpr continuous_const.integrableOn_Icc
  have step1 : ∫ w : ℝ, domFun a μ c β L k Mt w
      = (∫ w : ℝ, cgCoeff a μ k * ((k.factorial : ℝ) / β ^ k) * Real.exp β
            * (Real.exp (-a * w ^ 2) * Real.exp ((c + β) * w)
              + Real.exp (-a * w ^ 2) * Real.exp ((c - β) * w)))
        + ∫ w : ℝ,
            ((Set.Icc (L / 2 - taperδ) (L / 2)).indicator
                (fun _ => annulusConst a μ c L k Mt) w
              + (Set.Icc (-(L / 2)) (-(L / 2 - taperδ))).indicator
                  (fun _ => annulusConst a μ c L k Mt) w) :=
    MeasureTheory.integral_add (hg.const_mul _) (hi1.add hi2)
  have step2 : (∫ w : ℝ, cgCoeff a μ k * ((k.factorial : ℝ) / β ^ k) * Real.exp β
        * (Real.exp (-a * w ^ 2) * Real.exp ((c + β) * w)
          + Real.exp (-a * w ^ 2) * Real.exp ((c - β) * w)))
      = cgCoeff a μ k * ((k.factorial : ℝ) / β ^ k) * Real.exp β
        * ((∫ w : ℝ, Real.exp (-a * w ^ 2) * Real.exp ((c + β) * w))
          + ∫ w : ℝ, Real.exp (-a * w ^ 2) * Real.exp ((c - β) * w)) := by
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add hg1 hg2]
  have step3 : (∫ w : ℝ,
        ((Set.Icc (L / 2 - taperδ) (L / 2)).indicator (fun _ => annulusConst a μ c L k Mt) w
          + (Set.Icc (-(L / 2)) (-(L / 2 - taperδ))).indicator
              (fun _ => annulusConst a μ c L k Mt) w))
      = (∫ w : ℝ,
            (Set.Icc (L / 2 - taperδ) (L / 2)).indicator (fun _ => annulusConst a μ c L k Mt) w)
        + ∫ w : ℝ, (Set.Icc (-(L / 2)) (-(L / 2 - taperδ))).indicator
            (fun _ => annulusConst a μ c L k Mt) w :=
    MeasureTheory.integral_add hi1 hi2
  have hval1 : ∫ w : ℝ,
      (Set.Icc (L / 2 - taperδ) (L / 2)).indicator (fun _ => annulusConst a μ c L k Mt) w
        = taperδ * annulusConst a μ c L k Mt := by
    rw [MeasureTheory.integral_indicator measurableSet_Icc, MeasureTheory.setIntegral_const,
      Real.volume_real_Icc, show L / 2 - (L / 2 - taperδ) = taperδ from by ring,
      max_eq_left taperδ_pos.le, smul_eq_mul]
  have hval2 : ∫ w : ℝ,
      (Set.Icc (-(L / 2)) (-(L / 2 - taperδ))).indicator (fun _ => annulusConst a μ c L k Mt) w
        = taperδ * annulusConst a μ c L k Mt := by
    rw [MeasureTheory.integral_indicator measurableSet_Icc, MeasureTheory.setIntegral_const,
      Real.volume_real_Icc, show -(L / 2 - taperδ) - -(L / 2) = taperδ from by ring,
      max_eq_left taperδ_pos.le, smul_eq_mul]
  rw [step1, step2, step3, hval1, hval2, integral_gaussDrift_closed a (c + β) ha,
    integral_gaussDrift_closed a (c - β) ha]
  unfold mainConst
  ring

/-- **The pointwise bound**, the mathematical heart of item (iii): the Leibniz expansion of
`iteratedDeriv k (taperWindow a μ x hx)`, split into

* the `i = k` term (`taper` undifferentiated, `|taper| ≤ 1`), dominated on the WHOLE line by
  item (i)'s envelope with the polynomial absorbed by `pow_le_factorial_div_pow_mul_exp` and
  the drift split `e^{β|w|} ≤ e^{βw} + e^{−βw}` — this is where completing the square happens;
* the `i < k` terms, which by item (ii) vanish off the annulus and on it are bounded by the
  Gaussian's value AT the support radius, `e^{-a(L/2−δ)²}`.
-/
private theorem abs_iteratedDeriv_taperWindow_mul_exp_le
    (a μ c β : ℝ) (k : ℕ) (x : ℝ) (hx : 1 < x)
    (ha : 0 < a) (hβ : 0 < β) (hL : 2 * taperδ ≤ Real.log x)
    (Mt : ℕ → ℝ) (hMt0 : ∀ n, 0 ≤ Mt n)
    (hMt : ∀ (n : ℕ) (K w : ℝ), |iteratedDeriv n (taper K) w| ≤ Mt n) (w : ℝ) :
    |iteratedDeriv k (taperWindow a μ x hx) w| * Real.exp (c * w)
      ≤ domFun a μ c β (Real.log x) k Mt w := by
  set L : ℝ := Real.log x with hLdef
  have hδ : (0 : ℝ) < taperδ := taperδ_pos
  have hcore : 0 ≤ L / 2 - taperδ := by linarith
  have hL0 : (0 : ℝ) ≤ L := by linarith
  set A : ℝ := annulusConst a μ c L k Mt with hAdef
  have hA0 : 0 ≤ A := annulusConst_nonneg a μ c L k Mt hMt0 hL0
  -- Leibniz (Mathlib's product rule stated directly for `iteratedDeriv` on a field)
  have hleib : iteratedDeriv k (taperWindow a μ x hx) w
      = ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * iteratedDeriv i (cosGaussWin a μ) w
          * iteratedDeriv (k - i) (taper L) w :=
    iteratedDeriv_fun_mul (cosGaussWin_contDiff a μ).contDiffAt (taper_contDiff L).contDiffAt
  have habs : |iteratedDeriv k (taperWindow a μ x hx) w|
      ≤ (∑ i ∈ Finset.range k, (k.choose i : ℝ) * |iteratedDeriv i (cosGaussWin a μ) w|
            * |iteratedDeriv (k - i) (taper L) w|)
        + |iteratedDeriv k (cosGaussWin a μ) w| * |taper L w| := by
    rw [hleib, Finset.sum_range_succ]
    refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
    · refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul, abs_mul, Nat.abs_cast]
    · rw [Nat.choose_self, Nat.sub_self, iteratedDeriv_zero, Nat.cast_one, one_mul, abs_mul]
  -- the main (whole-line) term: completing the square
  have hmain : |iteratedDeriv k (cosGaussWin a μ) w| * |taper L w| * Real.exp (c * w)
      ≤ cgCoeff a μ k * ((k.factorial : ℝ) / β ^ k) * Real.exp β
          * (Real.exp (-a * w ^ 2) * Real.exp ((c + β) * w)
            + Real.exp (-a * w ^ 2) * Real.exp ((c - β) * w)) := by
    have htap1 : |taper L w| ≤ 1 := by
      rw [abs_of_nonneg (taper_nonneg L w)]; exact taper_le_one L w
    have henv := abs_iteratedDeriv_cosGaussWin_le a μ k w
    have hy : (0 : ℝ) ≤ 1 + |w| := by positivity
    have hfacnn : (0 : ℝ) ≤ (k.factorial : ℝ) / β ^ k := by positivity
    have hXnn : (0 : ℝ) ≤ Real.exp (-a * w ^ 2) * cgCoeff a μ k * (1 + |w|) ^ k :=
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (cgCoeff_nonneg a μ k)) (pow_nonneg hy k)
    have hpoly : (1 + |w|) ^ k
        ≤ (k.factorial : ℝ) / β ^ k * Real.exp β * (Real.exp (β * w) + Real.exp (β * (-w))) := by
      have hp := pow_le_factorial_div_pow_mul_exp β hβ k (1 + |w|) hy
      have hsplit : Real.exp (β * (1 + |w|)) = Real.exp β * Real.exp (β * |w|) := by
        rw [← Real.exp_add]; congr 1; ring
      calc (1 + |w|) ^ k ≤ (k.factorial : ℝ) / β ^ k * Real.exp (β * (1 + |w|)) := hp
        _ = (k.factorial : ℝ) / β ^ k * (Real.exp β * Real.exp (β * |w|)) := by rw [hsplit]
        _ ≤ (k.factorial : ℝ) / β ^ k
              * (Real.exp β * (Real.exp (β * w) + Real.exp (β * (-w)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (exp_mul_abs_le β w) (Real.exp_pos β).le) hfacnn
        _ = (k.factorial : ℝ) / β ^ k * Real.exp β
              * (Real.exp (β * w) + Real.exp (β * (-w))) := by ring
    have e1 : Real.exp (β * w) * Real.exp (c * w) = Real.exp ((c + β) * w) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (β * (-w)) * Real.exp (c * w) = Real.exp ((c - β) * w) := by
      rw [← Real.exp_add]; congr 1; ring
    calc |iteratedDeriv k (cosGaussWin a μ) w| * |taper L w| * Real.exp (c * w)
        ≤ (Real.exp (-a * w ^ 2) * cgCoeff a μ k * (1 + |w|) ^ k) * 1 * Real.exp (c * w) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul henv htap1 (abs_nonneg _) hXnn) (Real.exp_pos _).le
      _ = (cgCoeff a μ k * Real.exp (-a * w ^ 2)) * (1 + |w|) ^ k * Real.exp (c * w) := by ring
      _ ≤ (cgCoeff a μ k * Real.exp (-a * w ^ 2))
            * ((k.factorial : ℝ) / β ^ k * Real.exp β
              * (Real.exp (β * w) + Real.exp (β * (-w)))) * Real.exp (c * w) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpoly
              (mul_nonneg (cgCoeff_nonneg a μ k) (Real.exp_pos _).le))
            (Real.exp_pos _).le
      _ = cgCoeff a μ k * ((k.factorial : ℝ) / β ^ k) * Real.exp β
            * (Real.exp (-a * w ^ 2) * (Real.exp (β * w) * Real.exp (c * w))
              + Real.exp (-a * w ^ 2) * (Real.exp (β * (-w)) * Real.exp (c * w))) := by ring
      _ = cgCoeff a μ k * ((k.factorial : ℝ) / β ^ k) * Real.exp β
            * (Real.exp (-a * w ^ 2) * Real.exp ((c + β) * w)
              + Real.exp (-a * w ^ 2) * Real.exp ((c - β) * w)) := by rw [e1, e2]
  -- the annulus (cutoff-leg) terms
  have hann : (∑ i ∈ Finset.range k, (k.choose i : ℝ) * |iteratedDeriv i (cosGaussWin a μ) w|
          * |iteratedDeriv (k - i) (taper L) w|) * Real.exp (c * w)
      ≤ (Set.Icc (L / 2 - taperδ) (L / 2)).indicator (fun _ => A) w
        + (Set.Icc (-(L / 2)) (-(L / 2 - taperδ))).indicator (fun _ => A) w := by
    have hind1 : 0 ≤ (Set.Icc (L / 2 - taperδ) (L / 2)).indicator (fun _ => A) w :=
      Set.indicator_nonneg (fun _ _ => hA0) w
    have hind2 : 0 ≤ (Set.Icc (-(L / 2)) (-(L / 2 - taperδ))).indicator (fun _ => A) w :=
      Set.indicator_nonneg (fun _ _ => hA0) w
    by_cases hmem : L / 2 - taperδ ≤ |w| ∧ |w| ≤ L / 2
    · -- ON the annulus: the Gaussian is already `e^{-a(L/2−δ)²}`-small there
      have hgeq : A ≤ (Set.Icc (L / 2 - taperδ) (L / 2)).indicator (fun _ => A) w
          + (Set.Icc (-(L / 2)) (-(L / 2 - taperδ))).indicator (fun _ => A) w := by
        rcases le_or_gt 0 w with hw | hw
        · have hmem1 : w ∈ Set.Icc (L / 2 - taperδ) (L / 2) := by
            rw [abs_of_nonneg hw] at hmem; exact ⟨hmem.1, hmem.2⟩
          rw [Set.indicator_of_mem hmem1]
          linarith
        · have hmem2 : w ∈ Set.Icc (-(L / 2)) (-(L / 2 - taperδ)) := by
            rw [abs_of_neg hw] at hmem
            exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
          rw [Set.indicator_of_mem hmem2]
          linarith
      refine le_trans ?_ hgeq
      have hsq : (L / 2 - taperδ) ^ 2 ≤ w ^ 2 := by
        have h := pow_le_pow_left₀ hcore hmem.1 2
        rwa [sq_abs] at h
      have hexp : Real.exp (-a * w ^ 2) ≤ Real.exp (-a * (L / 2 - taperδ) ^ 2) := by
        apply Real.exp_le_exp.mpr
        nlinarith [mul_le_mul_of_nonneg_left hsq ha.le]
      have hdrift : Real.exp (c * w) ≤ Real.exp (|c| * (L / 2)) := by
        apply Real.exp_le_exp.mpr
        calc c * w ≤ |c * w| := le_abs_self _
          _ = |c| * |w| := abs_mul c w
          _ ≤ |c| * (L / 2) := mul_le_mul_of_nonneg_left hmem.2 (abs_nonneg c)
      have hEnn : (0 : ℝ) ≤ Real.exp (-a * (L / 2 - taperδ) ^ 2) * (1 + L / 2) ^ k :=
        mul_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith) k)
      have hpoly : ∀ i : ℕ, i ≤ k → (1 + |w|) ^ i ≤ (1 + L / 2) ^ k := by
        intro i hik
        have h1 : 1 + |w| ≤ 1 + L / 2 := by linarith [hmem.2]
        have h2 : (1 : ℝ) ≤ 1 + L / 2 := by linarith
        calc (1 + |w|) ^ i ≤ (1 + L / 2) ^ i := pow_le_pow_left₀ (by positivity) h1 i
          _ ≤ (1 + L / 2) ^ k := pow_le_pow_right₀ h2 hik
      have hterm : ∀ i ∈ Finset.range k,
          (k.choose i : ℝ) * |iteratedDeriv i (cosGaussWin a μ) w|
              * |iteratedDeriv (k - i) (taper L) w|
            ≤ (k.choose i : ℝ) * cgCoeff a μ i * Mt (k - i)
              * (Real.exp (-a * (L / 2 - taperδ) ^ 2) * (1 + L / 2) ^ k) := by
        intro i hi
        have hik : i < k := Finset.mem_range.mp hi
        have hcg : |iteratedDeriv i (cosGaussWin a μ) w|
            ≤ cgCoeff a μ i * (Real.exp (-a * (L / 2 - taperδ) ^ 2) * (1 + L / 2) ^ k) := by
          calc |iteratedDeriv i (cosGaussWin a μ) w|
              ≤ Real.exp (-a * w ^ 2) * cgCoeff a μ i * (1 + |w|) ^ i :=
                abs_iteratedDeriv_cosGaussWin_le a μ i w
            _ ≤ Real.exp (-a * (L / 2 - taperδ) ^ 2) * cgCoeff a μ i * (1 + L / 2) ^ k :=
                mul_le_mul (mul_le_mul_of_nonneg_right hexp (cgCoeff_nonneg a μ i))
                  (hpoly i (le_of_lt hik)) (pow_nonneg (by positivity) i)
                  (mul_nonneg (Real.exp_pos _).le (cgCoeff_nonneg a μ i))
            _ = cgCoeff a μ i * (Real.exp (-a * (L / 2 - taperδ) ^ 2) * (1 + L / 2) ^ k) := by
                ring
        have htap : |iteratedDeriv (k - i) (taper L) w| ≤ Mt (k - i) := hMt _ _ _
        calc (k.choose i : ℝ) * |iteratedDeriv i (cosGaussWin a μ) w|
              * |iteratedDeriv (k - i) (taper L) w|
            ≤ (k.choose i : ℝ)
                * (cgCoeff a μ i * (Real.exp (-a * (L / 2 - taperδ) ^ 2) * (1 + L / 2) ^ k))
                * Mt (k - i) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hcg (Nat.cast_nonneg _)) htap (abs_nonneg _)
                (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (cgCoeff_nonneg a μ i) hEnn))
          _ = (k.choose i : ℝ) * cgCoeff a μ i * Mt (k - i)
                * (Real.exp (-a * (L / 2 - taperδ) ^ 2) * (1 + L / 2) ^ k) := by ring
      have hsumnn : (0 : ℝ) ≤ ∑ i ∈ Finset.range k, (k.choose i : ℝ) * cgCoeff a μ i * Mt (k - i)
          * (Real.exp (-a * (L / 2 - taperδ) ^ 2) * (1 + L / 2) ^ k) := by
        refine Finset.sum_nonneg fun i _ => ?_
        exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (cgCoeff_nonneg a μ i))
          (hMt0 _)) hEnn
      calc (∑ i ∈ Finset.range k, (k.choose i : ℝ) * |iteratedDeriv i (cosGaussWin a μ) w|
              * |iteratedDeriv (k - i) (taper L) w|) * Real.exp (c * w)
          ≤ (∑ i ∈ Finset.range k, (k.choose i : ℝ) * cgCoeff a μ i * Mt (k - i)
              * (Real.exp (-a * (L / 2 - taperδ) ^ 2) * (1 + L / 2) ^ k)) * Real.exp (c * w) :=
            mul_le_mul_of_nonneg_right (Finset.sum_le_sum hterm) (Real.exp_pos _).le
        _ ≤ (∑ i ∈ Finset.range k, (k.choose i : ℝ) * cgCoeff a μ i * Mt (k - i)
              * (Real.exp (-a * (L / 2 - taperδ) ^ 2) * (1 + L / 2) ^ k))
              * Real.exp (|c| * (L / 2)) := mul_le_mul_of_nonneg_left hdrift hsumnn
        _ = (∑ i ∈ Finset.range k, (k.choose i : ℝ) * cgCoeff a μ i * Mt (k - i))
              * (Real.exp (-a * (L / 2 - taperδ) ^ 2) * (1 + L / 2) ^ k
                * Real.exp (|c| * (L / 2))) := by
            rw [← Finset.sum_mul]; ring
        _ = A := by rw [hAdef]; unfold annulusConst; ring
    · -- OFF the annulus: item (ii) kills every differentiated-taper term
      have hzero : ∀ i ∈ Finset.range k, (k.choose i : ℝ) * |iteratedDeriv i (cosGaussWin a μ) w|
          * |iteratedDeriv (k - i) (taper L) w| = 0 := by
        intro i hi
        have hik : i < k := Finset.mem_range.mp hi
        have h1 : 1 ≤ k - i := by omega
        rw [taper_iteratedDeriv_eq_zero_of_not_mem_annulus L w (k - i) h1 hmem]
        simp
      rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero, zero_mul]
      linarith
  -- assemble
  unfold domFun
  calc |iteratedDeriv k (taperWindow a μ x hx) w| * Real.exp (c * w)
      ≤ ((∑ i ∈ Finset.range k, (k.choose i : ℝ) * |iteratedDeriv i (cosGaussWin a μ) w|
            * |iteratedDeriv (k - i) (taper L) w|)
          + |iteratedDeriv k (cosGaussWin a μ) w| * |taper L w|) * Real.exp (c * w) :=
        mul_le_mul_of_nonneg_right habs (Real.exp_pos _).le
    _ = |iteratedDeriv k (cosGaussWin a μ) w| * |taper L w| * Real.exp (c * w)
        + (∑ i ∈ Finset.range k, (k.choose i : ℝ) * |iteratedDeriv i (cosGaussWin a μ) w|
            * |iteratedDeriv (k - i) (taper L) w|) * Real.exp (c * w) := by ring
    _ ≤ _ := add_le_add hmain hann

/-- **H3e item (iii): the completing-the-square `L¹` bound** on the taper window's `k`-th
iterated derivative against the drift-tilted amplitude `e^{c·w}`.

Every constant is a formula: `mainConst a μ c β k` in `(a, μ, c, β, k)` and
`annulusConst a μ c (log x) k Mt` in `(a, μ, c, log x, k, Mt)`, with `Mt` an explicit
hypothesis (item (iv)'s `L`-uniform taper-derivative family, supplied by
`taper_iteratedDeriv_uniform_bound`; it depends on the derivative ORDER alone).

Only the dominating function's integrability is used (`integral_mono_of_nonneg`), so no
integrability hypothesis on the left-hand integrand is needed. -/
private theorem integral_abs_iteratedDeriv_taperWindow_mul_exp_le
    (a μ c β : ℝ) (k : ℕ) (x : ℝ) (hx : 1 < x)
    (ha : 0 < a) (hβ : 0 < β) (hL : 2 * taperδ ≤ Real.log x)
    (Mt : ℕ → ℝ) (hMt0 : ∀ n, 0 ≤ Mt n)
    (hMt : ∀ (n : ℕ) (K w : ℝ), |iteratedDeriv n (taper K) w| ≤ Mt n) :
    ∫ w : ℝ, |iteratedDeriv k (taperWindow a μ x hx) w| * Real.exp (c * w)
      ≤ mainConst a μ c β k + 2 * taperδ * annulusConst a μ c (Real.log x) k Mt := by
  calc ∫ w : ℝ, |iteratedDeriv k (taperWindow a μ x hx) w| * Real.exp (c * w)
      ≤ ∫ w : ℝ, domFun a μ c β (Real.log x) k Mt w :=
        MeasureTheory.integral_mono_of_nonneg
          (Filter.Eventually.of_forall
            fun w => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
          (integrable_domFun a μ c β (Real.log x) k Mt ha)
          (Filter.Eventually.of_forall
            (abs_iteratedDeriv_taperWindow_mul_exp_le a μ c β k x hx ha hβ hL Mt hMt0 hMt))
    _ = mainConst a μ c β k + 2 * taperδ * annulusConst a μ c (Real.log x) k Mt :=
        integral_domFun a μ c β (Real.log x) k Mt ha

/-- Item (iv)'s taper-derivative family, packaged as ONE function of the derivative order,
with the existential quantifier in FRONT of every analytic parameter (`a`, `μ`, `c`, `β`, and
the level `L = log x`): `taper_iteratedDeriv_bounded`'s bound genuinely cannot depend on them,
which is exactly the property `KnifeT2Pow.mellinWindow_decay_uniform_pow`'s `∃C` lacks. -/
private theorem taper_iteratedDeriv_uniform_bound :
    ∃ Mt : ℕ → ℝ, (∀ n, 0 ≤ Mt n) ∧
      ∀ (n : ℕ) (L w : ℝ), |iteratedDeriv n (taper L) w| ≤ Mt n := by
  choose M hM0 hM using taper_iteratedDeriv_bounded
  exact ⟨M, hM0, fun n L w => by simpa [Real.norm_eq_abs] using hM n L w⟩

/-- `‖mellinWindow g ρ‖` is bounded by the drift-tilted `L¹` norm of `g` at drift
`c = ρ.re − ½` — unconditional (`norm_integral_le_integral_norm` needs no integrability). -/
private theorem norm_mellinWindow_le_integral_abs_mul_exp (g : ℝ → ℝ) (ρ : ℂ) :
    ‖mellinWindow g ρ‖ ≤ ∫ w : ℝ, |g w| * Real.exp ((ρ.re - 1 / 2) * w) := by
  unfold mellinWindow
  refine le_trans (MeasureTheory.norm_integral_le_integral_norm _) (le_of_eq ?_)
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards with w
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re]

/-- **Item (iii) in Mellin form**: the taper window's `k`-th derivative has window transform
bounded, at every `ρ`, by the SAME two explicit constants, at drift `c = ρ.re − ½`. This is the
shape the `2k`-fold multiplier route consumes: no `∃C`, and the `a`-rate `e^{(ρ.re−½±β)²/(4a)}`
is on the page. -/
private theorem norm_mellinWindow_iteratedDeriv_taperWindow_le
    (a μ β : ℝ) (k : ℕ) (x : ℝ) (hx : 1 < x) (ρ : ℂ)
    (ha : 0 < a) (hβ : 0 < β) (hL : 2 * taperδ ≤ Real.log x)
    (Mt : ℕ → ℝ) (hMt0 : ∀ n, 0 ≤ Mt n)
    (hMt : ∀ (n : ℕ) (K w : ℝ), |iteratedDeriv n (taper K) w| ≤ Mt n) :
    ‖mellinWindow (iteratedDeriv k (taperWindow a μ x hx)) ρ‖
      ≤ mainConst a μ (ρ.re - 1 / 2) β k
        + 2 * taperδ * annulusConst a μ (ρ.re - 1 / 2) (Real.log x) k Mt :=
  le_trans (norm_mellinWindow_le_integral_abs_mul_exp _ ρ)
    (integral_abs_iteratedDeriv_taperWindow_mul_exp_le a μ (ρ.re - 1 / 2) β k x hx ha hβ hL
      Mt hMt0 hMt)

end RH.Thesis.TaperDrift

end

section

namespace RH.Thesis

open Complex Real MeasureTheory
open RH.Thesis.ExplicitFormulaWindows RH.Thesis.Xi

/-- The resonant exponential `E₀ := exp((σ₀²−δ²)/(4a))` (`δ = detuning ρ₀ a`) — the
DOMINANT term in `KnifeConstruction.detuned_phase_dominant`'s proof, named. -/
private noncomputable def marginE0 (ρ₀ : ℂ) (a : ℝ) : ℝ :=
  Real.exp (((ρ₀.re - 1 / 2) ^ 2 - (detuning ρ₀ a) ^ 2) / (4 * a))

/-- The off-resonant exponential `E₊ := exp((σ₀²−ν²)/(4a))` (`ν = 2·ρ₀.im − δ`). -/
private noncomputable def marginEplus (ρ₀ : ℂ) (a : ℝ) : ℝ :=
  Real.exp (((ρ₀.re - 1 / 2) ^ 2 - (2 * ρ₀.im - detuning ρ₀ a) ^ 2) / (4 * a))

/-- The `mellinWindow` Gaussian prefactor `√(π/a)/2`. -/
private noncomputable def marginP (a : ℝ) : ℝ := Real.sqrt (Real.pi / a) / 2

/-- **The uncut resonant margin, dressed, plus the individual `|Re|`/`|Im|` bounds
the final assembly's cross terms need** (packaged together so the one
`mellinWindow_gaussCos_re/_im` + `resonant_arg_eq` rewrite is not re-derived three
times). Stands on `KnifeT34.gaussCos_resonant_dominant_margin` (the quantitative
SIZE bound on the two-Gaussian sum) dressed by the `mellinWindow_gaussCos_re/_im`
closed forms (`KnifeConstruction.lean` Phase 5) at the resonant frequency
`μ = resFreq ρ₀ a`, with `resonant_arg_eq` killing the non-dominant term's phase. -/
private theorem mellinWindow_cosGaussWin_margin_and_bounds (ρ₀ : ℂ) (hσ : ρ₀.re ≠ 1 / 2)
    (hγ : ρ₀.im ≠ 0) (a : ℝ) (ha : 0 < a) (haT : a < tunedWidth ρ₀ / 2)
    (haγ : a ≤ ρ₀.im ^ 2 / (2 * Real.log 2)) :
    marginP a ^ 2 * (marginE0 ρ₀ a * (marginE0 ρ₀ a - 2 * marginEplus ρ₀ a))
        ≤ (mellinWindow (cosGaussWin a (resFreq ρ₀ a)) ρ₀).im ^ 2
          - (mellinWindow (cosGaussWin a (resFreq ρ₀ a)) ρ₀).re ^ 2
      ∧ |(mellinWindow (cosGaussWin a (resFreq ρ₀ a)) ρ₀).re| ≤ marginP a * marginEplus ρ₀ a
      ∧ |(mellinWindow (cosGaussWin a (resFreq ρ₀ a)) ρ₀).im|
          ≤ marginP a * (marginEplus ρ₀ a + marginE0 ρ₀ a) := by
  have hre := mellinWindow_gaussCos_re a ha (resFreq ρ₀ a) ρ₀
  have him := mellinWindow_gaussCos_im a ha (resFreq ρ₀ a) ρ₀
  rw [resonant_arg_eq ρ₀ hσ a ha] at hre him
  rw [Real.cos_pi_div_two] at hre
  rw [Real.sin_pi_div_two] at him
  rw [mul_zero, add_zero] at hre
  rw [mul_one] at him
  have hνeq : ρ₀.im + resFreq ρ₀ a = 2 * ρ₀.im - detuning ρ₀ a := by unfold resFreq; ring
  have hδeq : ρ₀.im - resFreq ρ₀ a = detuning ρ₀ a := by unfold resFreq; ring
  rw [hνeq] at hre him
  rw [hδeq] at him
  set θ : ℝ := 2 * (ρ₀.re - 1 / 2) * (2 * ρ₀.im - detuning ρ₀ a) / (4 * a) with hθdef
  have hmargin := gaussCos_resonant_dominant_margin ρ₀.im hγ a ha
    (2 * ρ₀.im - detuning ρ₀ a) (detuning ρ₀ a) (ρ₀.re - 1 / 2)
    (nu_abs_gt ρ₀.im (detuning ρ₀ a) (detuning_abs_lt_half ρ₀ hσ a ha haT))
    (detuning_abs_lt_half ρ₀ hσ a ha haT) haγ
  have hPnn : (0:ℝ) ≤ marginP a := by unfold marginP; positivity
  have hEplusnn : (0:ℝ) ≤ marginEplus ρ₀ a := by unfold marginEplus; exact (Real.exp_pos _).le
  have hE0nn : (0:ℝ) ≤ marginE0 ρ₀ a := by unfold marginE0; exact (Real.exp_pos _).le
  refine ⟨?_, ?_, ?_⟩
  · unfold marginP marginE0 marginEplus cosGaussWin
    rw [hre, him]
    nlinarith [hmargin]
  · unfold cosGaussWin
    rw [hre]
    unfold marginP marginEplus
    rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ Real.sqrt (Real.pi / a) / 2 by positivity)]
    have hcos : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
    calc Real.sqrt (Real.pi / a) / 2 * |Real.exp (((ρ₀.re - 1/2)^2 - (2*ρ₀.im - detuning ρ₀ a)^2)/(4*a))
            * Real.cos θ|
        = Real.sqrt (Real.pi / a) / 2
            * (Real.exp (((ρ₀.re - 1/2)^2 - (2*ρ₀.im - detuning ρ₀ a)^2)/(4*a)) * |Real.cos θ|) := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      _ ≤ Real.sqrt (Real.pi / a) / 2
            * (Real.exp (((ρ₀.re - 1/2)^2 - (2*ρ₀.im - detuning ρ₀ a)^2)/(4*a)) * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcos (Real.exp_pos _).le) hPnn
      _ = Real.sqrt (Real.pi / a) / 2
            * Real.exp (((ρ₀.re - 1/2)^2 - (2*ρ₀.im - detuning ρ₀ a)^2)/(4*a)) := by ring
  · unfold cosGaussWin
    rw [him]
    unfold marginP marginEplus marginE0
    set X : ℝ := Real.exp (((ρ₀.re - 1/2) ^ 2 - (2 * ρ₀.im - detuning ρ₀ a) ^ 2) / (4 * a))
      with hXdef
    set Y : ℝ := Real.exp (((ρ₀.re - 1/2) ^ 2 - (detuning ρ₀ a) ^ 2) / (4 * a)) with hYdef
    have hXnn : (0:ℝ) ≤ X := by rw [hXdef]; exact (Real.exp_pos _).le
    have hYnn : (0:ℝ) ≤ Y := by rw [hYdef]; exact (Real.exp_pos _).le
    have hsin : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
    have hstep : |X * Real.sin θ + Y| ≤ X + Y := by
      calc |X * Real.sin θ + Y| ≤ |X * Real.sin θ| + |Y| := abs_add_le _ _
        _ = X * |Real.sin θ| + Y := by rw [abs_mul, abs_of_nonneg hXnn, abs_of_nonneg hYnn]
        _ ≤ X * 1 + Y := by linarith [mul_le_mul_of_nonneg_left hsin hXnn]
        _ = X + Y := by ring
    have hPnn' : (0:ℝ) ≤ Real.sqrt (Real.pi / a) / 2 := by positivity
    calc |Real.sqrt (Real.pi / a) / 2 * (X * Real.sin θ + Y)|
        = Real.sqrt (Real.pi / a) / 2 * |X * Real.sin θ + Y| := by
          rw [abs_mul, abs_of_nonneg hPnn']
      _ ≤ Real.sqrt (Real.pi / a) / 2 * (X + Y) := mul_le_mul_of_nonneg_left hstep hPnn'

end RH.Thesis

end

section

namespace RH.Thesis

open Complex Real MeasureTheory
open RH.Thesis.ExplicitFormulaWindows RH.Thesis.Xi

/-- The window level built from an ARBITRARY radius `n` (the `x = e^{2n+1}`
recipe, un-pinned from `marginCutoffRadius`). -/
private noncomputable def windowLevelAt (n : ℝ) : ℝ := Real.exp (2 * n + 1)

private theorem one_lt_windowLevelAt (n : ℝ) (hn : -(1 / 2) < n) : 1 < windowLevelAt n := by
  unfold windowLevelAt
  exact Real.one_lt_exp_iff.mpr (by linarith)

/-- The explicit error bound at an arbitrary radius `n` — exactly
`KnifeConstruction.gaussTail_drift_bound`'s own closed form at `c := ρ₀.re - 1/2`,
named so the transfer theorem below has a clean statement. -/
private noncomputable def marginErrorBoundAt (ρ₀ : ℂ) (a n : ℝ) : ℝ :=
  (1 / (a * (n - |ρ₀.re - 1 / 2| / (2 * a)))) * Real.exp ((ρ₀.re - 1 / 2) ^ 2 / (4 * a))
    * Real.exp (-a * (n - |ρ₀.re - 1 / 2| / (2 * a)) ^ 2)

private theorem lt_inv_of_abs_shift_lt_two (a : ℝ) (ha : 0 < a) {c : ℝ} (hc : |c| < 2) :
    |c| / (2 * a) < 1 / a := by
  rw [div_lt_div_iff₀ (by positivity) ha]
  nlinarith [hc]

private theorem one_lt_windowLevelAt_inv (a : ℝ) (ha : 0 < a) : 1 < windowLevelAt (1 / a) := by
  have h : (0 : ℝ) < 1 / a := by positivity
  exact one_lt_windowLevelAt (1 / a) (by linarith)

/-- **The dial radius `n := 1/a` closed form.** Whenever `|σ₀| < 2` (in
particular always, from the standing strip bound `|σ₀| < 1/2`), the error bound
at this radius collapses to `(2/(2-|σ₀|))·exp((|σ₀|-1)/a)` — an EXPLICIT,
`a`-DECAYING (for `|σ₀| < 1`) closed form, matching H3c's hole-(i) prediction. -/
private theorem marginErrorBoundAt_inv_eq (ρ₀ : ℂ) (a : ℝ) (ha : 0 < a)
    (hσ : |ρ₀.re - 1 / 2| < 2) :
    marginErrorBoundAt ρ₀ a (1 / a)
      = (2 / (2 - |ρ₀.re - 1 / 2|)) * Real.exp ((|ρ₀.re - 1 / 2| - 1) / a) := by
  unfold marginErrorBoundAt
  set c : ℝ := |ρ₀.re - 1 / 2| with hcdef
  have hane : a ≠ 0 := ha.ne'
  have h2c : (2 : ℝ) - c ≠ 0 := by
    intro h
    apply hσ.ne
    linarith [h]
  have hsq : (ρ₀.re - 1 / 2) ^ 2 = c ^ 2 := (sq_abs _).symm
  rw [hsq]
  have hprefactor : 1 / (a * (1 / a - c / (2 * a))) = 2 / (2 - c) := by
    field_simp
  have hexp : c ^ 2 / (4 * a) + -a * (1 / a - c / (2 * a)) ^ 2 = (c - 1) / a := by
    field_simp
    ring
  rw [hprefactor, mul_assoc, ← Real.exp_add, hexp]

end RH.Thesis

end

section

namespace RH.Thesis

open Complex Real MeasureTheory
open RH.Thesis.ExplicitFormulaWindows RH.Thesis.Xi

/-- **`taper L` has compact support**, contained in `Set.Icc (-(L/2)) (L/2)`. The taper
analogue of `(Payment.mirrorBump x hx).hasCompactSupport`. -/
private theorem taper_hasCompactSupport (L : ℝ) : HasCompactSupport (taper L) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -(L / 2)) (b := L / 2)) (fun w hw => ?_)
  apply taper_support
  by_contra hcon
  exact hw (abs_le.mp (not_lt.mp hcon))

private theorem mellinWindow_taperWindow_cutoff_bound (a μ x : ℝ) (hx : 1 < x) (ha : 0 < a) (ρ : ℂ) :
    ‖mellinWindow (taperWindow a μ x hx) ρ - mellinWindow (cosGaussWin a μ) ρ‖
      ≤ ∫ w in {w : ℝ | Real.log x / 2 - taperδ < |w|},
          Real.exp (-a * w ^ 2) * Real.exp ((ρ.re - 1/2) * w) := by
  have hσre : ∀ w : ℝ, ((ρ - 1 / 2) * (w : ℂ)).re = (ρ.re - 1/2) * w := by
    intro w
    simp [Complex.mul_re, Complex.sub_re, Complex.sub_im]
  have hSmeas : MeasurableSet {w : ℝ | Real.log x / 2 - taperδ < |w|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hG0int :
      Integrable (fun w : ℝ => (cosGaussWin a μ w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ))) := by
    have hpt : ∀ w : ℝ, (cosGaussWin a μ w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ))
        = (1/2) * ((Real.exp (-a * w ^ 2) : ℂ) * Complex.exp ((ρ - 1/2 + μ*Complex.I) * (w:ℂ)))
          + (1/2) * ((Real.exp (-a * w ^ 2) : ℂ)
              * Complex.exp ((ρ - 1/2 - μ*Complex.I) * (w:ℂ))) := by
      intro w
      rw [cosGaussWin_apply]
      have e1 : Complex.exp ((ρ - 1/2 + (μ:ℂ)*Complex.I) * (w:ℂ))
          = Complex.exp ((ρ-1/2)*(w:ℂ)) * Complex.exp (((μ*w:ℝ):ℂ)*Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have e2 : Complex.exp ((ρ - 1/2 - (μ:ℂ)*Complex.I) * (w:ℂ))
          = Complex.exp ((ρ-1/2)*(w:ℂ)) * Complex.exp (-((μ*w:ℝ):ℂ)*Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos, e1, e2]
      ring
    refine Integrable.congr ?_ (ae_of_all _ (fun w => (hpt w).symm))
    exact ((integrable_gaussChar a ha (ρ - 1/2 + μ*Complex.I)).const_mul _).add
      ((integrable_gaussChar a ha (ρ - 1/2 - μ*Complex.I)).const_mul _)
  have hg_window := isWindow_taperWindow a μ x hx
  have hFint : Integrable
      (fun w : ℝ => (taperWindow a μ x hx w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ))) := by
    have hcont : Continuous
        (fun w : ℝ => (taperWindow a μ x hx w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ))) :=
      (Complex.continuous_ofReal.comp hg_window.smooth.continuous).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    have hgcs : HasCompactSupport (taperWindow a μ x hx) := by
      show HasCompactSupport (fun w => cosGaussWin a μ w * taper (Real.log x) w)
      exact HasCompactSupport.mul_left (taper_hasCompactSupport (Real.log x))
    have hcs : HasCompactSupport
        (fun w : ℝ => (taperWindow a μ x hx w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ))) :=
      HasCompactSupport.mul_right (hgcs.comp_left (g := Complex.ofReal) Complex.ofReal_zero)
    exact hcont.integrable_of_hasCompactSupport hcs
  set F : ℝ → ℂ := fun w =>
    ((cosGaussWin a μ w * (taper (Real.log x) w - 1) : ℝ) : ℂ)
      * Complex.exp ((ρ - 1 / 2) * (w : ℂ)) with hFdef
  have hFeq : ∀ w : ℝ, F w
      = (taperWindow a μ x hx w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ))
        - (cosGaussWin a μ w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ)) := by
    intro w
    simp only [hFdef]
    rw [taperWindow_apply, ← sub_mul]
    congr 1
    push_cast
    ring
  have hDG : mellinWindow (taperWindow a μ x hx) ρ - mellinWindow (cosGaussWin a μ) ρ
      = ∫ w : ℝ, F w := by
    have hD' : mellinWindow (taperWindow a μ x hx) ρ
        = ∫ w, (taperWindow a μ x hx w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ)) := rfl
    have hG' : mellinWindow (cosGaussWin a μ) ρ
        = ∫ w, (cosGaussWin a μ w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ)) := rfl
    rw [hD', hG', ← integral_sub hFint hG0int]
    exact integral_congr_ae (ae_of_all _ (fun w => (hFeq w).symm))
  have hFint2 : Integrable F :=
    (hFint.sub hG0int).congr (ae_of_all _ (fun w => (hFeq w).symm))
  have hnormF : ∀ w : ℝ,
      ‖F w‖ = Real.exp (-a * w ^ 2) * |Real.cos (μ * w)|
          * |taper (Real.log x) w - 1| * Real.exp ((ρ.re - 1/2) * w) := by
    intro w
    simp only [hFdef, cosGaussWin]
    rw [norm_mul, Complex.norm_exp, hσre w, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (Real.exp_pos _)]
  have hh_int : Integrable (fun w : ℝ => Real.exp (-a * w ^ 2) * Real.exp ((ρ.re - 1/2) * w)) :=
    integrable_gaussTail a ha (ρ.re - 1/2)
  have hptbound : ∀ w : ℝ, ‖F w‖
      ≤ {w : ℝ | Real.log x / 2 - taperδ < |w|}.indicator
          (fun w => Real.exp (-a * w ^ 2) * Real.exp ((ρ.re - 1/2) * w)) w := by
    intro w
    by_cases hw : w ∈ {w : ℝ | Real.log x / 2 - taperδ < |w|}
    · rw [Set.indicator_of_mem hw, hnormF w]
      have hb1 : |taper (Real.log x) w - 1| ≤ 1 := by
        rw [abs_le]
        have hle := taper_le_one (Real.log x) w
        have hnn := taper_nonneg (Real.log x) w
        constructor <;> linarith
      have hbcos : |Real.cos (μ * w)| ≤ 1 := Real.abs_cos_le_one _
      have hgpos : (0 : ℝ) ≤ Real.exp (-a * w ^ 2) := (Real.exp_pos _).le
      have hepos : (0 : ℝ) ≤ Real.exp ((ρ.re - 1/2) * w) := (Real.exp_pos _).le
      have hstep1 : Real.exp (-a * w ^ 2) * |Real.cos (μ * w)|
          ≤ Real.exp (-a * w ^ 2) * 1 := mul_le_mul_of_nonneg_left hbcos hgpos
      have hstep2 : Real.exp (-a * w ^ 2) * |Real.cos (μ * w)| * |taper (Real.log x) w - 1|
          ≤ Real.exp (-a * w ^ 2) * 1 * 1 := by
        calc Real.exp (-a * w ^ 2) * |Real.cos (μ * w)| * |taper (Real.log x) w - 1|
            ≤ Real.exp (-a * w ^ 2) * 1 * |taper (Real.log x) w - 1| :=
              mul_le_mul_of_nonneg_right hstep1 (abs_nonneg _)
          _ ≤ Real.exp (-a * w ^ 2) * 1 * 1 := mul_le_mul_of_nonneg_left hb1 (by positivity)
      calc Real.exp (-a * w ^ 2) * |Real.cos (μ * w)|
              * |taper (Real.log x) w - 1| * Real.exp ((ρ.re - 1/2) * w)
          ≤ Real.exp (-a * w ^ 2) * 1 * 1 * Real.exp ((ρ.re - 1/2) * w) :=
            mul_le_mul_of_nonneg_right hstep2 hepos
        _ = Real.exp (-a * w ^ 2) * Real.exp ((ρ.re - 1/2) * w) := by ring
    · rw [Set.indicator_of_notMem hw]
      have hβ1 : taper (Real.log x) w = 1 := by
        refine taper_eq_one (Real.log x) w ?_
        simp only [Set.mem_setOf_eq, not_lt] at hw
        exact hw
      have hF0 : F w = 0 := by simp [hFdef, hβ1]
      rw [hF0, norm_zero]
  calc ‖mellinWindow (taperWindow a μ x hx) ρ - mellinWindow (cosGaussWin a μ) ρ‖
      = ‖∫ w : ℝ, F w‖ := by rw [hDG]
    _ ≤ ∫ w : ℝ, ‖F w‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ w : ℝ, {w : ℝ | Real.log x / 2 - taperδ < |w|}.indicator
          (fun w => Real.exp (-a * w ^ 2) * Real.exp ((ρ.re - 1/2) * w)) w :=
        integral_mono hFint2.norm (hh_int.indicator hSmeas) hptbound
    _ = ∫ w in {w : ℝ | Real.log x / 2 - taperδ < |w|},
          Real.exp (-a * w ^ 2) * Real.exp ((ρ.re - 1/2) * w) := integral_indicator hSmeas

/-- **The radius `n` always clears `taper`'s own flat-core radius `L/2 - taperδ`** —
UNCONDITIONALLY in `n`, exactly as `windowLevelAt_le_rIn` does for `Payment.mirrorBump`'s
`rIn`, but with no `min` case split and no positivity side-condition. -/
private theorem windowLevelAt_le_taperFlatRadius (n : ℝ) :
    n ≤ Real.log (windowLevelAt n) / 2 - taperδ := by
  have hlog : Real.log (windowLevelAt n) = 2 * n + 1 := by
    unfold windowLevelAt; exact Real.log_exp _
  rw [hlog]
  unfold taperδ
  linarith

/-- **The cutoff-transfer bound at an arbitrary dial radius `n`, for `taperWindow`.** Same
proof as `mellinWindow_detunedWindow_error_bound_at_radius` (widen the domain from `taper`'s
own flat-core radius down to `n`, `windowLevelAt_le_taperFlatRadius`; apply `gaussTail_drift_
bound` at `n`), re-run against `mellinWindow_taperWindow_cutoff_bound` in place of
`mellinWindow_detunedWindow_cutoff_bound`. -/
private theorem mellinWindow_taperWindow_error_bound_at_radius
    (ρ₀ : ℂ) (a n : ℝ) (ha : 0 < a) (μ : ℝ)
    (hn : |ρ₀.re - 1 / 2| / (2 * a) < n) (hx : 1 < windowLevelAt n) :
    ‖mellinWindow (taperWindow a μ (windowLevelAt n) hx) ρ₀
        - mellinWindow (cosGaussWin a μ) ρ₀‖
      ≤ marginErrorBoundAt ρ₀ a n := by
  set x : ℝ := windowLevelAt n with hxdef
  have hcut := mellinWindow_taperWindow_cutoff_bound a μ x hx ha ρ₀
  have hrIn : n ≤ Real.log x / 2 - taperδ := windowLevelAt_le_taperFlatRadius n
  set S : Set ℝ := {w : ℝ | Real.log x / 2 - taperδ < |w|} with hSdef
  set T : Set ℝ := {w : ℝ | n < |w|} with hTdef
  have hsubset : S ⊆ T := by
    intro w hw
    show n < |w|
    exact lt_of_le_of_lt hrIn hw
  have hTint : IntegrableOn (fun w : ℝ => Real.exp (-a * w ^ 2) * Real.exp ((ρ₀.re - 1/2) * w)) T
      := (integrable_gaussTail a ha (ρ₀.re - 1/2)).integrableOn
  have hTnnPt : ∀ w : ℝ, (0:ℝ) ≤ Real.exp (-a * w ^ 2) * Real.exp ((ρ₀.re - 1/2) * w) :=
    fun w => by positivity
  have hTnn : (0 : ℝ → ℝ) ≤ᶠ[ae (MeasureTheory.volume.restrict T)]
      (fun w : ℝ => Real.exp (-a * w ^ 2) * Real.exp ((ρ₀.re - 1/2) * w)) :=
    Filter.Eventually.of_forall hTnnPt
  have hmono : (∫ w in S, Real.exp (-a * w ^ 2) * Real.exp ((ρ₀.re - 1/2) * w))
      ≤ ∫ w in T, Real.exp (-a * w ^ 2) * Real.exp ((ρ₀.re - 1/2) * w) :=
    setIntegral_mono_set hTint hTnn hsubset.eventuallyLE
  have hdrift := gaussTail_drift_bound a (ρ₀.re - 1/2) n ha hn
  calc ‖mellinWindow (taperWindow a μ x hx) ρ₀ - mellinWindow (cosGaussWin a μ) ρ₀‖
      ≤ ∫ w in S, Real.exp (-a * w ^ 2) * Real.exp ((ρ₀.re - 1/2) * w) := hcut
    _ ≤ ∫ w in T, Real.exp (-a * w ^ 2) * Real.exp ((ρ₀.re - 1/2) * w) := hmono
    _ ≤ marginErrorBoundAt ρ₀ a n := hdrift

end RH.Thesis

end

section

namespace RH.Thesis

open Complex Real MeasureTheory
open RH.Thesis.ExplicitFormulaWindows RH.Thesis.Xi

/-- **Taper twin of `KnifeT7MarginRadius.mellinWindow_detunedWindow_error_bound_at_radius`** —
the load-bearing port item H3e (iv) actually asks for. `detunedWindow a μ (windowLevelAt n) hx`
is replaced by `taperWindow a μ (windowLevelAt n) hx` throughout; the bound `marginErrorBoundAt`
is REUSED unchanged (it is pure `(ρ₀, a, n)` algebra, no window dependence). Cites
`KnifeT7MarginTaper.mellinWindow_taperWindow_error_bound_at_radius` verbatim, which itself
stands on the taper-transliterated cutoff bound `mellinWindow_taperWindow_cutoff_bound`
(`KnifeT7MarginTaper.lean`'s Part 1, the ~115-line prerequisite the H3e docstring's "(iv)"
bullet did not separately enumerate) plus `windowLevelAt_le_taperFlatRadius` (Part 2) plus
`KnifeConstruction.gaussTail_drift_bound` (T1, unchanged — pure Gaussian-tail algebra, carries
over verbatim exactly as the H3e docstring predicted). -/
private theorem mellinWindow_detunedWindow_error_bound_at_radius_taper
    (ρ₀ : ℂ) (a n : ℝ) (ha : 0 < a) (μ : ℝ)
    (hn : |ρ₀.re - 1 / 2| / (2 * a) < n) (hx : 1 < windowLevelAt n) :
    ‖mellinWindow (taperWindow a μ (windowLevelAt n) hx) ρ₀
        - mellinWindow (cosGaussWin a μ) ρ₀‖
      ≤ marginErrorBoundAt ρ₀ a n :=
  mellinWindow_taperWindow_error_bound_at_radius ρ₀ a n ha μ hn hx

/-- Taper twin of `KnifeT7MarginRadius.marginErrorBoundAt_inv_eq` — carrier-independent (the
`n := 1/a` dial's closed form is stated purely in terms of `marginErrorBoundAt`, never
`detunedWindow`/`taperWindow`), reused verbatim. Since
`mellinWindow_detunedWindow_error_bound_at_radius_taper` above bounds the taper transform by
this SAME `marginErrorBoundAt ρ₀ a n`, this closed form applies to the taper carrier at
`n := 1/a` exactly as it does to the `detunedWindow` carrier: the DECAYING-as-`a → 0⁺` bound
`(2/(2−|σ₀|))·exp((|σ₀|−1)/a)` (H3c's hole-(i) diagnosis) transfers unchanged. -/
private theorem marginErrorBoundAt_inv_eq_taper (ρ₀ : ℂ) (a : ℝ) (ha : 0 < a)
    (hσ : |ρ₀.re - 1 / 2| < 2) :
    marginErrorBoundAt ρ₀ a (1 / a)
      = (2 / (2 - |ρ₀.re - 1 / 2|)) * Real.exp ((|ρ₀.re - 1 / 2| - 1) / a) :=
  marginErrorBoundAt_inv_eq ρ₀ a ha hσ

end RH.Thesis

end

section

namespace RH.Thesis.TaperAssembly

open RH.Thesis.ExplicitFormulaWindows RH.Thesis.Annihilator

/-- One rung of the even ladder: `iteratedDeriv (2(k+1))` is `deriv ∘ deriv` of
`iteratedDeriv (2k)`. Pure `Nat` bookkeeping over `iteratedDeriv_succ`. -/
private theorem iteratedDeriv_two_mul_succ (g : ℝ → ℝ) (k : ℕ) :
    iteratedDeriv (2 * (k + 1)) g = deriv (deriv (iteratedDeriv (2 * k) g)) := by
  have h : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
  rw [h, iteratedDeriv_succ, iteratedDeriv_succ]

/-- **Even-order derivatives of a window are windows**, at every order. -/
private theorem isWindow_iteratedDeriv_two_mul {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    ∀ k : ℕ, IsWindow x (iteratedDeriv (2 * k) g)
  | 0 => by simpa using hg
  | k + 1 => by
      rw [iteratedDeriv_two_mul_succ]
      exact isWindow_deriv2 (isWindow_iteratedDeriv_two_mul hg k)

/-- **THE MULTIPLIER ITERATION (item (v), task 1).** -/
private theorem mellinWindow_iteratedDeriv_two_mul {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (ρ : ℂ) :
    ∀ k : ℕ, mellinWindow (iteratedDeriv (2 * k) g) ρ = (ρ - 1 / 2) ^ (2 * k) * mellinWindow g ρ
  | 0 => by simp
  | k + 1 => by
      rw [iteratedDeriv_two_mul_succ,
        mellinWindow_deriv2 (isWindow_iteratedDeriv_two_mul hg k) ρ,
        mellinWindow_iteratedDeriv_two_mul hg ρ k]
      ring

/-- **The "dress the amplitude" bound, at last carrying its rate in its statement.** -/
private theorem norm_mellinWindow_taperWindow_mul_pow_le
    (a μ β : ℝ) (m : ℕ) (x : ℝ) (hx : 1 < x) (ρ : ℂ)
    (ha : 0 < a) (hβ : 0 < β) (hLx : 2 * taperδ ≤ Real.log x)
    (Mt : ℕ → ℝ) (hMt0 : ∀ n, 0 ≤ Mt n)
    (hMt : ∀ (n : ℕ) (K w : ℝ), |iteratedDeriv n (taper K) w| ≤ Mt n) :
    ‖ρ - 1 / 2‖ ^ (2 * m) * ‖mellinWindow (taperWindow a μ x hx) ρ‖
      ≤ TaperDrift.mainConst a μ (ρ.re - 1 / 2) β (2 * m)
        + 2 * taperδ * TaperDrift.annulusConst a μ (ρ.re - 1 / 2) (Real.log x) (2 * m) Mt := by
  have hbnd := TaperDrift.norm_mellinWindow_iteratedDeriv_taperWindow_le a μ β (2 * m) x hx ρ
    ha hβ hLx Mt hMt0 hMt
  rw [mellinWindow_iteratedDeriv_two_mul (isWindow_taperWindow a μ x hx) ρ m, norm_mul,
    norm_pow] at hbnd
  exact hbnd

/-- The annulus leg's prefactor at the `n := 1/a` dial. -/
private noncomputable def annulusPrefactor (a μ c : ℝ) (k : ℕ) (Mt : ℕ → ℝ) : ℝ :=
  (∑ i ∈ Finset.range k, (k.choose i : ℝ) * TaperDrift.cgCoeff a μ i * Mt (k - i))
    * ((3 / 2 + 1 / a) ^ k * Real.exp (|c| / 2))

/-- **The annulus leg's exact `a`-rate at the `n := 1/a` dial.** -/
private theorem annulusConst_le_at_inv_dial (a μ c : ℝ) (k : ℕ) (Mt : ℕ → ℝ)
    (hMt0 : ∀ n, 0 ≤ Mt n) (ha : 0 < a) :
    TaperDrift.annulusConst a μ c (2 / a + 1) k Mt
      ≤ annulusPrefactor a μ c k Mt * Real.exp (-((1 - |c|) / a)) := by
  have hane : a ≠ 0 := ha.ne'
  have hhalf : (2 / a + 1) / 2 = 1 / a + 1 / 2 := by field_simp
  have hsum0 : 0 ≤ ∑ i ∈ Finset.range k,
      (k.choose i : ℝ) * TaperDrift.cgCoeff a μ i * Mt (k - i) := by
    refine Finset.sum_nonneg fun i _ => ?_
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (TaperDrift.cgCoeff_nonneg a μ i)) (hMt0 _)
  have hpow0 : (0 : ℝ) ≤ (3 / 2 + 1 / a) ^ k := by positivity
  -- the exponent comparison: `−a(1/a + 1/2 − δ)² + |c|(1/a+1/2) ≤ |c|/2 − (1−|c|)/a`
  have hexp : Real.exp (-a * ((2 / a + 1) / 2 - taperδ) ^ 2)
        * Real.exp (|c| * ((2 / a + 1) / 2))
      ≤ Real.exp (|c| / 2) * Real.exp (-((1 - |c|) / a)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    rw [hhalf]
    have hd : taperδ = 3 / 20 := rfl
    rw [hd]
    have hinv : a * (1 / a) = 1 := by field_simp
    have hsq : (1 / a + 1 / 2 - 3 / 20) ^ 2
        = (1 / a) ^ 2 + 2 * (7 / 20) * (1 / a) + (7 / 20) ^ 2 := by ring
    have hasq : a * (1 / a) ^ 2 = 1 / a := by field_simp
    have hdiv : (1 - |c|) / a = 1 / a - |c| * (1 / a) := by field_simp
    rw [hsq, hdiv]
    nlinarith [ha, hinv, hasq, sq_nonneg (1 / a), mul_pos ha ha]
  calc TaperDrift.annulusConst a μ c (2 / a + 1) k Mt
      = (∑ i ∈ Finset.range k, (k.choose i : ℝ) * TaperDrift.cgCoeff a μ i * Mt (k - i))
          * ((2 / a + 1) / 2 + 1) ^ k
          * (Real.exp (-a * ((2 / a + 1) / 2 - taperδ) ^ 2)
              * Real.exp (|c| * ((2 / a + 1) / 2))) := by
        unfold TaperDrift.annulusConst; ring
    _ ≤ (∑ i ∈ Finset.range k, (k.choose i : ℝ) * TaperDrift.cgCoeff a μ i * Mt (k - i))
          * ((2 / a + 1) / 2 + 1) ^ k * (Real.exp (|c| / 2) * Real.exp (-((1 - |c|) / a))) := by
        refine mul_le_mul_of_nonneg_left hexp ?_
        have : (0 : ℝ) ≤ ((2 / a + 1) / 2 + 1) ^ k := by
          have : (0 : ℝ) ≤ (2 / a + 1) / 2 + 1 := by positivity
          positivity
        exact mul_nonneg hsum0 this
    _ = annulusPrefactor a μ c k Mt * Real.exp (-((1 - |c|) / a)) := by
        unfold annulusPrefactor
        rw [hhalf]
        ring_nf

/-- `y^k · e^{-s y} → 0` at an ARBITRARY positive rate `s`. -/
private theorem tendsto_pow_mul_exp_neg_mul_atTop (k : ℕ) {s : ℝ} (hs : 0 < s) :
    Filter.Tendsto (fun y : ℝ => y ^ k * Real.exp (-(s * y))) Filter.atTop (nhds 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    (Filter.tendsto_id.const_mul_atTop hs)
  have hfun : (fun y : ℝ => y ^ k * Real.exp (-(s * y)))
      = fun y : ℝ =>
        (s ^ k)⁻¹ * (((fun x : ℝ => x ^ k * Real.exp (-x)) ∘ fun x : ℝ => s * id x) y) := by
    funext y
    have hsk : (s : ℝ) ^ k ≠ 0 := pow_ne_zero _ hs.ne'
    simp only [Function.comp_apply, id_eq, mul_pow]
    field_simp
  rw [hfun]
  simpa using h.const_mul ((s ^ k)⁻¹)

/-- The shifted form `(C + u)^k · e^{-s u} → 0`. -/
private theorem tendsto_shift_pow_mul_exp_neg_mul_atTop (k : ℕ) (C : ℝ) {s : ℝ} (hs : 0 < s) :
    Filter.Tendsto (fun u : ℝ => (C + u) ^ k * Real.exp (-(s * u))) Filter.atTop (nhds 0) := by
  have hbase := tendsto_pow_mul_exp_neg_mul_atTop k hs
  have hshift : Filter.Tendsto (fun u : ℝ => C + u) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_left _ C Filter.tendsto_id
  have hcomp := hbase.comp hshift
  have hfun : (fun u : ℝ => (C + u) ^ k * Real.exp (-(s * u)))
      = fun u : ℝ => Real.exp (s * C)
          * (((fun y : ℝ => y ^ k * Real.exp (-(s * y))) ∘ fun u : ℝ => C + u) u) := by
    funext u
    have hex : Real.exp (s * C) * Real.exp (-(s * (C + u))) = Real.exp (-(s * u)) := by
      rw [← Real.exp_add]; congr 1; ring
    simp only [Function.comp_apply]
    calc (C + u) ^ k * Real.exp (-(s * u))
        = (C + u) ^ k * (Real.exp (s * C) * Real.exp (-(s * (C + u)))) := by rw [hex]
      _ = Real.exp (s * C) * ((C + u) ^ k * Real.exp (-(s * (C + u)))) := by ring
  rw [hfun]
  simpa using hcomp.const_mul (Real.exp (s * C))

/-- **VERDICT 1 — the annulus (cutoff) leg BEATS any fixed exponential ceiling.** -/
private theorem tendsto_annulusRate_atZero (k : ℕ) (C : ℝ) {s : ℝ} (hs : 0 < s) :
    Filter.Tendsto (fun a : ℝ => (C + 1 / a) ^ k * Real.exp (-(s * (1 / a))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hinv : Filter.Tendsto (fun a : ℝ => 1 / a) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    simpa [one_div] using tendsto_inv_nhdsGT_zero
  exact (tendsto_shift_pow_mul_exp_neg_mul_atTop k C hs).comp hinv

/-- **The far-zero envelope WITH the resonance suppression kept.** -/
private theorem norm_mellinWindow_cosGaussWin_le_of_far (a : ℝ) (ha : 0 < a) (μ : ℝ) (ρ : ℂ)
    (R : ℝ) (hR0 : 0 ≤ R) (hR1 : R ≤ |ρ.im + μ|) (hR2 : R ≤ |ρ.im - μ|) :
    ‖mellinWindow (cosGaussWin a μ) ρ‖
      ≤ 2 * Real.sqrt (Real.pi / a) * Real.exp (((ρ.re - 1 / 2) ^ 2 - R ^ 2) / (4 * a)) := by
  have h4a : (0 : ℝ) < 4 * a := by linarith
  set P : ℝ := Real.sqrt (Real.pi / a) / 2 with hPdef
  have hP0 : (0 : ℝ) ≤ P := by rw [hPdef]; positivity
  set T : ℝ := Real.exp (((ρ.re - 1 / 2) ^ 2 - R ^ 2) / (4 * a)) with hTdef
  set Ep : ℝ := Real.exp (((ρ.re - 1 / 2) ^ 2 - (ρ.im + μ) ^ 2) / (4 * a)) with hEpdef
  set Em : ℝ := Real.exp (((ρ.re - 1 / 2) ^ 2 - (ρ.im - μ) ^ 2) / (4 * a)) with hEmdef
  have hEp0 : (0 : ℝ) ≤ Ep := (Real.exp_pos _).le
  have hEm0 : (0 : ℝ) ≤ Em := (Real.exp_pos _).le
  have hEpT : Ep ≤ T := by
    rw [hEpdef, hTdef]
    refine Real.exp_le_exp.mpr ?_
    rw [div_le_div_iff_of_pos_right h4a]
    have hsq : R ^ 2 ≤ (ρ.im + μ) ^ 2 := by
      have h := pow_le_pow_left₀ hR0 hR1 2
      rwa [sq_abs] at h
    linarith
  have hEmT : Em ≤ T := by
    rw [hEmdef, hTdef]
    refine Real.exp_le_exp.mpr ?_
    rw [div_le_div_iff_of_pos_right h4a]
    have hsq : R ^ 2 ≤ (ρ.im - μ) ^ 2 := by
      have h := pow_le_pow_left₀ hR0 hR2 2
      rwa [sq_abs] at h
    linarith
  have hcg : cosGaussWin a μ = fun w => Real.exp (-a * w ^ 2) * Real.cos (μ * w) := rfl
  have hre : (mellinWindow (cosGaussWin a μ) ρ).re
      = P * (Ep * Real.cos ((2 * (ρ.re - 1 / 2) * (ρ.im + μ)) / (4 * a))
        + Em * Real.cos ((2 * (ρ.re - 1 / 2) * (ρ.im - μ)) / (4 * a))) := by
    rw [hcg]; exact mellinWindow_gaussCos_re a ha μ ρ
  have him : (mellinWindow (cosGaussWin a μ) ρ).im
      = P * (Ep * Real.sin ((2 * (ρ.re - 1 / 2) * (ρ.im + μ)) / (4 * a))
        + Em * Real.sin ((2 * (ρ.re - 1 / 2) * (ρ.im - μ)) / (4 * a))) := by
    rw [hcg]; exact mellinWindow_gaussCos_im a ha μ ρ
  have hbound : ∀ u v : ℝ, |u| ≤ 1 → |v| ≤ 1 → |P * (Ep * u + Em * v)| ≤ P * (Ep + Em) := by
    intro u v hu hv
    rw [abs_mul, abs_of_nonneg hP0]
    refine mul_le_mul_of_nonneg_left ?_ hP0
    calc |Ep * u + Em * v| ≤ |Ep * u| + |Em * v| := abs_add_le _ _
      _ = Ep * |u| + Em * |v| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hEp0, abs_of_nonneg hEm0]
      _ ≤ Ep * 1 + Em * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hu hEp0) (mul_le_mul_of_nonneg_left hv hEm0)
      _ = Ep + Em := by ring
  have hReb : |(mellinWindow (cosGaussWin a μ) ρ).re| ≤ P * (Ep + Em) := by
    rw [hre]; exact hbound _ _ (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
  have hImb : |(mellinWindow (cosGaussWin a μ) ρ).im| ≤ P * (Ep + Em) := by
    rw [him]; exact hbound _ _ (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
  have hsum : P * (Ep + Em) + P * (Ep + Em) ≤ 2 * Real.sqrt (Real.pi / a) * T := by
    have h2P : 2 * P = Real.sqrt (Real.pi / a) := by rw [hPdef]; ring
    nlinarith [hEpT, hEmT, hP0]
  calc ‖mellinWindow (cosGaussWin a μ) ρ‖
      ≤ |(mellinWindow (cosGaussWin a μ) ρ).re| + |(mellinWindow (cosGaussWin a μ) ρ).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ ≤ P * (Ep + Em) + P * (Ep + Em) := add_le_add hReb hImb
    _ ≤ 2 * Real.sqrt (Real.pi / a) * T := hsum

end RH.Thesis.TaperAssembly

end

section

namespace RH.Thesis.ZoneTwoTaper

open Complex Real MeasureTheory
open RH.Thesis.ExplicitFormulaWindows RH.Thesis.Xi
open RH.Thesis.Annihilator RH.Thesis.AnnihilatorTail

/-- The zero-side summable weight `m_ρ / ‖ρ‖²`. -/
private noncomputable def zeroWeight (ρ' : XiZeros) : ℝ := (xiDivisor ρ'.val : ℝ) / ‖ρ'.val‖ ^ 2

private theorem zeroWeight_nonneg (ρ' : XiZeros) : 0 ≤ zeroWeight ρ' :=
  div_nonneg (xiDivisor_nonneg ρ'.val) (sq_nonneg _)

private theorem summable_zeroWeight : Summable zeroWeight := xiZeros_summable_divisor_inv_sq

/-- `Re (zeroTransform G ·)` is CONSTANT on the four-point Klein orbit. -/
private theorem zeroTransform_re_eq_of_mem_orbitSet (G : ℝ → ℝ) (ρ₀' ρ' : XiZeros)
    (h : ρ' ∈ orbitSet ρ₀') :
    (zeroTransform G ρ'.val).re = (zeroTransform G ρ₀'.val).re := by
  simp only [orbitSet, Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with h | h | h | h
  · rw [h]
  · rw [h, orbitPartner_val]; exact zeroTransform_orbit_partner_re_eq G ρ₀'.val
  · rw [h, xiZerosConj_val]; exact zeroTransform_re_eq_of_conj G ρ₀'.val
  · rw [h, orbitReflect_val]; exact zeroTransform_re_eq_of_reflect G ρ₀'.val

/-- **THE ASSEMBLY.** -/
private theorem weilForm_neg_of_annihilated_near_of_dominated_far
    (x : ℝ) (hx : 1 < x) (G : ℝ → ℝ) (hG : IsWindow x G) (ρ₀' : XiZeros)
    (nearSet : Set XiZeros)
    (hneg : (zeroTransform G ρ₀'.val).re < 0)
    (hann : ∀ ρ' : XiZeros, ρ' ∈ nearSet → ρ' ∉ orbitSet ρ₀' → mellinWindow G ρ'.val = 0)
    (Kfar : ℝ) (hKfar : 0 ≤ Kfar)
    (hfar : ∀ ρ' : XiZeros, ρ' ∉ nearSet →
      |(xiDivisor ρ'.val : ℝ) * (zeroTransform G ρ'.val).re| ≤ Kfar * zeroWeight ρ')
    (hdom : Kfar * (∑' ρ' : XiZeros, zeroWeight ρ')
      < -((xiDivisor ρ₀'.val : ℝ) * (zeroTransform G ρ₀'.val).re)) :
    weilForm x G < 0 := by
  classical
  obtain ⟨hsummable, heq⟩ := Assembly.explicit_formula_windows_weighted x hx G hG
  have hsplit := hsummable.tsum_eq_add_tsum_ite ρ₀'
  set t : ℝ := (xiDivisor ρ₀'.val : ℝ) * (zeroTransform G ρ₀'.val).re with htdef
  set f : XiZeros → ℝ := fun ρ' =>
    if ρ' = ρ₀' then (0 : ℝ) else (xiDivisor ρ'.val : ℝ) * (zeroTransform G ρ'.val).re with hfdef
  have hsum2 : Summable f := by
    have h := hsummable.update ρ₀' (0 : ℝ)
    refine h.congr fun ρ' => ?_
    rw [Function.update_apply]
  have hle : ∀ ρ' : XiZeros, f ρ' ≤ Kfar * zeroWeight ρ' := by
    intro ρ'
    have hw : 0 ≤ Kfar * zeroWeight ρ' := mul_nonneg hKfar (zeroWeight_nonneg ρ')
    by_cases hρ : ρ' = ρ₀'
    · simp only [hfdef, if_pos hρ]; exact hw
    · simp only [hfdef, if_neg hρ]
      by_cases hnear : ρ' ∈ nearSet
      · by_cases horbit : ρ' ∈ orbitSet ρ₀'
        · -- orbit point other than ρ₀' : its term is strictly negative
          have hre := zeroTransform_re_eq_of_mem_orbitSet G ρ₀' ρ' horbit
          have hxd : (0 : ℝ) ≤ (xiDivisor ρ'.val : ℝ) := xiDivisor_nonneg ρ'.val
          have : (xiDivisor ρ'.val : ℝ) * (zeroTransform G ρ'.val).re ≤ 0 := by
            rw [hre]
            exact mul_nonpos_of_nonneg_of_nonpos hxd hneg.le
          linarith
        · -- annihilated: the term is exactly zero
          have h0 : zeroTransform G ρ'.val = 0 := by
            rw [zeroTransform_sq x G hG ρ'.val, hann ρ' hnear horbit]
            ring
          rw [h0]
          simpa using hw
      · exact le_trans (le_abs_self _) (hfar ρ' hnear)
  have hr : (∑' ρ' : XiZeros, f ρ') ≤ Kfar * ∑' ρ' : XiZeros, zeroWeight ρ' := by
    have := Summable.tsum_le_tsum hle hsum2 (summable_zeroWeight.mul_left Kfar)
    rwa [tsum_mul_left] at this
  have hweil : weilForm x G = t + ∑' ρ' : XiZeros, f ρ' := by
    rw [heq, hsplit]
  rw [hweil]
  linarith [hr, hdom]

/-- The coefficient `ℓ¹`-norm of a polynomial, truncated at degree `N`. -/
private noncomputable def cnorm (N : ℕ) (P : Polynomial ℝ) : ℝ :=
  ∑ i ∈ Finset.range (N + 1), |P.coeff i|

private theorem cnorm_nonneg (N : ℕ) (P : Polynomial ℝ) : 0 ≤ cnorm N P :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem cnorm_add_le (N : ℕ) (P Q : Polynomial ℝ) :
    cnorm N (P + Q) ≤ cnorm N P + cnorm N Q := by
  unfold cnorm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Polynomial.coeff_add]
  exact abs_add_le _ _

private theorem cnorm_sub_le (N : ℕ) (P Q : Polynomial ℝ) :
    cnorm N (P - Q) ≤ cnorm N P + cnorm N Q := by
  unfold cnorm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Polynomial.coeff_sub]
  exact abs_sub _ _

private theorem cnorm_C_mul (N : ℕ) (c : ℝ) (P : Polynomial ℝ) :
    cnorm N (Polynomial.C c * P) = |c| * cnorm N P := by
  unfold cnorm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.coeff_C_mul, abs_mul]

private theorem cnorm_X_mul (N : ℕ) (P : Polynomial ℝ) :
    cnorm (N + 1) (Polynomial.X * P) = cnorm N P := by
  unfold cnorm
  rw [Finset.sum_range_succ']
  have h0 : (Polynomial.X * P).coeff 0 = 0 := by
    rw [Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul]
  rw [h0, abs_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.coeff_X_mul]

private theorem cnorm_eq_of_natDegree_le {P : Polynomial ℝ} {N M : ℕ} (hN : P.natDegree ≤ N)
    (h : N ≤ M) : cnorm M P = cnorm N P := by
  have hsub : Finset.range (N + 1) ⊆ Finset.range (M + 1) := by
    intro i hi
    simp only [Finset.mem_range] at hi ⊢
    omega
  refine (Finset.sum_subset hsub ?_).symm
  intro i _ hi
  have hlt : N < i := by
    by_contra hcon
    exact hi (Finset.mem_range.mpr (by omega))
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hN hlt), abs_zero]

private theorem cnorm_derivative_le (N : ℕ) (P : Polynomial ℝ) :
    cnorm N (Polynomial.derivative P) ≤ ((N : ℝ) + 1) * cnorm (N + 1) P := by
  have hstep : cnorm N (Polynomial.derivative P)
      ≤ ∑ i ∈ Finset.range (N + 1), ((N : ℝ) + 1) * |P.coeff (i + 1)| := by
    unfold cnorm
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Polynomial.coeff_derivative, abs_mul]
    have hile : i ≤ N := by have := Finset.mem_range.mp hi; omega
    have hi' : (i : ℝ) + 1 ≤ (N : ℝ) + 1 := by
      have hc : (i : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hile
      linarith
    have habs : |((i : ℝ) + 1)| = (i : ℝ) + 1 := abs_of_nonneg (by positivity)
    calc |P.coeff (i + 1)| * |((i : ℕ) : ℝ) + 1| = |P.coeff (i + 1)| * ((i : ℝ) + 1) := by
          rw [habs]
      _ ≤ |P.coeff (i + 1)| * ((N : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hi' (abs_nonneg _)
      _ = ((N : ℝ) + 1) * |P.coeff (i + 1)| := by ring
  have hsum : ∑ i ∈ Finset.range (N + 1), ((N : ℝ) + 1) * |P.coeff (i + 1)|
      ≤ ((N : ℝ) + 1) * cnorm (N + 1) P := by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold cnorm
    rw [Finset.sum_range_succ' (fun i => |P.coeff i|) (N + 1)]
    have : (0 : ℝ) ≤ |P.coeff 0| := abs_nonneg _
    linarith [this]
  linarith [hstep, hsum]

/-- `cgCoeff` IS the ladder's pair of truncated coefficient norms. -/
private theorem cgCoeff_eq (a μ : ℝ) (j : ℕ) :
    TaperDrift.cgCoeff a μ j
      = cnorm j (hermiteLadder a μ j).1 + cnorm j (hermiteLadder a μ j).2 := rfl

/-- **One rung of the coefficient-norm recursion.** -/
private theorem cgCoeff_succ_le (a μ : ℝ) (j : ℕ) :
    TaperDrift.cgCoeff a μ (j + 1) ≤ (2 * |a| + (j : ℝ) + 2 + |μ|) * TaperDrift.cgCoeff a μ j := by
  obtain ⟨hPdeg, hQdeg⟩ := hermiteLadder_natDegree_le a μ j
  set P : Polynomial ℝ := (hermiteLadder a μ j).1 with hPdef
  set Q : Polynomial ℝ := (hermiteLadder a μ j).2 with hQdef
  have hP1 : (hermiteLadder a μ (j + 1)).1
      = Polynomial.C (-2 * a) * Polynomial.X * P + Polynomial.derivative P
        + Polynomial.C μ * Q := rfl
  have hQ1 : (hermiteLadder a μ (j + 1)).2
      = Polynomial.C (-2 * a) * Polynomial.X * Q - Polynomial.C μ * P
        + Polynomial.derivative Q := rfl
  -- the three atomic estimates, for an arbitrary polynomial of degree ≤ j
  have hX : ∀ S : Polynomial ℝ,
      cnorm (j + 1) (Polynomial.C (-2 * a) * Polynomial.X * S) = 2 * |a| * cnorm j S := by
    intro S
    rw [mul_assoc, cnorm_C_mul, cnorm_X_mul]
    rw [show |(-2 : ℝ) * a| = 2 * |a| by rw [abs_mul]; norm_num]
  have hD : ∀ S : Polynomial ℝ, S.natDegree ≤ j →
      cnorm (j + 1) (Polynomial.derivative S) ≤ ((j : ℝ) + 2) * cnorm j S := by
    intro S hS
    have h1 := cnorm_derivative_le (j + 1) S
    have h2 : cnorm (j + 1 + 1) S = cnorm j S :=
      cnorm_eq_of_natDegree_le hS (by omega)
    rw [h2] at h1
    have h3 : ((j : ℕ) + 1 : ℝ) + 1 = (j : ℝ) + 2 := by push_cast; ring
    calc cnorm (j + 1) (Polynomial.derivative S)
        ≤ (((j : ℕ) + 1 : ℝ) + 1) * cnorm j S := by exact_mod_cast h1
      _ = ((j : ℝ) + 2) * cnorm j S := by rw [h3]
  have hC : ∀ S : Polynomial ℝ, S.natDegree ≤ j →
      cnorm (j + 1) (Polynomial.C μ * S) = |μ| * cnorm j S := by
    intro S hS
    rw [cnorm_C_mul, cnorm_eq_of_natDegree_le hS (by omega : j ≤ j + 1)]
  have hPnn : 0 ≤ cnorm j P := cnorm_nonneg _ _
  have hQnn : 0 ≤ cnorm j Q := cnorm_nonneg _ _
  have hfirst : cnorm (j + 1) (hermiteLadder a μ (j + 1)).1
      ≤ 2 * |a| * cnorm j P + ((j : ℝ) + 2) * cnorm j P + |μ| * cnorm j Q := by
    rw [hP1]
    calc cnorm (j + 1) (Polynomial.C (-2 * a) * Polynomial.X * P + Polynomial.derivative P
          + Polynomial.C μ * Q)
        ≤ cnorm (j + 1) (Polynomial.C (-2 * a) * Polynomial.X * P + Polynomial.derivative P)
            + cnorm (j + 1) (Polynomial.C μ * Q) := cnorm_add_le _ _ _
      _ ≤ (cnorm (j + 1) (Polynomial.C (-2 * a) * Polynomial.X * P)
            + cnorm (j + 1) (Polynomial.derivative P))
            + cnorm (j + 1) (Polynomial.C μ * Q) := by
          have := cnorm_add_le (j + 1) (Polynomial.C (-2 * a) * Polynomial.X * P)
            (Polynomial.derivative P)
          linarith
      _ ≤ 2 * |a| * cnorm j P + ((j : ℝ) + 2) * cnorm j P + |μ| * cnorm j Q := by
          rw [hX P, hC Q hQdeg]
          linarith [hD P hPdeg]
  have hsecond : cnorm (j + 1) (hermiteLadder a μ (j + 1)).2
      ≤ 2 * |a| * cnorm j Q + ((j : ℝ) + 2) * cnorm j Q + |μ| * cnorm j P := by
    rw [hQ1]
    calc cnorm (j + 1) (Polynomial.C (-2 * a) * Polynomial.X * Q - Polynomial.C μ * P
          + Polynomial.derivative Q)
        ≤ cnorm (j + 1) (Polynomial.C (-2 * a) * Polynomial.X * Q - Polynomial.C μ * P)
            + cnorm (j + 1) (Polynomial.derivative Q) := cnorm_add_le _ _ _
      _ ≤ (cnorm (j + 1) (Polynomial.C (-2 * a) * Polynomial.X * Q)
            + cnorm (j + 1) (Polynomial.C μ * P))
            + cnorm (j + 1) (Polynomial.derivative Q) := by
          have := cnorm_sub_le (j + 1) (Polynomial.C (-2 * a) * Polynomial.X * Q)
            (Polynomial.C μ * P)
          linarith
      _ ≤ 2 * |a| * cnorm j Q + ((j : ℝ) + 2) * cnorm j Q + |μ| * cnorm j P := by
          rw [hX Q, hC P hPdeg]
          linarith [hD Q hQdeg]
  rw [cgCoeff_eq, cgCoeff_eq]
  have habs : (0 : ℝ) ≤ |a| := abs_nonneg a
  have habsμ : (0 : ℝ) ≤ |μ| := abs_nonneg μ
  nlinarith [hfirst, hsecond, hPnn, hQnn]

/-- **THE LADDER COEFFICIENT BOUND** — `cgCoeff a μ j ≤ (2|a| + j + 1 + |μ|)^j`, in particular
BOUNDED as `a → 0⁺` at fixed order `j` and bounded `μ`. -/
private theorem cgCoeff_le (a μ : ℝ) : ∀ j : ℕ,
    TaperDrift.cgCoeff a μ j ≤ (2 * |a| + (j : ℝ) + 1 + |μ|) ^ j
  | 0 => by
      have h : TaperDrift.cgCoeff a μ 0 = 1 := by
        rw [cgCoeff_eq]
        show (∑ i ∈ Finset.range 1, |(1 : Polynomial ℝ).coeff i|)
          + ∑ i ∈ Finset.range 1, |(0 : Polynomial ℝ).coeff i| = 1
        simp
      rw [h]; norm_num
  | j + 1 => by
      push_cast
      have hstep := cgCoeff_succ_le a μ j
      have hIH := cgCoeff_le a μ j
      have hbase : (0 : ℝ) ≤ 2 * |a| + (j : ℝ) + 1 + |μ| := by
        have := abs_nonneg a; have := abs_nonneg μ; positivity
      have hgrow : (2 * |a| + (j : ℝ) + 1 + |μ|) ^ j
          ≤ (2 * |a| + ((j : ℝ) + 1) + 1 + |μ|) ^ j := by
        refine pow_le_pow_left₀ hbase ?_ j
        linarith
      have hfac : (0 : ℝ) ≤ 2 * |a| + (j : ℝ) + 2 + |μ| := by linarith
      calc TaperDrift.cgCoeff a μ (j + 1)
          ≤ (2 * |a| + (j : ℝ) + 2 + |μ|) * TaperDrift.cgCoeff a μ j := hstep
        _ ≤ (2 * |a| + (j : ℝ) + 2 + |μ|)
              * (2 * |a| + ((j : ℝ) + 1) + 1 + |μ|) ^ j :=
            mul_le_mul_of_nonneg_left (le_trans hIH hgrow) hfac
        _ = (2 * |a| + ((j : ℝ) + 1) + 1 + |μ|) ^ (j + 1) := by
            rw [pow_succ]
            ring

/-- The far-zero sup bound at radius `R`: resonance suppression plus the dial's cutoff error. -/
private noncomputable def farSup (a R : ℝ) : ℝ :=
  2 * Real.sqrt (Real.pi / a) * Real.exp ((1 / 4 - R ^ 2) / (4 * a))
    + (4 / 3) * Real.exp (-(1 / (2 * a)))

private theorem farSup_nonneg (a R : ℝ) : 0 ≤ farSup a R := by
  unfold farSup
  have h1 : (0:ℝ) ≤ Real.sqrt (Real.pi / a) := Real.sqrt_nonneg _
  have h2 := (Real.exp_pos ((1 / 4 - R ^ 2) / (4 * a))).le
  have h3 := (Real.exp_pos (-(1 / (2 * a)))).le
  nlinarith

/-- **The far-zero envelope for the TAPER window.** -/
private theorem norm_mellinWindow_taperWindow_le_farSup (a : ℝ) (ha : 0 < a) (μ R : ℝ) (hR0 : 0 ≤ R)
    (ρ : ℂ) (hstrip : (ρ.re - 1 / 2) ^ 2 < 1 / 4)
    (hR1 : R ≤ |ρ.im + μ|) (hR2 : R ≤ |ρ.im - μ|) :
    ‖mellinWindow (taperWindow a μ (windowLevelAt (1 / a)) (one_lt_windowLevelAt_inv a ha)) ρ‖
      ≤ farSup a R := by
  have habs : |ρ.re - 1 / 2| < 1 / 2 := by
    have h : (ρ.re - 1 / 2) ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith [hstrip]
    exact abs_lt_of_sq_lt_sq h (by norm_num)
  have h4a : (0 : ℝ) < 4 * a := by linarith
  -- the ideal leg, resonance kept
  have hcg0 := TaperAssembly.norm_mellinWindow_cosGaussWin_le_of_far a ha μ ρ R hR0 hR1 hR2
  have hmono : Real.exp (((ρ.re - 1 / 2) ^ 2 - R ^ 2) / (4 * a))
      ≤ Real.exp ((1 / 4 - R ^ 2) / (4 * a)) := by
    refine Real.exp_le_exp.mpr ?_
    rw [div_le_div_iff_of_pos_right h4a]
    linarith [hstrip]
  have hcg : ‖mellinWindow (cosGaussWin a μ) ρ‖
      ≤ 2 * Real.sqrt (Real.pi / a) * Real.exp ((1 / 4 - R ^ 2) / (4 * a)) := by
    refine le_trans hcg0 ?_
    have hpre : (0:ℝ) ≤ 2 * Real.sqrt (Real.pi / a) := by positivity
    exact mul_le_mul_of_nonneg_left hmono hpre
  -- the cutoff leg, at the `n := 1/a` dial
  have hn : |ρ.re - 1 / 2| / (2 * a) < 1 / a :=
    lt_inv_of_abs_shift_lt_two a ha (by linarith [habs, abs_nonneg (ρ.re - 1/2)])
  have herr0 := mellinWindow_detunedWindow_error_bound_at_radius_taper ρ a (1 / a) ha μ hn
    (one_lt_windowLevelAt_inv a ha)
  have heq := marginErrorBoundAt_inv_eq_taper ρ a ha (by linarith [habs, abs_nonneg (ρ.re - 1/2)])
  rw [heq] at herr0
  have herr : ‖mellinWindow (taperWindow a μ (windowLevelAt (1 / a))
        (one_lt_windowLevelAt_inv a ha)) ρ - mellinWindow (cosGaussWin a μ) ρ‖
      ≤ (4 / 3) * Real.exp (-(1 / (2 * a))) := by
    refine le_trans herr0 ?_
    have hc0 : (0:ℝ) ≤ |ρ.re - 1 / 2| := abs_nonneg _
    have hfrac : 2 / (2 - |ρ.re - 1 / 2|) ≤ 4 / 3 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hexp : Real.exp ((|ρ.re - 1 / 2| - 1) / a) ≤ Real.exp (-(1 / (2 * a))) := by
      refine Real.exp_le_exp.mpr ?_
      rw [show -(1 / (2 * a)) = (-(1/2)) / a by field_simp,
        div_le_div_iff_of_pos_right ha]
      linarith
    have hepos : (0:ℝ) < Real.exp ((|ρ.re - 1 / 2| - 1) / a) := Real.exp_pos _
    calc 2 / (2 - |ρ.re - 1 / 2|) * Real.exp ((|ρ.re - 1 / 2| - 1) / a)
        ≤ (4 / 3) * Real.exp ((|ρ.re - 1 / 2| - 1) / a) :=
          mul_le_mul_of_nonneg_right hfrac hepos.le
      _ ≤ (4 / 3) * Real.exp (-(1 / (2 * a))) := by
          exact mul_le_mul_of_nonneg_left hexp (by norm_num)
  calc ‖mellinWindow (taperWindow a μ (windowLevelAt (1 / a))
        (one_lt_windowLevelAt_inv a ha)) ρ‖
      ≤ ‖mellinWindow (cosGaussWin a μ) ρ‖
        + ‖mellinWindow (taperWindow a μ (windowLevelAt (1 / a))
            (one_lt_windowLevelAt_inv a ha)) ρ - mellinWindow (cosGaussWin a μ) ρ‖ := by
        have := norm_add_le (mellinWindow (cosGaussWin a μ) ρ)
          (mellinWindow (taperWindow a μ (windowLevelAt (1 / a))
            (one_lt_windowLevelAt_inv a ha)) ρ - mellinWindow (cosGaussWin a μ) ρ)
        simpa using this
    _ ≤ farSup a R := by unfold farSup; linarith [hcg, herr]

private lemma sqrt_le_self_of_one_le {y : ℝ} (h : 1 ≤ y) : Real.sqrt y ≤ y := by
  nlinarith [Real.sq_sqrt (by linarith : (0:ℝ) ≤ y), Real.sqrt_nonneg y,
    Real.one_le_sqrt.mpr h]

/-- The ladder coefficient bound, in the uniform shape the majorants consume. -/
private theorem cgCoeff_le_uniform (k : ℕ) (M : ℝ) (hM : 0 ≤ M) {a μ : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) (hμ : |μ| ≤ M) {i : ℕ} (hi : i ≤ k) :
    TaperDrift.cgCoeff a μ i ≤ (3 + (k : ℝ) + M) ^ k := by
  have h1 := cgCoeff_le a μ i
  have hbase : (0 : ℝ) ≤ 2 * |a| + (i : ℝ) + 1 + |μ| := by
    have := abs_nonneg a; have := abs_nonneg μ; positivity
  have hb2 : 2 * |a| + (i : ℝ) + 1 + |μ| ≤ 3 + (k : ℝ) + M := by
    have hai : |a| = a := abs_of_pos ha
    have hik : (i : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hi
    rw [hai]; linarith
  have h2 : (2 * |a| + (i : ℝ) + 1 + |μ|) ^ i ≤ (3 + (k : ℝ) + M) ^ i :=
    pow_le_pow_left₀ hbase hb2 i
  have h3 : (3 + (k : ℝ) + M) ^ i ≤ (3 + (k : ℝ) + M) ^ k :=
    pow_le_pow_right₀ (by linarith) hi
  linarith

/-- **The main leg's explicit majorant** at the absorption dial `β := a`. -/
private theorem mainConst_le_majorant (k : ℕ) (M : ℝ) (hM : 0 ≤ M) (a μ c : ℝ)
    (ha : 0 < a) (ha1 : a ≤ 1) (hμ : |μ| ≤ M) (hc : |c| ≤ 1 / 2) :
    TaperDrift.mainConst a μ c a k
      ≤ ((3 + (k : ℝ) + M) ^ k * (k.factorial : ℝ) * Real.exp 1 * Real.sqrt Real.pi * 2
          * Real.exp (1 / 2)) * (1 / a) ^ (k + 1) * Real.exp (1 / (16 * a)) := by
  have hinv : 1 ≤ 1 / a := by rw [le_div_iff₀ ha]; linarith
  have hcsq : c ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp hc]
  have hcle : c ≤ 1 / 2 := (abs_le.mp hc).2
  have hcge : -(1 / 2 : ℝ) ≤ c := (abs_le.mp hc).1
  have h1 : TaperDrift.cgCoeff a μ k ≤ (3 + (k : ℝ) + M) ^ k :=
    cgCoeff_le_uniform k M hM ha ha1 hμ (le_refl k)
  have h2 : ((k.factorial : ℝ) / a ^ k) = (k.factorial : ℝ) * (1 / a) ^ k := by
    rw [one_div_pow]; ring
  have h3 : Real.exp a ≤ Real.exp 1 := Real.exp_le_exp.mpr ha1
  have h4 : Real.sqrt (Real.pi / a) ≤ Real.sqrt Real.pi * (1 / a) := by
    have hsplit : Real.sqrt (Real.pi / a) = Real.sqrt Real.pi * Real.sqrt (1 / a) := by
      rw [show Real.pi / a = Real.pi * (1 / a) by ring, Real.sqrt_mul Real.pi_pos.le]
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left (sqrt_le_self_of_one_le hinv) (Real.sqrt_nonneg _)
  have hexpstep : ∀ d : ℝ, |d| ≤ 1 / 2 → d ^ 2 ≤ 1 / 4 →
      Real.exp ((d + a) ^ 2 / (4 * a)) ≤ Real.exp (1 / 2) * Real.exp (1 / (16 * a)) := by
    intro d hd hd2
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hexpand : (d + a) ^ 2 / (4 * a) = d ^ 2 / (4 * a) + d / 2 + a / 4 := by
      field_simp; ring
    have hfirst : d ^ 2 / (4 * a) ≤ 1 / (16 * a) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith [hd2, ha]
    have hdle : d ≤ 1 / 2 := (abs_le.mp hd).2
    rw [hexpand]
    linarith
  have h5 : Real.exp ((c + a) ^ 2 / (4 * a)) + Real.exp ((c - a) ^ 2 / (4 * a))
      ≤ 2 * Real.exp (1 / 2) * Real.exp (1 / (16 * a)) := by
    have hA := hexpstep c hc hcsq
    have hB : Real.exp ((c - a) ^ 2 / (4 * a)) ≤ Real.exp (1 / 2) * Real.exp (1 / (16 * a)) := by
      have := hexpstep (-c) (by rwa [abs_neg]) (by nlinarith [hcsq])
      have heq : (-c + a) ^ 2 = (c - a) ^ 2 := by ring
      rwa [heq] at this
    linarith
  have hcg0 : (0:ℝ) ≤ TaperDrift.cgCoeff a μ k := TaperDrift.cgCoeff_nonneg a μ k
  have hfac0 : (0:ℝ) ≤ (k.factorial : ℝ) / a ^ k := by positivity
  have hsq0 : (0:ℝ) ≤ Real.sqrt (Real.pi / a) := Real.sqrt_nonneg _
  have hbase0 : (0:ℝ) ≤ (3 + (k : ℝ) + M) ^ k := by positivity
  have hinv0 : (0:ℝ) ≤ (1 / a) ^ k := by positivity
  calc TaperDrift.mainConst a μ c a k
      = TaperDrift.cgCoeff a μ k * ((k.factorial : ℝ) / a ^ k) * Real.exp a
          * Real.sqrt (Real.pi / a)
          * (Real.exp ((c + a) ^ 2 / (4 * a)) + Real.exp ((c - a) ^ 2 / (4 * a))) := rfl
    _ ≤ (3 + (k : ℝ) + M) ^ k * ((k.factorial : ℝ) * (1 / a) ^ k) * Real.exp 1
          * (Real.sqrt Real.pi * (1 / a))
          * (2 * Real.exp (1 / 2) * Real.exp (1 / (16 * a))) := by
        rw [h2] at *
        gcongr <;> positivity
    _ = ((3 + (k : ℝ) + M) ^ k * (k.factorial : ℝ) * Real.exp 1 * Real.sqrt Real.pi * 2
          * Real.exp (1 / 2)) * (1 / a) ^ (k + 1) * Real.exp (1 / (16 * a)) := by
        rw [pow_succ]; ring

/-- **The annulus leg's explicit majorant** at the `n := 1/a` dial, via
`TaperAssembly.annulusConst_le_at_inv_dial`. -/
private theorem annulusConst_le_majorant (k : ℕ) (M : ℝ) (hM : 0 ≤ M) (a μ c : ℝ)
    (ha : 0 < a) (ha1 : a ≤ 1) (hμ : |μ| ≤ M) (hc : |c| ≤ 1 / 2)
    (Mt : ℕ → ℝ) (hMt0 : ∀ n, 0 ≤ Mt n) :
    TaperDrift.annulusConst a μ c (2 / a + 1) k Mt
      ≤ ((5 : ℝ) ^ k * (3 + (k : ℝ) + M) ^ k * (∑ j ∈ Finset.range (k + 1), Mt j)
          * Real.exp (1 / 4)) * (1 / a) ^ k * Real.exp (-(1 / (2 * a))) := by
  have hinv : 1 ≤ 1 / a := by rw [le_div_iff₀ ha]; linarith
  have hbase1 : (1 : ℝ) ≤ 3 + (k : ℝ) + M := by
    have hk : (0:ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hB0 : (0:ℝ) ≤ (3 + (k : ℝ) + M) ^ k := pow_nonneg (by linarith) k
  set Mtsum : ℝ := ∑ j ∈ Finset.range (k + 1), Mt j with hMtsum
  have hMtsum0 : 0 ≤ Mtsum := Finset.sum_nonneg fun j _ => hMt0 j
  have hMtle : ∀ j : ℕ, j ≤ k → Mt j ≤ Mtsum := by
    intro j hj
    refine Finset.single_le_sum (f := Mt) (fun i _ => hMt0 i) ?_
    exact Finset.mem_range.mpr (by omega)
  -- the coefficient sum
  have hsum : (∑ i ∈ Finset.range k, (k.choose i : ℝ) * TaperDrift.cgCoeff a μ i * Mt (k - i))
      ≤ (2 : ℝ) ^ k * ((3 + (k : ℝ) + M) ^ k * Mtsum) := by
    have hterm : ∀ i ∈ Finset.range k,
        (k.choose i : ℝ) * TaperDrift.cgCoeff a μ i * Mt (k - i)
          ≤ (k.choose i : ℝ) * ((3 + (k : ℝ) + M) ^ k * Mtsum) := by
      intro i hi
      have hik : i ≤ k := by have := Finset.mem_range.mp hi; omega
      have h1 : TaperDrift.cgCoeff a μ i ≤ (3 + (k : ℝ) + M) ^ k :=
        cgCoeff_le_uniform k M hM ha ha1 hμ hik
      have h2 : Mt (k - i) ≤ Mtsum := hMtle _ (by omega)
      have h3 : (0:ℝ) ≤ TaperDrift.cgCoeff a μ i := TaperDrift.cgCoeff_nonneg a μ i
      have h4 : (0:ℝ) ≤ (k.choose i : ℝ) := Nat.cast_nonneg _
      have h6 : (0:ℝ) ≤ Mt (k - i) := hMt0 _
      calc (k.choose i : ℝ) * TaperDrift.cgCoeff a μ i * Mt (k - i)
          ≤ (k.choose i : ℝ) * ((3 + (k : ℝ) + M) ^ k) * Mt (k - i) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h4) h6
        _ ≤ (k.choose i : ℝ) * ((3 + (k : ℝ) + M) ^ k) * Mtsum :=
            mul_le_mul_of_nonneg_left h2 (mul_nonneg h4 hB0)
        _ = (k.choose i : ℝ) * ((3 + (k : ℝ) + M) ^ k * Mtsum) := by ring
    have hcard : (∑ i ∈ Finset.range k, (k.choose i : ℝ)) ≤ (2 : ℝ) ^ k := by
      have hfull : (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = (2 : ℝ) ^ k := by
        have := Nat.sum_range_choose k
        exact_mod_cast congrArg (fun n : ℕ => (n : ℝ)) this
      have hsub : (∑ i ∈ Finset.range k, (k.choose i : ℝ))
          ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)
        intro i hi
        simp only [Finset.mem_range] at hi ⊢
        omega
      linarith [hfull, hsub]
    calc (∑ i ∈ Finset.range k, (k.choose i : ℝ) * TaperDrift.cgCoeff a μ i * Mt (k - i))
        ≤ ∑ i ∈ Finset.range k, (k.choose i : ℝ) * ((3 + (k : ℝ) + M) ^ k * Mtsum) :=
          Finset.sum_le_sum hterm
      _ = (∑ i ∈ Finset.range k, (k.choose i : ℝ)) * ((3 + (k : ℝ) + M) ^ k * Mtsum) := by
          rw [Finset.sum_mul]
      _ ≤ (2 : ℝ) ^ k * ((3 + (k : ℝ) + M) ^ k * Mtsum) := by
          refine mul_le_mul_of_nonneg_right hcard ?_
          exact mul_nonneg hB0 hMtsum0
  have hdial := TaperAssembly.annulusConst_le_at_inv_dial a μ c k Mt hMt0 ha
  have hgeom : ((3 : ℝ) / 2 + 1 / a) ^ k ≤ ((5 : ℝ) / 2) ^ k * (1 / a) ^ k := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ k
    nlinarith [hinv]
  have hexpc : Real.exp (|c| / 2) ≤ Real.exp (1 / 4) := Real.exp_le_exp.mpr (by linarith)
  have hexprate : Real.exp (-((1 - |c|) / a)) ≤ Real.exp (-(1 / (2 * a))) := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : (1 : ℝ) / (2 * a) ≤ (1 - |c|) / a := by
      rw [div_le_div_iff₀ (by linarith) ha]
      have := abs_nonneg c
      nlinarith [hc, ha]
    linarith
  have hpref : TaperAssembly.annulusPrefactor a μ c k Mt
      ≤ ((5 : ℝ) ^ k * (3 + (k : ℝ) + M) ^ k * Mtsum * Real.exp (1 / 4)) * (1 / a) ^ k := by
    unfold TaperAssembly.annulusPrefactor
    have hA : (0:ℝ) ≤ ∑ i ∈ Finset.range k, (k.choose i : ℝ) * TaperDrift.cgCoeff a μ i * Mt (k - i) :=
      Finset.sum_nonneg fun i _ => by
        have := TaperDrift.cgCoeff_nonneg a μ i
        have := hMt0 (k - i)
        have : (0:ℝ) ≤ (k.choose i : ℝ) := Nat.cast_nonneg _
        positivity
    have hB : (0:ℝ) ≤ ((3:ℝ) / 2 + 1 / a) ^ k := by positivity
    have hstep : ((3 : ℝ) / 2 + 1 / a) ^ k * Real.exp (|c| / 2)
        ≤ ((5 : ℝ) / 2) ^ k * (1 / a) ^ k * Real.exp (1 / 4) := by
      have h1 : (0:ℝ) ≤ Real.exp (|c| / 2) := (Real.exp_pos _).le
      have h2 : (0:ℝ) ≤ ((5 : ℝ) / 2) ^ k * (1 / a) ^ k := by positivity
      nlinarith [hgeom, hexpc, hB, h1, h2]
    have hMain : (0:ℝ) ≤ (2:ℝ) ^ k * ((3 + (k : ℝ) + M) ^ k * Mtsum) := by positivity
    calc (∑ i ∈ Finset.range k, (k.choose i : ℝ) * TaperDrift.cgCoeff a μ i * Mt (k - i))
          * (((3:ℝ) / 2 + 1 / a) ^ k * Real.exp (|c| / 2))
        ≤ ((2:ℝ) ^ k * ((3 + (k : ℝ) + M) ^ k * Mtsum))
            * (((5 : ℝ) / 2) ^ k * (1 / a) ^ k * Real.exp (1 / 4)) := by
          refine mul_le_mul hsum hstep (by positivity) hMain
      _ = ((5 : ℝ) ^ k * (3 + (k : ℝ) + M) ^ k * Mtsum * Real.exp (1 / 4)) * (1 / a) ^ k := by
          rw [show ((5:ℝ)/2) ^ k = (5:ℝ)^k / (2:ℝ)^k by rw [div_pow]]
          field_simp
  have hprefnn : (0:ℝ) ≤ TaperAssembly.annulusPrefactor a μ c k Mt := by
    unfold TaperAssembly.annulusPrefactor
    have hA : (0:ℝ) ≤ ∑ i ∈ Finset.range k, (k.choose i : ℝ) * TaperDrift.cgCoeff a μ i * Mt (k - i) :=
      Finset.sum_nonneg fun i _ => by
        have := TaperDrift.cgCoeff_nonneg a μ i
        have := hMt0 (k - i)
        have : (0:ℝ) ≤ (k.choose i : ℝ) := Nat.cast_nonneg _
        positivity
    positivity
  calc TaperDrift.annulusConst a μ c (2 / a + 1) k Mt
      ≤ TaperAssembly.annulusPrefactor a μ c k Mt * Real.exp (-((1 - |c|) / a)) := hdial
    _ ≤ (((5 : ℝ) ^ k * (3 + (k : ℝ) + M) ^ k * Mtsum * Real.exp (1 / 4)) * (1 / a) ^ k)
          * Real.exp (-(1 / (2 * a))) := by
        refine mul_le_mul hpref hexprate (Real.exp_pos _).le ?_
        positivity
    _ = ((5 : ℝ) ^ k * (3 + (k : ℝ) + M) ^ k * Mtsum * Real.exp (1 / 4)) * (1 / a) ^ k
          * Real.exp (-(1 / (2 * a))) := by ring

/-- The two majorants' shared coefficient — an explicit constant in `(k, M, Mtsum)` alone,
with NO `a`-dependence (contrast `KnifeT2Pow.mellinWindow_decay_uniform_pow`'s `∃C`). -/
private noncomputable def decayCoeff (k : ℕ) (M Mtsum : ℝ) : ℝ :=
  (3 + (k : ℝ) + M) ^ k * (k.factorial : ℝ) * Real.exp 1 * Real.sqrt Real.pi * 2
      * Real.exp (1 / 2)
    + 2 * taperδ * ((5 : ℝ) ^ k * (3 + (k : ℝ) + M) ^ k * Mtsum * Real.exp (1 / 4))

private theorem decayCoeff_nonneg (k : ℕ) (M Mtsum : ℝ) (hM : 0 ≤ M) (hMtsum : 0 ≤ Mtsum) :
    0 ≤ decayCoeff k M Mtsum := by
  unfold decayCoeff taperδ
  have hB0 : (0:ℝ) ≤ (3 + (k : ℝ) + M) ^ k :=
    pow_nonneg (by have : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k; linarith) k
  have h1 : (0:ℝ) ≤ (k.factorial : ℝ) := Nat.cast_nonneg _
  have h2 : (0:ℝ) ≤ Real.sqrt Real.pi := Real.sqrt_nonneg _
  have h3 : (0:ℝ) < Real.exp 1 := Real.exp_pos _
  have h4 : (0:ℝ) < Real.exp (1/2) := Real.exp_pos _
  have h5 : (0:ℝ) < Real.exp (1/4) := Real.exp_pos _
  have h6 : (0:ℝ) ≤ (5:ℝ) ^ k := by positivity
  refine add_nonneg ?_ ?_
  · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hB0 h1) h3.le) h2)
      (by norm_num)) h4.le
  · refine mul_nonneg (by norm_num) ?_
    exact mul_nonneg (mul_nonneg (mul_nonneg h6 hB0) hMtsum) h5.le

/-- **The `L¹` drift bound's own `a`-rate, explicit** (both legs). -/
private theorem drift_le_majorant (k : ℕ) (M : ℝ) (hM : 0 ≤ M) (a μ c : ℝ)
    (ha : 0 < a) (ha1 : a ≤ 1) (hμ : |μ| ≤ M) (hc : |c| ≤ 1 / 2)
    (Mt : ℕ → ℝ) (hMt0 : ∀ n, 0 ≤ Mt n) :
    TaperDrift.mainConst a μ c a k + 2 * taperδ * TaperDrift.annulusConst a μ c (2 / a + 1) k Mt
      ≤ decayCoeff k M (∑ j ∈ Finset.range (k + 1), Mt j) * (1 / a) ^ (k + 1)
        * Real.exp (1 / (16 * a)) := by
  have hinv : 1 ≤ 1 / a := by rw [le_div_iff₀ ha]; linarith
  have hinv0 : (0:ℝ) < 1 / a := by linarith
  have hmain := mainConst_le_majorant k M hM a μ c ha ha1 hμ hc
  have hann := annulusConst_le_majorant k M hM a μ c ha ha1 hμ hc Mt hMt0
  set Mtsum : ℝ := ∑ j ∈ Finset.range (k + 1), Mt j with hMtsumdef
  have hMtsum0 : 0 ≤ Mtsum := Finset.sum_nonneg fun j _ => hMt0 j
  have hB0 : (0:ℝ) ≤ (3 + (k : ℝ) + M) ^ k :=
    pow_nonneg (by have : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k; linarith) k
  have hpowmono : (1 / a) ^ k ≤ (1 / a) ^ (k + 1) := by
    rw [pow_succ]
    nlinarith [pow_nonneg hinv0.le k, one_le_pow₀ hinv (n := k)]
  have hexpmono : Real.exp (-(1 / (2 * a))) ≤ Real.exp (1 / (16 * a)) := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : (0:ℝ) < 1 / (2 * a) := by positivity
    have h2 : (0:ℝ) < 1 / (16 * a) := by positivity
    linarith
  have hannscale : 2 * taperδ * TaperDrift.annulusConst a μ c (2 / a + 1) k Mt
      ≤ 2 * taperδ * (((5 : ℝ) ^ k * (3 + (k : ℝ) + M) ^ k * Mtsum * Real.exp (1 / 4))
        * (1 / a) ^ (k + 1) * Real.exp (1 / (16 * a))) := by
    refine mul_le_mul_of_nonneg_left ?_ (by unfold taperδ; norm_num)
    refine le_trans hann ?_
    have hc0 : (0:ℝ) ≤ (5 : ℝ) ^ k * (3 + (k : ℝ) + M) ^ k * Mtsum * Real.exp (1 / 4) := by
      have h5 : (0:ℝ) ≤ (5:ℝ) ^ k := by positivity
      have := (Real.exp_pos (1/4 : ℝ)).le
      nlinarith [mul_nonneg (mul_nonneg h5 hB0) hMtsum0]
    have hstep1 : ((5 : ℝ) ^ k * (3 + (k : ℝ) + M) ^ k * Mtsum * Real.exp (1 / 4))
          * (1 / a) ^ k * Real.exp (-(1 / (2 * a)))
        ≤ ((5 : ℝ) ^ k * (3 + (k : ℝ) + M) ^ k * Mtsum * Real.exp (1 / 4))
          * (1 / a) ^ (k + 1) * Real.exp (1 / (16 * a)) := by
      have hA : (0:ℝ) ≤ ((5 : ℝ) ^ k * (3 + (k : ℝ) + M) ^ k * Mtsum * Real.exp (1 / 4))
          * (1 / a) ^ k := mul_nonneg hc0 (pow_nonneg hinv0.le k)
      have hB : (0:ℝ) ≤ ((5 : ℝ) ^ k * (3 + (k : ℝ) + M) ^ k * Mtsum * Real.exp (1 / 4))
          * (1 / a) ^ (k + 1) := mul_nonneg hc0 (pow_nonneg hinv0.le (k + 1))
      have hstep : ((5 : ℝ) ^ k * (3 + (k : ℝ) + M) ^ k * Mtsum * Real.exp (1 / 4))
          * (1 / a) ^ k ≤ ((5 : ℝ) ^ k * (3 + (k : ℝ) + M) ^ k * Mtsum * Real.exp (1 / 4))
          * (1 / a) ^ (k + 1) := mul_le_mul_of_nonneg_left hpowmono hc0
      have hexp0 : (0:ℝ) < Real.exp (-(1 / (2 * a))) := Real.exp_pos _
      nlinarith [hstep, hexpmono, hA, hB, hexp0]
    exact hstep1
  unfold decayCoeff
  have hexp0 : (0:ℝ) < Real.exp (1 / (16 * a)) := Real.exp_pos _
  have hpow0 : (0:ℝ) < (1 / a) ^ (k + 1) := pow_pos hinv0 _
  nlinarith [hmain, hannscale, hexp0, hpow0]

/-- **The `2m`-fold Mellin decay of the taper window, with its `a`-rate on the page.** -/
private theorem norm_mellinWindow_taperWindow_pow_le_majorant
    (m : ℕ) (M : ℝ) (hM : 0 ≤ M) (a μ : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (hμ : |μ| ≤ M)
    (Mt : ℕ → ℝ) (hMt0 : ∀ n, 0 ≤ Mt n)
    (hMt : ∀ (n : ℕ) (K w : ℝ), |iteratedDeriv n (taper K) w| ≤ Mt n)
    (ρ : ℂ) (hstrip : |ρ.re - 1 / 2| ≤ 1 / 2) :
    ‖ρ - 1 / 2‖ ^ (2 * m)
        * ‖mellinWindow (taperWindow a μ (windowLevelAt (1 / a))
            (one_lt_windowLevelAt_inv a ha)) ρ‖
      ≤ decayCoeff (2 * m) M (∑ j ∈ Finset.range (2 * m + 1), Mt j) * (1 / a) ^ (2 * m + 1)
        * Real.exp (1 / (16 * a)) := by
  have hlog : Real.log (windowLevelAt (1 / a)) = 2 / a + 1 := by
    unfold windowLevelAt
    rw [Real.log_exp]
    field_simp
  have hLx : 2 * taperδ ≤ Real.log (windowLevelAt (1 / a)) := by
    rw [hlog]
    have : (0:ℝ) < 2 / a := by positivity
    unfold taperδ
    linarith
  have hbase := TaperAssembly.norm_mellinWindow_taperWindow_mul_pow_le a μ a m
    (windowLevelAt (1 / a)) (one_lt_windowLevelAt_inv a ha) ρ ha ha hLx Mt hMt0 hMt
  rw [hlog] at hbase
  refine le_trans hbase ?_
  exact drift_le_majorant (2 * m) M hM a μ (ρ.re - 1 / 2) ha ha1 hμ hstrip Mt hMt0

private theorem xiZero_re_mem (ρ' : XiZeros) : 0 < ρ'.val.re ∧ ρ'.val.re < 1 := by
  have hstrip := xiZero_shift_sq_lt_quarter ρ'
  have h1 : (ρ'.val.re - 1 / 2) ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith [hstrip]
  have h2 : |ρ'.val.re - 1 / 2| < 1 / 2 := abs_lt_of_sq_lt_sq h1 (by norm_num)
  rw [abs_lt] at h2
  exact ⟨by linarith [h2.1], by linarith [h2.2]⟩

private theorem xiZero_norm_sq_pos (ρ' : XiZeros) : 0 < ‖ρ'.val‖ ^ 2 := by
  have h1 := (xiZero_re_mem ρ').1
  have heq := Complex.sq_norm_sub_sq_im ρ'.val
  nlinarith [sq_nonneg ρ'.val.im, heq, h1]

private theorem xiZero_norm_sq_le (ρ' : XiZeros) : ‖ρ'.val‖ ^ 2 ≤ 1 + ρ'.val.im ^ 2 := by
  obtain ⟨h1, h2⟩ := xiZero_re_mem ρ'
  have heq := Complex.sq_norm_sub_sq_im ρ'.val
  nlinarith [heq, h1, h2]

private theorem xiZero_abs_shift_le (ρ' : XiZeros) : |ρ'.val.re - 1 / 2| ≤ 1 / 2 := by
  have hstrip := xiZero_shift_sq_lt_quarter ρ'
  have h1 : (ρ'.val.re - 1 / 2) ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith [hstrip]
  exact (abs_lt_of_sq_lt_sq h1 (by norm_num)).le

/-- `‖ρ − ½‖² = (Re ρ − ½)² + (Im ρ)²`. -/
private theorem norm_shift_sq (ρ : ℂ) : ‖ρ - 1 / 2‖ ^ 2 = (ρ.re - 1 / 2) ^ 2 + ρ.im ^ 2 := by
  have him : (ρ - 1 / 2).im = ρ.im := by simp
  have hre : (ρ - 1 / 2).re = ρ.re - 1 / 2 := by simp
  have heq := Complex.sq_norm_sub_sq_im (ρ - 1 / 2)
  rw [him, hre] at heq
  linarith

/-- The far-tail constant: the sum of the two regimes' constants. -/
private noncomputable def farConst (a M : ℝ) (Mt : ℕ → ℝ) (rs : List ℂ) : ℝ :=
  2 * (annihilatorPolyBoundConst rs) ^ 2 * (8 : ℝ) ^ (4 * rs.length) * (farSup a (7 / 8)) ^ 2
    + (annihilatorPolyBoundConst rs) ^ 2 * (4 : ℝ) ^ (4 * rs.length)
        * (2 : ℝ) ^ (4 * rs.length + 1) * farSup a (7 / 8)
        * (decayCoeff (2 * (4 * rs.length + 1)) M
              (∑ j ∈ Finset.range (2 * (4 * rs.length + 1) + 1), Mt j)
            * (1 / a) ^ (2 * (4 * rs.length + 1) + 1) * Real.exp (1 / (16 * a)))

private theorem farConst_nonneg (a M : ℝ) (hM : 0 ≤ M) (Mt : ℕ → ℝ) (hMt0 : ∀ n, 0 ≤ Mt n)
    (rs : List ℂ) (ha : 0 < a) : 0 ≤ farConst a M Mt rs := by
  have hC := annihilatorPolyBoundConst_nonneg rs
  have hS := farSup_nonneg a (7 / 8)
  have hD := decayCoeff_nonneg (2 * (4 * rs.length + 1)) M
    (∑ j ∈ Finset.range (2 * (4 * rs.length + 1) + 1), Mt j) hM
    (Finset.sum_nonneg fun j _ => hMt0 j)
  have hinv : (0:ℝ) < 1 / a := by positivity
  unfold farConst
  have h1 : (0:ℝ) ≤ 2 * (annihilatorPolyBoundConst rs) ^ 2 * (8 : ℝ) ^ (4 * rs.length)
      * (farSup a (7 / 8)) ^ 2 := by positivity
  have h2 : (0:ℝ) ≤ (annihilatorPolyBoundConst rs) ^ 2 * (4 : ℝ) ^ (4 * rs.length)
        * (2 : ℝ) ^ (4 * rs.length + 1) * farSup a (7 / 8)
        * (decayCoeff (2 * (4 * rs.length + 1)) M
              (∑ j ∈ Finset.range (2 * (4 * rs.length + 1) + 1), Mt j)
            * (1 / a) ^ (2 * (4 * rs.length + 1) + 1) * Real.exp (1 / (16 * a))) := by
    have hpow : (0:ℝ) ≤ (1 / a) ^ (2 * (4 * rs.length + 1) + 1) := by positivity
    have hexp : (0:ℝ) < Real.exp (1 / (16 * a)) := Real.exp_pos _
    have hlast : (0:ℝ) ≤ decayCoeff (2 * (4 * rs.length + 1)) M
              (∑ j ∈ Finset.range (2 * (4 * rs.length + 1) + 1), Mt j)
            * (1 / a) ^ (2 * (4 * rs.length + 1) + 1) * Real.exp (1 / (16 * a)) :=
      mul_nonneg (mul_nonneg hD hpow) hexp.le
    have hfirst : (0:ℝ) ≤ (annihilatorPolyBoundConst rs) ^ 2 * (4 : ℝ) ^ (4 * rs.length)
        * (2 : ℝ) ^ (4 * rs.length + 1) * farSup a (7 / 8) := by positivity
    exact mul_nonneg hfirst hlast
  linarith

/-- **THE PER-ZERO FAR BOUND, weighted form.** -/
private theorem far_key_bound
    (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (μ M : ℝ) (hM : 0 ≤ M) (hμ : |μ| ≤ M)
    (Mt : ℕ → ℝ) (hMt0 : ∀ n, 0 ≤ Mt n)
    (hMt : ∀ (n : ℕ) (K w : ℝ), |iteratedDeriv n (taper K) w| ≤ Mt n)
    (rs : List ℂ) (ρ' : XiZeros)
    (hfar1 : 7 / 8 ≤ |ρ'.val.im + μ|) (hfar2 : 7 / 8 ≤ |ρ'.val.im - μ|) :
    (1 + ρ'.val.im ^ 2)
        * |(zeroTransform (annihilatorOp rs (taperWindow a μ (windowLevelAt (1 / a))
            (one_lt_windowLevelAt_inv a ha))) ρ'.val).re|
      ≤ farConst a M Mt rs := by
  set n : ℕ := rs.length with hndef
  set m : ℕ := 4 * n + 1 with hmdef
  set g : ℝ → ℝ := taperWindow a μ (windowLevelAt (1 / a)) (one_lt_windowLevelAt_inv a ha)
    with hgdef
  have hwin : IsWindow (windowLevelAt (1 / a)) g := isWindow_taperWindow _ _ _ _
  set u : ℝ := 1 + ρ'.val.im ^ 2 with hudef
  have hu1 : (1:ℝ) ≤ u := by rw [hudef]; nlinarith [sq_nonneg ρ'.val.im]
  have hu0 : (0:ℝ) < u := by linarith
  set S : ℝ := farSup a (7 / 8) with hSdef
  have hS0 : 0 ≤ S := farSup_nonneg a (7 / 8)
  set Crs : ℝ := annihilatorPolyBoundConst rs with hCrsdef
  have hCrs0 : 0 ≤ Crs := annihilatorPolyBoundConst_nonneg rs
  -- the structural bridge
  have hstruct := zeroTransform_annihilator_dressed_bound hwin rs ρ'.val
  have hpoly := annihilatorPolyBound_sq_le rs ρ'
  rw [← hCrsdef, ← hndef, ← hudef] at hpoly
  -- the far-zero envelope
  have hstripsq := xiZero_shift_sq_lt_quarter ρ'
  have hsup : ‖mellinWindow g ρ'.val‖ ≤ S :=
    norm_mellinWindow_taperWindow_le_farSup a ha μ (7 / 8) (by norm_num) ρ'.val hstripsq
      hfar1 hfar2
  have hdecay0 := norm_mellinWindow_taperWindow_pow_le_majorant m M hM a μ ha ha1 hμ Mt hMt0 hMt
    ρ'.val (xiZero_abs_shift_le ρ')
  rw [← hgdef] at hdecay0
  clear_value n m g u S Crs
  have hMnn : (0:ℝ) ≤ ‖mellinWindow g ρ'.val‖ := norm_nonneg _
  have hpow0 : (0:ℝ) ≤ u ^ (4 * n) := by positivity
  by_cases hlow : ρ'.val.im ^ 2 ≤ 1
  · -- LOW regime: the polynomial is bounded outright
    have hu2 : u ≤ 2 := by rw [hudef]; linarith
    have hupow : u ^ (4 * n) ≤ (2:ℝ) ^ (4 * n) := pow_le_pow_left₀ (by linarith) hu2 _
    have hsq : ‖mellinWindow g ρ'.val‖ ^ 2 ≤ S ^ 2 := by
      nlinarith [hsup, hMnn, hS0]
    have hchain : |(zeroTransform (annihilatorOp rs g) ρ'.val).re|
        ≤ Crs ^ 2 * (4:ℝ) ^ (4 * n) * (2:ℝ) ^ (4 * n) * S ^ 2 := by
      refine le_trans hstruct ?_
      have hA : (annihilatorPolyBound rs ρ'.val) ^ 2
          ≤ Crs ^ 2 * (4:ℝ) ^ (4 * n) * (2:ℝ) ^ (4 * n) := by
        refine le_trans hpoly ?_
        have hbb : (0:ℝ) ≤ Crs ^ 2 * (4:ℝ) ^ (4 * n) := by positivity
        exact mul_le_mul_of_nonneg_left hupow hbb
      have hB : (0:ℝ) ≤ (annihilatorPolyBound rs ρ'.val) ^ 2 := sq_nonneg _
      have hC : (0:ℝ) ≤ Crs ^ 2 * (4:ℝ) ^ (4 * n) * (2:ℝ) ^ (4 * n) := by positivity
      have hsq0 : (0:ℝ) ≤ ‖mellinWindow g ρ'.val‖ ^ 2 := sq_nonneg _
      exact mul_le_mul hA hsq hsq0 hC
    have hfinal : u * |(zeroTransform (annihilatorOp rs g) ρ'.val).re|
        ≤ 2 * Crs ^ 2 * (8:ℝ) ^ (4 * n) * S ^ 2 := by
      have habs0 : (0:ℝ) ≤ |(zeroTransform (annihilatorOp rs g) ρ'.val).re| := abs_nonneg _
      have h8 : (4:ℝ) ^ (4 * n) * (2:ℝ) ^ (4 * n) = (8:ℝ) ^ (4 * n) := by
        rw [← mul_pow]; norm_num
      have hstep : u * |(zeroTransform (annihilatorOp rs g) ρ'.val).re|
          ≤ 2 * (Crs ^ 2 * (4:ℝ) ^ (4 * n) * (2:ℝ) ^ (4 * n) * S ^ 2) := by
        have h1 : u * |(zeroTransform (annihilatorOp rs g) ρ'.val).re|
            ≤ 2 * |(zeroTransform (annihilatorOp rs g) ρ'.val).re| :=
          mul_le_mul_of_nonneg_right hu2 habs0
        have h2 : (2:ℝ) * |(zeroTransform (annihilatorOp rs g) ρ'.val).re|
            ≤ 2 * (Crs ^ 2 * (4:ℝ) ^ (4 * n) * (2:ℝ) ^ (4 * n) * S ^ 2) :=
          mul_le_mul_of_nonneg_left hchain (by norm_num)
        linarith
      calc u * |(zeroTransform (annihilatorOp rs g) ρ'.val).re|
          ≤ 2 * (Crs ^ 2 * (4:ℝ) ^ (4 * n) * (2:ℝ) ^ (4 * n) * S ^ 2) := hstep
        _ = 2 * Crs ^ 2 * (8:ℝ) ^ (4 * n) * S ^ 2 := by rw [← h8]; ring
    have hrest : (0:ℝ) ≤ Crs ^ 2 * (4 : ℝ) ^ (4 * n) * (2 : ℝ) ^ (4 * n + 1) * S
        * (decayCoeff (2 * (4 * n + 1)) M (∑ j ∈ Finset.range (2 * (4 * n + 1) + 1), Mt j)
            * (1 / a) ^ (2 * (4 * n + 1) + 1) * Real.exp (1 / (16 * a))) := by
      have hD := decayCoeff_nonneg (2 * (4 * n + 1)) M
        (∑ j ∈ Finset.range (2 * (4 * n + 1) + 1), Mt j) hM (Finset.sum_nonneg fun j _ => hMt0 j)
      have hpow : (0:ℝ) ≤ (1 / a) ^ (2 * (4 * n + 1) + 1) := by positivity
      have hexp : (0:ℝ) < Real.exp (1 / (16 * a)) := Real.exp_pos _
      have hfirst : (0:ℝ) ≤ Crs ^ 2 * (4 : ℝ) ^ (4 * n) * (2 : ℝ) ^ (4 * n + 1) * S := by
        positivity
      exact mul_nonneg hfirst (mul_nonneg (mul_nonneg hD hpow) hexp.le)
    have hfc : farConst a M Mt rs
        = 2 * Crs ^ 2 * (8:ℝ) ^ (4 * n) * S ^ 2
          + Crs ^ 2 * (4 : ℝ) ^ (4 * n) * (2 : ℝ) ^ (4 * n + 1) * S
            * (decayCoeff (2 * (4 * n + 1)) M (∑ j ∈ Finset.range (2 * (4 * n + 1) + 1), Mt j)
              * (1 / a) ^ (2 * (4 * n + 1) + 1) * Real.exp (1 / (16 * a))) := by
      rw [hCrsdef, hSdef, hndef]
      rfl
    rw [hfc]
    linarith [hfinal, hrest]
  · -- HIGH regime: the `2m`-fold decay
    have him1 : 1 < ρ'.val.im ^ 2 := by push_neg at hlow; linarith
    have hshift : u / 2 ≤ ‖ρ'.val - 1 / 2‖ ^ 2 := by
      rw [norm_shift_sq, hudef]
      nlinarith [sq_nonneg (ρ'.val.re - 1 / 2), him1]
    have hdecay := hdecay0
    set Dec : ℝ := decayCoeff (2 * m) M (∑ j ∈ Finset.range (2 * m + 1), Mt j)
      * (1 / a) ^ (2 * m + 1) * Real.exp (1 / (16 * a)) with hDecdef
    have hDec0 : 0 ≤ Dec := by
      have hD := decayCoeff_nonneg (2 * m) M (∑ j ∈ Finset.range (2 * m + 1), Mt j) hM
        (Finset.sum_nonneg fun j _ => hMt0 j)
      have hpow : (0:ℝ) ≤ (1 / a) ^ (2 * m + 1) := by positivity
      have hexp : (0:ℝ) < Real.exp (1 / (16 * a)) := Real.exp_pos _
      rw [hDecdef]
      exact mul_nonneg (mul_nonneg hD hpow) hexp.le
    clear_value Dec
    -- transfer the decay to a bound on ‖M‖ itself
    have hpowu : (u / 2) ^ m ≤ ‖ρ'.val - 1 / 2‖ ^ (2 * m) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) hshift m
    have hMle : (u / 2) ^ m * ‖mellinWindow g ρ'.val‖ ≤ Dec := by
      refine le_trans ?_ hdecay
      exact mul_le_mul_of_nonneg_right hpowu hMnn
    -- assemble
    have hupos : (0:ℝ) < (u / 2) ^ m := by positivity
    have hkey : u ^ (4 * n) * ‖mellinWindow g ρ'.val‖ ^ 2
        ≤ (2:ℝ) ^ m * Dec * S / u := by
      have h1 : ‖mellinWindow g ρ'.val‖ ^ 2
          ≤ ‖mellinWindow g ρ'.val‖ * S := by nlinarith [hsup, hMnn]
      have h2 : u ^ (4 * n) * (‖mellinWindow g ρ'.val‖ * S)
          ≤ u ^ (4 * n) * ((Dec / (u / 2) ^ m) * S) := by
        have hMdiv : ‖mellinWindow g ρ'.val‖ ≤ Dec / (u / 2) ^ m := by
          rw [le_div_iff₀ hupos]
          calc ‖mellinWindow g ρ'.val‖ * (u / 2) ^ m
              = (u / 2) ^ m * ‖mellinWindow g ρ'.val‖ := by ring
            _ ≤ Dec := hMle
        have := mul_le_mul_of_nonneg_right hMdiv hS0
        exact mul_le_mul_of_nonneg_left this hpow0
      have h3 : u ^ (4 * n) * ((Dec / (u / 2) ^ m) * S) = (2:ℝ) ^ m * Dec * S / u := by
        have hune : u ≠ 0 := ne_of_gt hu0
        have hupow_ne : u ^ (4 * n) ≠ 0 := pow_ne_zero _ hune
        rw [hmdef, div_pow, pow_succ, pow_succ]
        field_simp
      calc u ^ (4 * n) * ‖mellinWindow g ρ'.val‖ ^ 2
          ≤ u ^ (4 * n) * (‖mellinWindow g ρ'.val‖ * S) := mul_le_mul_of_nonneg_left h1 hpow0
        _ ≤ u ^ (4 * n) * ((Dec / (u / 2) ^ m) * S) := h2
        _ = (2:ℝ) ^ m * Dec * S / u := h3
    have hchain : |(zeroTransform (annihilatorOp rs g) ρ'.val).re|
        ≤ Crs ^ 2 * (4:ℝ) ^ (4 * n) * ((2:ℝ) ^ m * Dec * S / u) := by
      refine le_trans hstruct ?_
      have hstep : (annihilatorPolyBound rs ρ'.val) ^ 2 * ‖mellinWindow g ρ'.val‖ ^ 2
          ≤ (Crs ^ 2 * (4:ℝ) ^ (4 * n) * u ^ (4 * n)) * ‖mellinWindow g ρ'.val‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hpoly (sq_nonneg _)
      have hcoef : (0:ℝ) ≤ Crs ^ 2 * (4:ℝ) ^ (4 * n) := by positivity
      have hstep2 : (Crs ^ 2 * (4:ℝ) ^ (4 * n)) * (u ^ (4 * n) * ‖mellinWindow g ρ'.val‖ ^ 2)
          ≤ (Crs ^ 2 * (4:ℝ) ^ (4 * n)) * ((2:ℝ) ^ m * Dec * S / u) :=
        mul_le_mul_of_nonneg_left hkey hcoef
      calc (annihilatorPolyBound rs ρ'.val) ^ 2 * ‖mellinWindow g ρ'.val‖ ^ 2
          ≤ (Crs ^ 2 * (4:ℝ) ^ (4 * n) * u ^ (4 * n)) * ‖mellinWindow g ρ'.val‖ ^ 2 := hstep
        _ = (Crs ^ 2 * (4:ℝ) ^ (4 * n)) * (u ^ (4 * n) * ‖mellinWindow g ρ'.val‖ ^ 2) := by ring
        _ ≤ (Crs ^ 2 * (4:ℝ) ^ (4 * n)) * ((2:ℝ) ^ m * Dec * S / u) := hstep2
        _ = Crs ^ 2 * (4:ℝ) ^ (4 * n) * ((2:ℝ) ^ m * Dec * S / u) := by ring
    have hfinal : u * |(zeroTransform (annihilatorOp rs g) ρ'.val).re|
        ≤ Crs ^ 2 * (4:ℝ) ^ (4 * n) * (2:ℝ) ^ m * S * Dec := by
      have h1 : u * |(zeroTransform (annihilatorOp rs g) ρ'.val).re|
          ≤ u * (Crs ^ 2 * (4:ℝ) ^ (4 * n) * ((2:ℝ) ^ m * Dec * S / u)) :=
        mul_le_mul_of_nonneg_left hchain hu0.le
      have h2 : u * (Crs ^ 2 * (4:ℝ) ^ (4 * n) * ((2:ℝ) ^ m * Dec * S / u))
          = Crs ^ 2 * (4:ℝ) ^ (4 * n) * (2:ℝ) ^ m * S * Dec := by
        field_simp
      linarith [h1, h2]
    have hfirst : (0:ℝ) ≤ 2 * Crs ^ 2 * (8 : ℝ) ^ (4 * n) * S ^ 2 := by positivity
    have hfc : farConst a M Mt rs
        = 2 * Crs ^ 2 * (8:ℝ) ^ (4 * n) * S ^ 2
          + Crs ^ 2 * (4:ℝ) ^ (4 * n) * (2:ℝ) ^ m * S * Dec := by
      rw [hCrsdef, hSdef, hDecdef, hmdef, hndef]
      unfold farConst
      ring
    rw [hfc]
    linarith [hfinal, hfirst]

/-- **The far-zero term, in `weilForm_neg_of_annihilated_near_of_dominated_far`'s shape.** -/
private theorem far_term_le
    (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (μ M : ℝ) (hM : 0 ≤ M) (hμ : |μ| ≤ M)
    (Mt : ℕ → ℝ) (hMt0 : ∀ n, 0 ≤ Mt n)
    (hMt : ∀ (n : ℕ) (K w : ℝ), |iteratedDeriv n (taper K) w| ≤ Mt n)
    (rs : List ℂ) (ρ' : XiZeros)
    (hfar1 : 7 / 8 ≤ |ρ'.val.im + μ|) (hfar2 : 7 / 8 ≤ |ρ'.val.im - μ|) :
    |(xiDivisor ρ'.val : ℝ)
        * (zeroTransform (annihilatorOp rs (taperWindow a μ (windowLevelAt (1 / a))
            (one_lt_windowLevelAt_inv a ha))) ρ'.val).re|
      ≤ farConst a M Mt rs * zeroWeight ρ' := by
  have hkey := far_key_bound a ha ha1 μ M hM hμ Mt hMt0 hMt rs ρ' hfar1 hfar2
  have hfc0 : 0 ≤ farConst a M Mt rs := farConst_nonneg a M hM Mt hMt0 rs ha
  have hm0 : (0:ℝ) ≤ (xiDivisor ρ'.val : ℝ) := xiDivisor_nonneg _
  have hu0 : (0:ℝ) < 1 + ρ'.val.im ^ 2 := by positivity
  have hn0 : (0:ℝ) < ‖ρ'.val‖ ^ 2 := xiZero_norm_sq_pos ρ'
  have hle : ‖ρ'.val‖ ^ 2 ≤ 1 + ρ'.val.im ^ 2 := xiZero_norm_sq_le ρ'
  have h1 : |(zeroTransform (annihilatorOp rs (taperWindow a μ (windowLevelAt (1 / a))
        (one_lt_windowLevelAt_inv a ha))) ρ'.val).re|
      ≤ farConst a M Mt rs / (1 + ρ'.val.im ^ 2) := by
    rw [le_div_iff₀ hu0]
    linarith [hkey]
  have h2 : farConst a M Mt rs / (1 + ρ'.val.im ^ 2) ≤ farConst a M Mt rs / ‖ρ'.val‖ ^ 2 :=
    div_le_div_of_nonneg_left hfc0 hn0 hle
  rw [abs_mul, abs_of_nonneg hm0]
  calc (xiDivisor ρ'.val : ℝ)
        * |(zeroTransform (annihilatorOp rs (taperWindow a μ (windowLevelAt (1 / a))
            (one_lt_windowLevelAt_inv a ha))) ρ'.val).re|
      ≤ (xiDivisor ρ'.val : ℝ) * (farConst a M Mt rs / ‖ρ'.val‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (le_trans h1 h2) hm0
    _ = farConst a M Mt rs * ((xiDivisor ρ'.val : ℝ) / ‖ρ'.val‖ ^ 2) := by ring
    _ = farConst a M Mt rs * zeroWeight ρ' := rfl

/-- The far-zero sup's own exponential rate: `exp(-(33/256)/a)` at `R = 7/8`. -/
private theorem farSup_le_rate (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) :
    farSup a (7 / 8)
      ≤ (2 * Real.sqrt Real.pi + 4 / 3) * ((1 / a) * Real.exp (-(33 / 256 * (1 / a)))) := by
  have hane : a ≠ 0 := ne_of_gt ha
  have hinv : 1 ≤ 1 / a := by rw [le_div_iff₀ ha]; linarith
  have hexpeq : ((1:ℝ) / 4 - (7 / 8 : ℝ) ^ 2) / (4 * a) = -(33 / 256 * (1 / a)) := by
    field_simp
    ring
  have hE : (0:ℝ) < Real.exp (-(33 / 256 * (1 / a))) := Real.exp_pos _
  have hsq : Real.sqrt (Real.pi / a) ≤ Real.sqrt Real.pi * (1 / a) := by
    have hsplit : Real.sqrt (Real.pi / a) = Real.sqrt Real.pi * Real.sqrt (1 / a) := by
      rw [show Real.pi / a = Real.pi * (1 / a) by ring, Real.sqrt_mul Real.pi_pos.le]
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left (sqrt_le_self_of_one_le hinv) (Real.sqrt_nonneg _)
  have h1 : 2 * Real.sqrt (Real.pi / a) * Real.exp (((1:ℝ) / 4 - (7 / 8 : ℝ) ^ 2) / (4 * a))
      ≤ 2 * Real.sqrt Real.pi * ((1 / a) * Real.exp (-(33 / 256 * (1 / a)))) := by
    rw [hexpeq]
    have hsqrt0 : (0:ℝ) ≤ Real.sqrt (Real.pi / a) := Real.sqrt_nonneg _
    nlinarith [hsq, hE, Real.sqrt_nonneg Real.pi, hsqrt0]
  have h2 : (4 / 3 : ℝ) * Real.exp (-(1 / (2 * a)))
      ≤ (4 / 3) * ((1 / a) * Real.exp (-(33 / 256 * (1 / a)))) := by
    have hstep : Real.exp (-(1 / (2 * a))) ≤ Real.exp (-(33 / 256 * (1 / a))) := by
      refine Real.exp_le_exp.mpr ?_
      have hrw : (1:ℝ) / (2 * a) = (1 / 2) * (1 / a) := by field_simp
      rw [hrw]
      nlinarith [hinv]
    nlinarith [hstep, hE, hinv]
  unfold farSup
  linarith

/-- The far-tail constant's own `a`-free coefficient. -/
private noncomputable def farRateConst (M : ℝ) (Mt : ℕ → ℝ) (rs : List ℂ) : ℝ :=
  2 * (annihilatorPolyBoundConst rs) ^ 2 * (8 : ℝ) ^ (4 * rs.length)
      * (2 * Real.sqrt Real.pi + 4 / 3) ^ 2
    + (annihilatorPolyBoundConst rs) ^ 2 * (4 : ℝ) ^ (4 * rs.length)
        * (2 : ℝ) ^ (4 * rs.length + 1) * (2 * Real.sqrt Real.pi + 4 / 3)
        * decayCoeff (2 * (4 * rs.length + 1)) M
            (∑ j ∈ Finset.range (2 * (4 * rs.length + 1) + 1), Mt j)

/-- **THE FAR-TAIL RATE.** The far constant is `O((1/a)^{2m+2}·exp(-(17/256)/a))` — the
resonance-suppressed envelope's `exp(-(33/256)/a)` (at `R = 7/8`) beating the `2m`-fold
decay's `exp(1/(16a)) = exp((16/256)/a)` ceiling with `17/256 > 0` to spare. This is the
inequality `TaperAssembly.margin_ceiling_lt_strip_cap` shows is UNAVAILABLE to any route
that discards the resonance factor. -/
private theorem farConst_le_rate (M : ℝ) (hM : 0 ≤ M) (Mt : ℕ → ℝ) (hMt0 : ∀ n, 0 ≤ Mt n)
    (rs : List ℂ) (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) :
    farConst a M Mt rs
      ≤ farRateConst M Mt rs
        * ((1 / a) ^ (2 * (4 * rs.length + 1) + 2) * Real.exp (-(17 / 256 * (1 / a)))) := by
  have hane : a ≠ 0 := ne_of_gt ha
  have hinv : (1:ℝ) ≤ 1 / a := by rw [le_div_iff₀ ha]; linarith
  have hinv0 : (0:ℝ) < 1 / a := by linarith
  set n : ℕ := rs.length with hndef
  set m : ℕ := 4 * n + 1 with hmdef
  set u : ℝ := 1 / a with hudef
  set P : ℝ := 2 * Real.sqrt Real.pi + 4 / 3 with hPdef
  have hP0 : (0:ℝ) < P := by
    rw [hPdef]; have := Real.sqrt_nonneg Real.pi; linarith
  set E : ℝ := Real.exp (-(17 / 256 * u)) with hEdef
  have hE0 : (0:ℝ) < E := Real.exp_pos _
  set Crs : ℝ := annihilatorPolyBoundConst rs with hCrsdef
  have hCrs0 : 0 ≤ Crs := annihilatorPolyBoundConst_nonneg rs
  set Dcoef : ℝ := decayCoeff (2 * m) M (∑ j ∈ Finset.range (2 * m + 1), Mt j) with hDcoefdef
  have hDcoef0 : 0 ≤ Dcoef :=
    decayCoeff_nonneg _ M _ hM (Finset.sum_nonneg fun j _ => hMt0 j)
  have hS0 : 0 ≤ farSup a (7 / 8) := farSup_nonneg a (7 / 8)
  have hSle : farSup a (7 / 8) ≤ P * (u * Real.exp (-(33 / 256 * u))) := farSup_le_rate a ha ha1
  have hupow : u ^ 2 ≤ u ^ (2 * m + 2) := by
    refine pow_le_pow_right₀ hinv ?_
    omega
  have hexp1 : Real.exp (-(33 / 256 * u)) * Real.exp (-(33 / 256 * u)) ≤ E := by
    rw [← Real.exp_add, hEdef]
    refine Real.exp_le_exp.mpr ?_
    nlinarith [hinv0]
  have hexp2 : Real.exp (-(33 / 256 * u)) * Real.exp (1 / (16 * a)) = E := by
    rw [← Real.exp_add, hEdef]
    congr 1
    rw [hudef]
    field_simp
    ring
  -- the squared (low-regime) leg
  have hT2 : (P * (u * Real.exp (-(33 / 256 * u)))) ^ 2 ≤ P ^ 2 * (u ^ (2 * m + 2) * E) := by
    have hexp0 : (0:ℝ) < Real.exp (-(33 / 256 * u)) := Real.exp_pos _
    have hstep : u ^ 2 * (Real.exp (-(33 / 256 * u)) * Real.exp (-(33 / 256 * u)))
        ≤ u ^ (2 * m + 2) * E := by
      have h1 : u ^ 2 * (Real.exp (-(33 / 256 * u)) * Real.exp (-(33 / 256 * u)))
          ≤ u ^ 2 * E := by
        exact mul_le_mul_of_nonneg_left hexp1 (by positivity)
      have h2 : u ^ 2 * E ≤ u ^ (2 * m + 2) * E := mul_le_mul_of_nonneg_right hupow hE0.le
      linarith
    nlinarith [hstep, sq_nonneg P, hP0]
  have hSsq : (farSup a (7 / 8)) ^ 2 ≤ P ^ 2 * (u ^ (2 * m + 2) * E) := by
    have hsq : (farSup a (7 / 8)) ^ 2 ≤ (P * (u * Real.exp (-(33 / 256 * u)))) ^ 2 := by
      have hnn : (0:ℝ) ≤ P * (u * Real.exp (-(33 / 256 * u))) := by
        have := (Real.exp_pos (-(33 / 256 * u))).le
        positivity
      exact pow_le_pow_left₀ hS0 hSle 2
    linarith [hsq, hT2]
  -- the mixed (high-regime) leg
  have hSD : farSup a (7 / 8) * (Dcoef * u ^ (2 * m + 1) * Real.exp (1 / (16 * a)))
      ≤ P * Dcoef * (u ^ (2 * m + 2) * E) := by
    have hDnn : (0:ℝ) ≤ Dcoef * u ^ (2 * m + 1) * Real.exp (1 / (16 * a)) := by
      have := (Real.exp_pos (1 / (16 * a))).le
      have hp : (0:ℝ) ≤ u ^ (2 * m + 1) := by positivity
      exact mul_nonneg (mul_nonneg hDcoef0 hp) this
    have hstep : farSup a (7 / 8) * (Dcoef * u ^ (2 * m + 1) * Real.exp (1 / (16 * a)))
        ≤ (P * (u * Real.exp (-(33 / 256 * u))))
          * (Dcoef * u ^ (2 * m + 1) * Real.exp (1 / (16 * a))) :=
      mul_le_mul_of_nonneg_right hSle hDnn
    have heq : (P * (u * Real.exp (-(33 / 256 * u))))
          * (Dcoef * u ^ (2 * m + 1) * Real.exp (1 / (16 * a)))
        = P * Dcoef * (u ^ (2 * m + 2) * E) := by
      rw [← hexp2]
      rw [show (2 * m + 2) = (2 * m + 1) + 1 by omega, pow_succ]
      ring
    linarith [hstep, heq]
  -- assemble
  have hfc : farConst a M Mt rs
      = 2 * Crs ^ 2 * (8:ℝ) ^ (4 * n) * (farSup a (7 / 8)) ^ 2
        + Crs ^ 2 * (4:ℝ) ^ (4 * n) * (2:ℝ) ^ (4 * n + 1) * farSup a (7 / 8)
          * (Dcoef * u ^ (2 * m + 1) * Real.exp (1 / (16 * a))) := by
    rw [hCrsdef, hDcoefdef, hudef, hmdef, hndef]
    rfl
  have hfrc : farRateConst M Mt rs
      = 2 * Crs ^ 2 * (8:ℝ) ^ (4 * n) * P ^ 2
        + Crs ^ 2 * (4:ℝ) ^ (4 * n) * (2:ℝ) ^ (4 * n + 1) * P * Dcoef := by
    rw [hCrsdef, hDcoefdef, hPdef, hmdef, hndef]
    rfl
  rw [hfc, hfrc]
  have hA0 : (0:ℝ) ≤ 2 * Crs ^ 2 * (8:ℝ) ^ (4 * n) := by positivity
  have hB0 : (0:ℝ) ≤ Crs ^ 2 * (4:ℝ) ^ (4 * n) * (2:ℝ) ^ (4 * n + 1) := by positivity
  have h1 : 2 * Crs ^ 2 * (8:ℝ) ^ (4 * n) * (farSup a (7 / 8)) ^ 2
      ≤ 2 * Crs ^ 2 * (8:ℝ) ^ (4 * n) * (P ^ 2 * (u ^ (2 * m + 2) * E)) :=
    mul_le_mul_of_nonneg_left hSsq hA0
  have h2 : Crs ^ 2 * (4:ℝ) ^ (4 * n) * (2:ℝ) ^ (4 * n + 1) * farSup a (7 / 8)
        * (Dcoef * u ^ (2 * m + 1) * Real.exp (1 / (16 * a)))
      ≤ Crs ^ 2 * (4:ℝ) ^ (4 * n) * (2:ℝ) ^ (4 * n + 1) * (P * Dcoef * (u ^ (2 * m + 2) * E)) := by
    have := mul_le_mul_of_nonneg_left hSD hB0
    calc Crs ^ 2 * (4:ℝ) ^ (4 * n) * (2:ℝ) ^ (4 * n + 1) * farSup a (7 / 8)
          * (Dcoef * u ^ (2 * m + 1) * Real.exp (1 / (16 * a)))
        = Crs ^ 2 * (4:ℝ) ^ (4 * n) * (2:ℝ) ^ (4 * n + 1)
            * (farSup a (7 / 8) * (Dcoef * u ^ (2 * m + 1) * Real.exp (1 / (16 * a)))) := by ring
      _ ≤ Crs ^ 2 * (4:ℝ) ^ (4 * n) * (2:ℝ) ^ (4 * n + 1) * (P * Dcoef * (u ^ (2 * m + 2) * E)) :=
          this
  have hfinal : (2 * Crs ^ 2 * (8:ℝ) ^ (4 * n) * P ^ 2
        + Crs ^ 2 * (4:ℝ) ^ (4 * n) * (2:ℝ) ^ (4 * n + 1) * P * Dcoef) * (u ^ (2 * m + 2) * E)
      = 2 * Crs ^ 2 * (8:ℝ) ^ (4 * n) * (P ^ 2 * (u ^ (2 * m + 2) * E))
        + Crs ^ 2 * (4:ℝ) ^ (4 * n) * (2:ℝ) ^ (4 * n + 1) * (P * Dcoef * (u ^ (2 * m + 2) * E)) := by
    ring
  rw [hfinal]
  linarith [h1, h2]

/-- **The far constant vanishes as `a → 0⁺`** — item (v)'s comparison, for the leg that wins. -/
private theorem tendsto_farConst (M : ℝ) (hM : 0 ≤ M) (Mt : ℕ → ℝ) (hMt0 : ∀ n, 0 ≤ Mt n)
    (rs : List ℂ) :
    Filter.Tendsto (fun a : ℝ => farConst a M Mt rs) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hev0 : ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0), (0:ℝ) < a :=
    Filter.eventually_of_mem self_mem_nhdsWithin (fun x hx => hx)
  have hev1 : ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0), a ≤ 1 := by
    have h : Set.Iio (1:ℝ) ∈ nhds (0:ℝ) := isOpen_Iio.mem_nhds (by norm_num)
    exact Filter.eventually_of_mem (nhdsWithin_le_nhds h) (fun x hx => le_of_lt hx)
  have hrate := TaperAssembly.tendsto_annulusRate_atZero (2 * (4 * rs.length + 1) + 2) 0
    (show (0:ℝ) < 17 / 256 by norm_num)
  have hmul := hrate.const_mul (farRateConst M Mt rs)
  rw [mul_zero] at hmul
  simp only [zero_add] at hmul
  refine squeeze_zero' ?_ ?_ hmul
  · filter_upwards [hev0] with a h0
    exact farConst_nonneg a M hM Mt hMt0 rs h0
  · filter_upwards [hev0, hev1] with a h0 h1
    exact farConst_le_rate M hM Mt hMt0 rs a h0 h1

private lemma complex_sq_re' (z : ℂ) : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by
  rw [pow_two, Complex.mul_re]; ring

private lemma re_im_transfer' (D G : ℂ) (E : ℝ) (hDG : ‖D - G‖ ≤ E) :
    |D.re| ≤ |G.re| + E ∧ |G.im| - E ≤ |D.im| := by
  have h1 : |D.re| ≤ |G.re| + ‖D - G‖ := by
    have hre : (D - G).re = D.re - G.re := Complex.sub_re D G
    calc |D.re| = |G.re + (D - G).re| := by rw [hre]; ring_nf
      _ ≤ |G.re| + |(D - G).re| := abs_add_le _ _
      _ ≤ |G.re| + ‖D - G‖ := by linarith [Complex.abs_re_le_norm (D - G)]
  have h2 : |G.im| - ‖D - G‖ ≤ |D.im| := by
    have hh1 : |(D - G).im| ≤ ‖D - G‖ := Complex.abs_im_le_norm _
    have hh2 : |G.im| - |D.im| ≤ |G.im - D.im| := abs_sub_abs_le_abs_sub _ _
    have hh3 : |G.im - D.im| = |(D - G).im| := by rw [Complex.sub_im, abs_sub_comm]
    linarith
  exact ⟨by linarith, by linarith⟩

private lemma sq_transfer' (D G : ℂ) (E : ℝ) (hE : 0 ≤ E) (hDG : ‖D - G‖ ≤ E)
    (hGim : E ≤ |G.im|) :
    (|G.im| - E) ^ 2 - (|G.re| + E) ^ 2 ≤ D.im ^ 2 - D.re ^ 2 := by
  obtain ⟨h1, h2⟩ := re_im_transfer' D G E hDG
  have hnn1 : (0 : ℝ) ≤ |G.im| - E := by linarith
  have hnn2 : (0 : ℝ) ≤ |D.re| := abs_nonneg _
  have hsq1 : (|G.im| - E) ^ 2 ≤ |D.im| ^ 2 := pow_le_pow_left₀ hnn1 h2 2
  have hsq2 : |D.re| ^ 2 ≤ (|G.re| + E) ^ 2 := pow_le_pow_left₀ hnn2 h1 2
  have heq1 : |D.im| ^ 2 = D.im ^ 2 := sq_abs _
  have heq2 : |D.re| ^ 2 = D.re ^ 2 := sq_abs _
  linarith [hsq1, hsq2, heq1, heq2]

/-- **The quantitative margin on the taper carrier.** -/
private theorem neg_zeroTransform_taperWindow_ge (ρ₀ : ℂ) (hσ : ρ₀.re ≠ 1 / 2) (hγ : ρ₀.im ≠ 0)
    (hstrip : |ρ₀.re - 1 / 2| < 2)
    (a : ℝ) (ha : 0 < a) (haT : a < tunedWidth ρ₀ / 2)
    (haγ : a ≤ ρ₀.im ^ 2 / (2 * Real.log 2))
    (hEim : marginErrorBoundAt ρ₀ a (1 / a)
        ≤ |(mellinWindow (cosGaussWin a (resFreq ρ₀ a)) ρ₀).im|) :
    marginP a ^ 2 * (marginE0 ρ₀ a * (marginE0 ρ₀ a - 2 * marginEplus ρ₀ a))
        - 2 * marginErrorBoundAt ρ₀ a (1 / a) * marginP a
          * (2 * marginEplus ρ₀ a + marginE0 ρ₀ a)
      ≤ -(zeroTransform (taperWindow a (resFreq ρ₀ a) (windowLevelAt (1 / a))
            (one_lt_windowLevelAt_inv a ha)) ρ₀).re := by
  set μ : ℝ := resFreq ρ₀ a with hμdef
  set G : ℂ := mellinWindow (cosGaussWin a μ) ρ₀ with hGdef
  set E : ℝ := marginErrorBoundAt ρ₀ a (1 / a) with hEdef
  have hwin : IsWindow (windowLevelAt (1 / a))
      (taperWindow a μ (windowLevelAt (1 / a)) (one_lt_windowLevelAt_inv a ha)) :=
    isWindow_taperWindow _ _ _ _
  set D : ℂ := mellinWindow (taperWindow a μ (windowLevelAt (1 / a))
    (one_lt_windowLevelAt_inv a ha)) ρ₀ with hDdef
  have hn : |ρ₀.re - 1 / 2| / (2 * a) < 1 / a := lt_inv_of_abs_shift_lt_two a ha hstrip
  have hErr : ‖D - G‖ ≤ E :=
    mellinWindow_detunedWindow_error_bound_at_radius_taper ρ₀ a (1 / a) ha μ hn
      (one_lt_windowLevelAt_inv a ha)
  have hEnn : (0 : ℝ) ≤ E := by
    rw [hEdef]
    unfold marginErrorBoundAt
    have hd : 0 < a * (1 / a - |ρ₀.re - 1 / 2| / (2 * a)) := mul_pos ha (by linarith [hn])
    have h1 : 0 < 1 / (a * (1 / a - |ρ₀.re - 1 / 2| / (2 * a))) := by positivity
    exact le_of_lt (mul_pos (mul_pos h1 (Real.exp_pos _)) (Real.exp_pos _))
  have htransfer := sq_transfer' D G E hEnn hErr hEim
  have hzt : zeroTransform (taperWindow a μ (windowLevelAt (1 / a))
      (one_lt_windowLevelAt_inv a ha)) ρ₀ = D ^ 2 := by
    rw [hDdef]; exact zeroTransform_sq _ _ hwin ρ₀
  have hre2 : (zeroTransform (taperWindow a μ (windowLevelAt (1 / a))
      (one_lt_windowLevelAt_inv a ha)) ρ₀).re = D.re ^ 2 - D.im ^ 2 := by
    rw [hzt]; exact complex_sq_re' D
  obtain ⟨hmargin, hRebound, hImbound⟩ :=
    mellinWindow_cosGaussWin_margin_and_bounds ρ₀ hσ hγ a ha haT haγ
  rw [← hμdef, ← hGdef] at hmargin hRebound hImbound
  have h1 : |G.im| ^ 2 = G.im ^ 2 := sq_abs _
  have h2 : |G.re| ^ 2 = G.re ^ 2 := sq_abs _
  have hsplit : (|G.im| - E) ^ 2 - (|G.re| + E) ^ 2
      = (G.im ^ 2 - G.re ^ 2) - 2 * E * (|G.im| + |G.re|) := by
    have hexp1 : (|G.im| - E) ^ 2 = |G.im| ^ 2 - 2 * E * |G.im| + E ^ 2 := by ring
    have hexp2 : (|G.re| + E) ^ 2 = |G.re| ^ 2 + 2 * E * |G.re| + E ^ 2 := by ring
    rw [hexp1, hexp2, h1, h2]; ring
  have hbound2 : |G.im| + |G.re| ≤ marginP a * (2 * marginEplus ρ₀ a + marginE0 ρ₀ a) := by
    nlinarith [hRebound, hImbound]
  have hfinal : marginP a ^ 2 * (marginE0 ρ₀ a * (marginE0 ρ₀ a - 2 * marginEplus ρ₀ a))
      - 2 * E * marginP a * (2 * marginEplus ρ₀ a + marginE0 ρ₀ a)
    ≤ (|G.im| - E) ^ 2 - (|G.re| + E) ^ 2 := by
    rw [hsplit]
    nlinarith [hmargin, hbound2, hEnn]
  rw [hre2]
  linarith [hfinal, htransfer]

/-- The dial's error bound, majorized uniformly on the strip. -/
private theorem marginErrorBoundAt_inv_le (ρ₀ : ℂ) (a : ℝ) (ha : 0 < a)
    (hstrip : |ρ₀.re - 1 / 2| ≤ 1 / 2) :
    marginErrorBoundAt ρ₀ a (1 / a) ≤ (4 / 3) * Real.exp (-(1 / (2 * a))) := by
  have hc0 : (0:ℝ) ≤ |ρ₀.re - 1 / 2| := abs_nonneg _
  rw [marginErrorBoundAt_inv_eq ρ₀ a ha (by linarith)]
  have hfrac : 2 / (2 - |ρ₀.re - 1 / 2|) ≤ 4 / 3 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hexp : Real.exp ((|ρ₀.re - 1 / 2| - 1) / a) ≤ Real.exp (-(1 / (2 * a))) := by
    refine Real.exp_le_exp.mpr ?_
    rw [show -(1 / (2 * a)) = (-(1/2)) / a by field_simp, div_le_div_iff_of_pos_right ha]
    linarith
  have hepos : (0:ℝ) < Real.exp ((|ρ₀.re - 1 / 2| - 1) / a) := Real.exp_pos _
  calc 2 / (2 - |ρ₀.re - 1 / 2|) * Real.exp ((|ρ₀.re - 1 / 2| - 1) / a)
      ≤ (4 / 3) * Real.exp ((|ρ₀.re - 1 / 2| - 1) / a) :=
        mul_le_mul_of_nonneg_right hfrac hepos.le
    _ ≤ (4 / 3) * Real.exp (-(1 / (2 * a))) := mul_le_mul_of_nonneg_left hexp (by norm_num)

/-- **The off-resonant/resonant ratio, in closed form**: `E₊ = E₀ · exp(πγ₀/σ₀ − γ₀²/a)`. -/
private lemma margin_exponent_identity (σ g a : ℝ) (hσ : σ ≠ 0) (ha : a ≠ 0) :
    (σ ^ 2 - (2 * g - Real.pi * a / σ) ^ 2) / (4 * a)
      = (σ ^ 2 - (Real.pi * a / σ) ^ 2) / (4 * a) + (Real.pi * g / σ - g ^ 2 / a) := by
  field_simp
  ring

private theorem marginEplus_eq_mul (ρ₀ : ℂ) (hσ : ρ₀.re ≠ 1 / 2) (a : ℝ) (ha : 0 < a) :
    marginEplus ρ₀ a
      = marginE0 ρ₀ a
        * Real.exp (Real.pi * ρ₀.im / (ρ₀.re - 1 / 2) - ρ₀.im ^ 2 / a) := by
  have hσ0 : ρ₀.re - 1 / 2 ≠ 0 := sub_ne_zero.mpr hσ
  have hane : a ≠ 0 := ne_of_gt ha
  unfold marginEplus marginE0 detuning
  rw [← Real.exp_add]
  congr 1
  exact margin_exponent_identity (ρ₀.re - 1 / 2) ρ₀.im a hσ0 hane

/-- `exp(-(K/a)) → 0` as `a → 0⁺`, for `K > 0`. -/
private theorem tendsto_exp_neg_div_atZero {K : ℝ} (hK : 0 < K) :
    Filter.Tendsto (fun a : ℝ => Real.exp (-(K * (1 / a)))) (nhdsWithin 0 (Set.Ioi 0))
      (nhds 0) := by
  have h := TaperAssembly.tendsto_annulusRate_atZero 0 0 hK
  simpa using h

/-- `(1/a)·exp(-(K/a)) → 0` as `a → 0⁺`, for `K > 0`. -/
private theorem tendsto_inv_mul_exp_neg_div_atZero {K : ℝ} (hK : 0 < K) :
    Filter.Tendsto (fun a : ℝ => (1 / a) * Real.exp (-(K * (1 / a))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h := TaperAssembly.tendsto_annulusRate_atZero 1 0 hK
  simpa using h

/-- The eventual filter facts on `(0, ∞) ∋ a → 0⁺` used throughout Part 8. -/
private theorem eventually_pos_le_one :
    ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < a ∧ a ≤ 1 := by
  have hev0 : ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0), (0:ℝ) < a :=
    Filter.eventually_of_mem self_mem_nhdsWithin (fun x hx => hx)
  have hev1 : ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0), a ≤ 1 := by
    have h : Set.Iio (1:ℝ) ∈ nhds (0:ℝ) := isOpen_Iio.mem_nhds (by norm_num)
    exact Filter.eventually_of_mem (nhdsWithin_le_nhds h) (fun x hx => le_of_lt hx)
  filter_upwards [hev0, hev1] with a h0 h1 using ⟨h0, h1⟩

/-- Eventually `a ≤ c` for any `c > 0`. -/
private theorem eventually_le_const {c : ℝ} (hc : 0 < c) :
    ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0), a ≤ c := by
  have h : Set.Iio c ∈ nhds (0:ℝ) := isOpen_Iio.mem_nhds hc
  exact Filter.eventually_of_mem (nhdsWithin_le_nhds h) (fun x hx => le_of_lt hx)

/-- Eventually `a < c` for any `c > 0`. -/
private theorem eventually_lt_const {c : ℝ} (hc : 0 < c) :
    ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0), a < c := by
  have h : Set.Iio c ∈ nhds (0:ℝ) := isOpen_Iio.mem_nhds hc
  exact Filter.eventually_of_mem (nhdsWithin_le_nhds h) (fun x hx => hx)

/-- The margin's pure real arithmetic, on four opaque reals. -/
private lemma margin_arith (P E0 Ep Err : ℝ) (hP : 2 ≤ P) (hE0 : 1 ≤ E0) (hEp0 : 0 < Ep)
    (hEpq : Ep ≤ E0 / 4) (hErr0 : 0 ≤ Err) (hErrsmall : Err * P * E0 ≤ 1 / 12) :
    (2 : ℝ) ≤ P ^ 2 * (E0 * (E0 - 2 * Ep)) ∧ Err ≤ 1 / 24
      ∧ (1:ℝ) ≤ P ^ 2 * (E0 * (E0 - 2 * Ep)) - 2 * Err * P * (2 * Ep + E0) := by
  have hE00 : (0:ℝ) < E0 := by linarith
  have hP0 : (0:ℝ) < P := by linarith
  have hhalf : E0 / 2 ≤ E0 - 2 * Ep := by linarith
  have hX : (1:ℝ) / 2 ≤ E0 * (E0 - 2 * Ep) := by nlinarith
  have hPsq : (4:ℝ) ≤ P ^ 2 := by nlinarith
  have h1 : (2:ℝ) ≤ P ^ 2 * (E0 * (E0 - 2 * Ep)) := by nlinarith
  have hPE : (2:ℝ) ≤ P * E0 := by nlinarith
  have h2 : Err ≤ 1 / 24 := by nlinarith
  have hprod : Err * P * Ep ≤ Err * P * (E0 / 4) :=
    mul_le_mul_of_nonneg_left hEpq (mul_nonneg hErr0 hP0.le)
  have h3 : 2 * Err * P * (2 * Ep + E0) ≤ 1 / 4 := by nlinarith [hprod, hErrsmall]
  exact ⟨h1, h2, by linarith⟩

/-- **THE MARGIN, EVENTUALLY.** For every small enough width `a`, the taper window at the
resonant frequency has `Re (zeroTransform · ρ₀) ≤ −1` — a NEGATIVE, quantitative margin on
the taper carrier. -/
private theorem eventually_taper_margin (ρ₀ : ℂ) (hσ : ρ₀.re ≠ 1 / 2) (hγ : ρ₀.im ≠ 0)
    (hstrip : |ρ₀.re - 1 / 2| ≤ 1 / 2) :
    ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ hx : 1 < windowLevelAt (1 / a),
      (zeroTransform (taperWindow a (resFreq ρ₀ a) (windowLevelAt (1 / a)) hx) ρ₀).re ≤ -1 := by
  have hσ0 : ρ₀.re - 1 / 2 ≠ 0 := sub_ne_zero.mpr hσ
  have hσsq : (0:ℝ) < (ρ₀.re - 1 / 2) ^ 2 := by positivity
  have hγsq : (0:ℝ) < ρ₀.im ^ 2 := by positivity
  have hstripsq : (ρ₀.re - 1 / 2) ^ 2 ≤ 1 / 4 := by
    have := abs_le.mp hstrip
    nlinarith [this.1, this.2]
  -- (1) the resonant/off-resonant ratio vanishes
  have hratio : ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0),
      Real.exp (Real.pi * ρ₀.im / (ρ₀.re - 1 / 2) - ρ₀.im ^ 2 / a) ≤ 1 / 4 := by
    have hbase := (tendsto_exp_neg_div_atZero hγsq).const_mul
      (Real.exp (Real.pi * ρ₀.im / (ρ₀.re - 1 / 2)))
    rw [mul_zero] at hbase
    have hlt := hbase.eventually_lt_const (show (0:ℝ) < 1 / 4 by norm_num)
    filter_upwards [hlt, eventually_pos_le_one] with a hA hB
    have hane : a ≠ 0 := ne_of_gt hB.1
    have heq : Real.exp (Real.pi * ρ₀.im / (ρ₀.re - 1 / 2)) *
        Real.exp (-(ρ₀.im ^ 2 * (1 / a)))
        = Real.exp (Real.pi * ρ₀.im / (ρ₀.re - 1 / 2) - ρ₀.im ^ 2 / a) := by
      rw [← Real.exp_add]
      congr 1
      field_simp
      ring
    rw [heq] at hA
    linarith
  -- (2) the error times the margin's own scale vanishes
  have hErrP : ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (4 / 3) * Real.exp (-(1 / (2 * a))) * marginP a * marginE0 ρ₀ a ≤ 1 / 12 := by
    have hbase := (tendsto_inv_mul_exp_neg_div_atZero
      (show (0:ℝ) < 7 / 16 by norm_num)).const_mul (2 * Real.sqrt Real.pi / 3)
    rw [mul_zero] at hbase
    have hlt := hbase.eventually_lt_const (show (0:ℝ) < 1 / 12 by norm_num)
    filter_upwards [hlt, eventually_pos_le_one] with a hA hB
    obtain ⟨h0, h1⟩ := hB
    have hane : a ≠ 0 := ne_of_gt h0
    have hinv : (1:ℝ) ≤ 1 / a := by rw [le_div_iff₀ h0]; linarith
    have hE0le : marginE0 ρ₀ a ≤ Real.exp (1 / (16 * a)) := by
      unfold marginE0
      refine Real.exp_le_exp.mpr ?_
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith [sq_nonneg (detuning ρ₀ a), hstripsq, h0]
    have hPle : marginP a ≤ Real.sqrt Real.pi / 2 * (1 / a) := by
      unfold marginP
      have hsplit : Real.sqrt (Real.pi / a) = Real.sqrt Real.pi * Real.sqrt (1 / a) := by
        rw [show Real.pi / a = Real.pi * (1 / a) by ring, Real.sqrt_mul Real.pi_pos.le]
      rw [hsplit]
      have := sqrt_le_self_of_one_le hinv
      nlinarith [Real.sqrt_nonneg Real.pi, this]
    have hexpprod : Real.exp (-(1 / (2 * a))) * Real.exp (1 / (16 * a))
        = Real.exp (-(7 / 16 * (1 / a))) := by
      rw [← Real.exp_add]
      congr 1
      field_simp
      ring
    have hE00 : (0:ℝ) < marginE0 ρ₀ a := Real.exp_pos _
    have hP0 : (0:ℝ) < marginP a := by
      unfold marginP
      have : (0:ℝ) < Real.sqrt (Real.pi / a) := Real.sqrt_pos.mpr (by positivity)
      linarith
    have hchain : (4 / 3) * Real.exp (-(1 / (2 * a))) * marginP a * marginE0 ρ₀ a
        ≤ 2 * Real.sqrt Real.pi / 3 * ((1 / a) * Real.exp (-(7 / 16 * (1 / a)))) := by
      have hstep1 : (4 / 3) * Real.exp (-(1 / (2 * a))) * marginP a * marginE0 ρ₀ a
          ≤ (4 / 3) * Real.exp (-(1 / (2 * a))) * (Real.sqrt Real.pi / 2 * (1 / a))
            * Real.exp (1 / (16 * a)) := by
        have hA1 : (0:ℝ) ≤ (4 / 3) * Real.exp (-(1 / (2 * a))) := by positivity
        have h2 : (4 / 3) * Real.exp (-(1 / (2 * a))) * marginP a * marginE0 ρ₀ a
            ≤ (4 / 3) * Real.exp (-(1 / (2 * a))) * (Real.sqrt Real.pi / 2 * (1 / a))
              * marginE0 ρ₀ a := by
          have := mul_le_mul_of_nonneg_left hPle hA1
          nlinarith [this, hE00]
        have h3 : (4 / 3) * Real.exp (-(1 / (2 * a))) * (Real.sqrt Real.pi / 2 * (1 / a))
              * marginE0 ρ₀ a
            ≤ (4 / 3) * Real.exp (-(1 / (2 * a))) * (Real.sqrt Real.pi / 2 * (1 / a))
              * Real.exp (1 / (16 * a)) := by
          have hnn : (0:ℝ) ≤ (4 / 3) * Real.exp (-(1 / (2 * a))) * (Real.sqrt Real.pi / 2 * (1 / a)) := by
            have := Real.sqrt_nonneg Real.pi
            have : (0:ℝ) ≤ 1 / a := by linarith
            positivity
          exact mul_le_mul_of_nonneg_left hE0le hnn
        linarith
      have heq2 : (4 / 3) * Real.exp (-(1 / (2 * a))) * (Real.sqrt Real.pi / 2 * (1 / a))
            * Real.exp (1 / (16 * a))
          = 2 * Real.sqrt Real.pi / 3 * ((1 / a) * Real.exp (-(7 / 16 * (1 / a)))) := by
        rw [← hexpprod]; ring
      linarith [hstep1, heq2]
    linarith [hchain, hA]
  -- (3) the elementary thresholds
  have hT : ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0), a < tunedWidth ρ₀ / 2 := by
    refine eventually_lt_const ?_
    unfold tunedWidth
    have h1 : (0:ℝ) < |(ρ₀.re - 1/2) * ρ₀.im| := by
      refine abs_pos.mpr (mul_ne_zero hσ0 hγ)
    have := Real.pi_pos
    positivity
  have hγa : ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0), a ≤ ρ₀.im ^ 2 / (2 * Real.log 2) := by
    refine eventually_le_const ?_
    have hlog : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hE0one : ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0), 1 ≤ marginE0 ρ₀ a := by
    have hthr : (0:ℝ) < (ρ₀.re - 1 / 2) ^ 2 / Real.pi := by positivity
    filter_upwards [eventually_le_const hthr, eventually_pos_le_one] with a hA hB
    obtain ⟨h0, h1⟩ := hB
    unfold marginE0
    rw [Real.one_le_exp_iff]
    have hd : detuning ρ₀ a = Real.pi * a / (ρ₀.re - 1 / 2) := rfl
    have hdsq : (detuning ρ₀ a) ^ 2 ≤ (ρ₀.re - 1 / 2) ^ 2 := by
      rw [hd, div_pow]
      rw [div_le_iff₀ (by positivity)]
      have hπ := Real.pi_pos
      have hle : Real.pi * a ≤ (ρ₀.re - 1 / 2) ^ 2 := by
        rw [le_div_iff₀ hπ] at hA
        linarith [hA]
      have hpa : (0:ℝ) ≤ Real.pi * a := le_of_lt (mul_pos hπ h0)
      have hmul := mul_le_mul hle hle hpa (le_of_lt hσsq)
      nlinarith [hmul]
    have h4a : (0:ℝ) < 4 * a := by linarith
    exact div_nonneg (by linarith [hdsq]) (by linarith)
  have hPtwo : ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0), 2 ≤ marginP a := by
    have hthr : (0:ℝ) < Real.pi / 16 := by have := Real.pi_pos; positivity
    filter_upwards [eventually_le_const hthr, eventually_pos_le_one] with a hA hB
    obtain ⟨h0, h1⟩ := hB
    unfold marginP
    have hge : (16:ℝ) ≤ Real.pi / a := by
      rw [le_div_iff₀ h0]
      have := Real.pi_pos
      nlinarith [hA]
    have h4 : (4:ℝ) ≤ Real.sqrt (Real.pi / a) := by
      have h16 : Real.sqrt (16:ℝ) ≤ Real.sqrt (Real.pi / a) := Real.sqrt_le_sqrt hge
      have : Real.sqrt (16:ℝ) = 4 := by
        rw [show (16:ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith [h16, this]
    linarith
  -- assemble
  filter_upwards [hratio, hErrP, hT, hγa, hE0one, hPtwo, eventually_pos_le_one]
    with a hrat hEP hTa hγaa hE01 hP2 hB
  obtain ⟨h0, h1⟩ := hB
  intro hx
  have hE00 : (0:ℝ) < marginE0 ρ₀ a := Real.exp_pos _
  have hEp0 : (0:ℝ) < marginEplus ρ₀ a := Real.exp_pos _
  have hP0 : (0:ℝ) < marginP a := by
    unfold marginP
    have : (0:ℝ) < Real.sqrt (Real.pi / a) := Real.sqrt_pos.mpr (by positivity)
    linarith
  have hEpq : marginEplus ρ₀ a ≤ marginE0 ρ₀ a / 4 := by
    rw [marginEplus_eq_mul ρ₀ hσ a h0]
    have hex := Real.exp_pos (Real.pi * ρ₀.im / (ρ₀.re - 1 / 2) - ρ₀.im ^ 2 / a)
    nlinarith [hrat, hE00, hex]
  have hErr := marginErrorBoundAt_inv_le ρ₀ a h0 hstrip
  have hErr0 : (0:ℝ) ≤ marginErrorBoundAt ρ₀ a (1 / a) := by
    have hn : |ρ₀.re - 1 / 2| / (2 * a) < 1 / a :=
      lt_inv_of_abs_shift_lt_two a h0 (by linarith [hstrip, abs_nonneg (ρ₀.re - 1/2)])
    unfold marginErrorBoundAt
    have hd : 0 < a * (1 / a - |ρ₀.re - 1 / 2| / (2 * a)) := mul_pos h0 (by linarith [hn])
    have hone : 0 < 1 / (a * (1 / a - |ρ₀.re - 1 / 2| / (2 * a))) := by positivity
    exact le_of_lt (mul_pos (mul_pos hone (Real.exp_pos _)) (Real.exp_pos _))
  have hErrsmall : marginErrorBoundAt ρ₀ a (1 / a) * marginP a * marginE0 ρ₀ a ≤ 1 / 12 := by
    have hPE0 : (0:ℝ) < marginP a * marginE0 ρ₀ a := mul_pos hP0 hE00
    calc marginErrorBoundAt ρ₀ a (1 / a) * marginP a * marginE0 ρ₀ a
        = marginErrorBoundAt ρ₀ a (1 / a) * (marginP a * marginE0 ρ₀ a) := by ring
      _ ≤ ((4 / 3) * Real.exp (-(1 / (2 * a)))) * (marginP a * marginE0 ρ₀ a) :=
          mul_le_mul_of_nonneg_right hErr hPE0.le
      _ = (4 / 3) * Real.exp (-(1 / (2 * a))) * marginP a * marginE0 ρ₀ a := by ring
      _ ≤ 1 / 12 := hEP
  obtain ⟨harith1, harith2, harith3⟩ :=
    margin_arith (marginP a) (marginE0 ρ₀ a) (marginEplus ρ₀ a)
      (marginErrorBoundAt ρ₀ a (1 / a)) hP2 hE01 hEp0 hEpq hErr0 hErrsmall
  -- the phase hypothesis `hEim`
  obtain ⟨hmargin, hRebound, hImbound⟩ :=
    mellinWindow_cosGaussWin_margin_and_bounds ρ₀ hσ hγ a h0 hTa hγaa
  have hbig : (2:ℝ) ≤ (mellinWindow (cosGaussWin a (resFreq ρ₀ a)) ρ₀).im ^ 2 := by
    have hsqre : (0:ℝ) ≤ (mellinWindow (cosGaussWin a (resFreq ρ₀ a)) ρ₀).re ^ 2 := sq_nonneg _
    linarith [hmargin, harith1, hsqre]
  have hEim : marginErrorBoundAt ρ₀ a (1 / a)
      ≤ |(mellinWindow (cosGaussWin a (resFreq ρ₀ a)) ρ₀).im| := by
    have habs : (1:ℝ) ≤ |(mellinWindow (cosGaussWin a (resFreq ρ₀ a)) ρ₀).im| := by
      have hsq : |(mellinWindow (cosGaussWin a (resFreq ρ₀ a)) ρ₀).im| ^ 2
          = (mellinWindow (cosGaussWin a (resFreq ρ₀ a)) ρ₀).im ^ 2 := sq_abs _
      nlinarith [hbig, hsq, abs_nonneg (mellinWindow (cosGaussWin a (resFreq ρ₀ a)) ρ₀).im]
    linarith [harith2, habs]
  have hmain := neg_zeroTransform_taperWindow_ge ρ₀ hσ hγ
    (by linarith [hstrip] : |ρ₀.re - 1 / 2| < 2) a h0 hTa hγaa hEim
  linarith [le_trans harith3 hmain]

/-- The dressed transform vanishes at every annihilated point. -/
private theorem mellinWindow_annihilatorOp_eq_zero {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g)
    {rs : List ℂ} {ρ' : ℂ} (hmem : ((ρ' - 1 / 2) ^ 2) ∈ rs) :
    mellinWindow (annihilatorOp rs g) ρ' = 0 := by
  rw [mellinWindow_annihilatorOp hg rs ρ']
  have hzero : (0 : ℂ) ∈ rs.map (fun r => ((ρ' - 1 / 2) ^ 2 - r)
      * ((ρ' - 1 / 2) ^ 2 - (starRingEnd ℂ) r)) :=
    List.mem_map.mpr ⟨(ρ' - 1 / 2) ^ 2, hmem, by rw [sub_self, zero_mul]⟩
  rw [List.prod_eq_zero hzero, zero_mul]

/-- Real-scalar dressing composes exactly (the `AnnihilatorTail.annihilatorPoly` twin of
`AnnihilatorAssembly.re_zeroTransform_annihilatorOp_of_real`). -/
private theorem re_zeroTransform_annihilatorOp_of_real {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g)
    (rs : List ℂ) (ρ₀ : ℂ) (hreal : (annihilatorPoly rs ρ₀).im = 0) :
    (zeroTransform (annihilatorOp rs g) ρ₀).re
      = (annihilatorPoly rs ρ₀).re ^ 2 * (zeroTransform g ρ₀).re := by
  have hmw : mellinWindow (annihilatorOp rs g) ρ₀ = annihilatorPoly rs ρ₀ * mellinWindow g ρ₀ :=
    mellinWindow_annihilatorOp hg rs ρ₀
  have hzt1 : zeroTransform (annihilatorOp rs g) ρ₀ = (mellinWindow (annihilatorOp rs g) ρ₀) ^ 2 :=
    zeroTransform_sq x _ (isWindow_annihilatorOp hg rs) ρ₀
  have hzt2 : zeroTransform g ρ₀ = (mellinWindow g ρ₀) ^ 2 := zeroTransform_sq x g hg ρ₀
  have hsq : (annihilatorPoly rs ρ₀) ^ 2 = (((annihilatorPoly rs ρ₀).re ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [pow_two, Complex.mul_re, hreal]
    · simp [pow_two, Complex.mul_im, hreal]
  rw [hzt1, hmw, mul_pow, hsq, hzt2, Complex.re_ofReal_mul]

/-- **ZONE 2, REBUILT ON THE TAPER CARRIER.** Given a root list that (i) makes the dressing
REAL and non-zero at `ρ₀` (the phantom-root construction) and (ii) annihilates every zero of
`ξ` in the radius-1 double band except `ρ₀`'s own Klein orbit, the annihilator-dressed
TAPER window at a small enough width makes the Weil form negative.

The window is chosen AFTER the comparison — the quantifier order that `TaperAssembly`'s
residue (1) identified as the source of the obstruction — and the far tail is paid by the
resonance-suppressed envelope (`farConst`, `tendsto_farConst`), never by the
`norm_mellinWindow_le_integral_abs_mul_exp` route the strip cap defeats. -/
private theorem exists_window_weilForm_neg_taper
    (ρ₀ : ℂ) (hξ : xi ρ₀ = 0) (hσ : ρ₀.re ≠ 1 / 2) (hγ : ρ₀.im ≠ 0)
    (rs : List ℂ)
    (hreal : (annihilatorPoly rs ρ₀).im = 0)
    (hne : annihilatorPoly rs ρ₀ ≠ 0)
    (hann : ∀ ρ' : XiZeros, ρ' ∉ orbitSet (⟨ρ₀, hξ⟩ : XiZeros) →
        (|ρ'.val.im - ρ₀.im| ≤ 1 ∨ |ρ'.val.im + ρ₀.im| ≤ 1) → ((ρ'.val - 1 / 2) ^ 2) ∈ rs) :
    ∃ x : ℝ, 1 < x ∧ ∃ g : ℝ → ℝ, IsWindow x g ∧ weilForm x g < 0 := by
  classical
  set ρ₀' : XiZeros := ⟨ρ₀, hξ⟩ with hρ₀'def
  have hσ0 : ρ₀.re - 1 / 2 ≠ 0 := sub_ne_zero.mpr hσ
  have hstrip : |ρ₀.re - 1 / 2| ≤ 1 / 2 := xiZero_abs_shift_le ρ₀'
  obtain ⟨Mt, hMt0, hMt⟩ := TaperDrift.taper_iteratedDeriv_uniform_bound
  set M : ℝ := |ρ₀.im| + 1 with hMdef
  have hM : 0 ≤ M := by rw [hMdef]; have := abs_nonneg ρ₀.im; linarith
  set A₀ : ℝ := (annihilatorPoly rs ρ₀).re ^ 2 with hA₀def
  have hA₀pos : 0 < A₀ := by
    rw [hA₀def]
    have : (annihilatorPoly rs ρ₀).re ≠ 0 := by
      intro h0
      exact hne (Complex.ext h0 hreal)
    positivity
  set S : ℝ := ∑' ρ : XiZeros, zeroWeight ρ with hSdef
  have hS0 : 0 ≤ S := tsum_nonneg zeroWeight_nonneg
  -- the eventual conditions
  have hdel : (0:ℝ) < |ρ₀.re - 1 / 2| / (8 * Real.pi) := by
    have hπ := Real.pi_pos
    have : (0:ℝ) < |ρ₀.re - 1 / 2| := abs_pos.mpr hσ0
    positivity
  have hfarsmall : ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0), farConst a M Mt rs * S < A₀ := by
    have hbase := (tendsto_farConst M hM Mt hMt0 rs).mul_const S
    rw [zero_mul] at hbase
    exact hbase.eventually_lt_const hA₀pos
  have hall := (eventually_taper_margin ρ₀ hσ hγ hstrip).and
    ((eventually_le_const hdel).and (eventually_pos_le_one.and hfarsmall))
  obtain ⟨a, hmarg, hadel, ⟨h0, h1⟩, hfs⟩ := hall.exists
  -- the window
  set μ : ℝ := resFreq ρ₀ a with hμdef
  set x : ℝ := windowLevelAt (1 / a) with hxdef
  have hx1 : 1 < x := one_lt_windowLevelAt_inv a h0
  set g : ℝ → ℝ := taperWindow a μ x hx1 with hgdef
  have hgwin : IsWindow x g := isWindow_taperWindow _ _ _ _
  set G : ℝ → ℝ := annihilatorOp rs g with hGdef
  have hGwin : IsWindow x G := isWindow_annihilatorOp hgwin rs
  -- the detuning is small
  have hdetabs : |detuning ρ₀ a| ≤ 1 / 8 := by
    have hπ := Real.pi_pos
    have hdd : detuning ρ₀ a = Real.pi * a / (ρ₀.re - 1 / 2) := rfl
    rw [hdd, abs_div, abs_of_pos (by positivity : (0:ℝ) < Real.pi * a)]
    rw [div_le_iff₀ (abs_pos.mpr hσ0)]
    have hle : a ≤ |ρ₀.re - 1 / 2| / (8 * Real.pi) := hadel
    rw [le_div_iff₀ (by positivity)] at hle
    linarith [hle]
  have hμabs : |μ| ≤ M := by
    rw [hμdef, hMdef]
    have hres : resFreq ρ₀ a = ρ₀.im - detuning ρ₀ a := rfl
    rw [hres]
    calc |ρ₀.im - detuning ρ₀ a| ≤ |ρ₀.im| + |detuning ρ₀ a| := by
          simpa using abs_sub _ _
      _ ≤ |ρ₀.im| + 1 := by linarith [hdetabs]
  -- the margin at ρ₀, dressed
  have hzt_neg : (zeroTransform G ρ₀).re < 0 := by
    rw [hGdef, re_zeroTransform_annihilatorOp_of_real hgwin rs ρ₀ hreal, ← hA₀def]
    have hgneg : (zeroTransform g ρ₀).re ≤ -1 := hmarg hx1
    nlinarith [hA₀pos, hgneg]
  -- the far tail
  refine ⟨x, hx1, G, hGwin, ?_⟩
  refine weilForm_neg_of_annihilated_near_of_dominated_far x hx1 G hGwin ρ₀'
    {ρ' : XiZeros | |ρ'.val.im - ρ₀.im| ≤ 1 ∨ |ρ'.val.im + ρ₀.im| ≤ 1}
    hzt_neg ?_ (farConst a M Mt rs) (farConst_nonneg a M hM Mt hMt0 rs h0) ?_ ?_
  · -- annihilated on the near set
    intro ρ' hnear horb
    exact mellinWindow_annihilatorOp_eq_zero hgwin (hann ρ' horb hnear)
  · -- dominated off the near set
    intro ρ' hnear
    have hnot : ¬(|ρ'.val.im - ρ₀.im| ≤ 1 ∨ |ρ'.val.im + ρ₀.im| ≤ 1) := hnear
    push_neg at hnot
    obtain ⟨hn1, hn2⟩ := hnot
    have hres : μ = ρ₀.im - detuning ρ₀ a := rfl
    have hfar1 : 7 / 8 ≤ |ρ'.val.im + μ| := by
      have hrw : ρ'.val.im + μ = (ρ'.val.im + ρ₀.im) - detuning ρ₀ a := by rw [hres]; ring
      rw [hrw]
      have := abs_sub_abs_le_abs_sub (ρ'.val.im + ρ₀.im) (detuning ρ₀ a)
      have h2 : |(ρ'.val.im + ρ₀.im) - detuning ρ₀ a|
          ≥ |ρ'.val.im + ρ₀.im| - |detuning ρ₀ a| := by
        linarith [abs_sub_abs_le_abs_sub (ρ'.val.im + ρ₀.im) (detuning ρ₀ a)]
      linarith [hn2, hdetabs, h2]
    have hfar2 : 7 / 8 ≤ |ρ'.val.im - μ| := by
      have hrw : ρ'.val.im - μ = (ρ'.val.im - ρ₀.im) + detuning ρ₀ a := by rw [hres]; ring
      rw [hrw]
      have h2 : |(ρ'.val.im - ρ₀.im) + detuning ρ₀ a|
          ≥ |ρ'.val.im - ρ₀.im| - |detuning ρ₀ a| := by
        have := abs_sub_abs_le_abs_sub (ρ'.val.im - ρ₀.im) (-(detuning ρ₀ a))
        rw [abs_neg] at this
        have heq : (ρ'.val.im - ρ₀.im) - (-(detuning ρ₀ a))
            = (ρ'.val.im - ρ₀.im) + detuning ρ₀ a := by ring
        rw [heq] at this
        linarith [this]
      linarith [hn1, hdetabs, h2]
    exact far_term_le a h0 h1 μ M hM hμabs Mt hMt0 hMt rs ρ' hfar1 hfar2
  · -- the domination inequality
    have hdressed : (xiDivisor ρ₀'.val : ℝ) * (zeroTransform G ρ₀'.val).re
        ≤ -A₀ := by
      have hdiv : (1:ℝ) ≤ (xiDivisor ρ₀'.val : ℝ) := by
        exact_mod_cast xiDivisor_pos_of_zero ρ₀'.property
      have hre : (zeroTransform G ρ₀'.val).re = A₀ * (zeroTransform g ρ₀).re := by
        rw [hGdef, re_zeroTransform_annihilatorOp_of_real hgwin rs ρ₀ hreal, ← hA₀def]
      have hgneg : (zeroTransform g ρ₀).re ≤ -1 := hmarg hx1
      rw [hre]
      nlinarith [hdiv, hA₀pos, hgneg]
    linarith [hfs, hdressed]

end RH.Thesis.ZoneTwoTaper

end

section

namespace RH.Thesis.AnnihilatorAssembly

open RH.Thesis.Annihilator
open RH.Thesis.ExplicitFormulaWindows
open RH.Thesis
open Xi

/-- The annihilator polynomial's value, as a function of the point. -/
private noncomputable def annPoly (rs : List ℂ) (ρ : ℂ) : ℂ :=
  (rs.map (fun r => ((ρ - 1 / 2) ^ 2 - r)
    * ((ρ - 1 / 2) ^ 2 - (starRingEnd ℂ) r))).prod

/-- Membership in the orbit set, unfolded to the four pairwise inequalities. -/
private theorem notMem_orbitSet_iff (ρ₀' ρ' : XiZeros) :
    ρ' ∉ orbitSet ρ₀' ↔
      ρ' ≠ ρ₀' ∧ ρ' ≠ orbitPartner ρ₀' ∧ ρ' ≠ xiZerosConj ρ₀' ∧ ρ' ≠ orbitReflect ρ₀' := by
  unfold orbitSet
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]

/-- The bare shift-square factor: nonzero unless `ρ'` IS `ρ₀'` or its bare
reflection `orbitReflect ρ₀'` — `s'² = s² ⟹ s' = ±s`, and the two signs are
exactly those two orbit points. -/
private theorem shift_sq_factor1_ne_zero (ρ₀' ρ' : XiZeros)
    (hne1 : ρ' ≠ ρ₀') (hne4 : ρ' ≠ orbitReflect ρ₀') :
    (ρ₀'.val - 1 / 2) ^ 2 - (ρ'.val - 1 / 2) ^ 2 ≠ 0 := by
  intro heq
  have heq' : (ρ₀'.val - 1 / 2) ^ 2 = (ρ'.val - 1 / 2) ^ 2 := by linear_combination heq
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ heq' with h | h
  · exact hne1 (Subtype.ext (by linear_combination -h))
  · exact hne4 (Subtype.ext (by rw [orbitReflect_val]; linear_combination h))

/-- The conjugate shift-square factor: nonzero unless `ρ'` IS the conjugate
`xiZerosConj ρ₀'` or the orbit partner `orbitPartner ρ₀'` — the SAME
`s'² = s² ⟹ s' = ±s` algebra, run through the conjugated point. -/
private theorem shift_sq_factor2_ne_zero (ρ₀' ρ' : XiZeros)
    (hne2 : ρ' ≠ xiZerosConj ρ₀') (hne3 : ρ' ≠ orbitPartner ρ₀') :
    (ρ₀'.val - 1 / 2) ^ 2 - (starRingEnd ℂ) ((ρ'.val - 1 / 2) ^ 2) ≠ 0 := by
  intro heq
  have hhalf : (starRingEnd ℂ) ((1 : ℂ) / 2) = 1 / 2 := by
    rw [show ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) from by norm_num, Complex.conj_ofReal]
  have hconjeq : (starRingEnd ℂ) ((ρ'.val - 1 / 2) ^ 2)
      = ((starRingEnd ℂ) ρ'.val - 1 / 2) ^ 2 := by
    rw [map_pow, map_sub, hhalf]
  rw [hconjeq] at heq
  have heq' : (ρ₀'.val - 1 / 2) ^ 2 = ((starRingEnd ℂ) ρ'.val - 1 / 2) ^ 2 := by
    linear_combination heq
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ heq' with h | h
  · have hstep : ρ₀'.val = (starRingEnd ℂ) ρ'.val := by linear_combination h
    have hconjstep : (starRingEnd ℂ) ρ₀'.val = ρ'.val := by rw [hstep, Complex.conj_conj]
    exact hne2 (Subtype.ext (by rw [xiZerosConj_val]; linear_combination -hconjstep))
  · have hstep : ρ₀'.val = 1 - (starRingEnd ℂ) ρ'.val := by linear_combination h
    have hconjstep : (starRingEnd ℂ) ρ₀'.val = 1 - ρ'.val := by
      rw [hstep, map_sub, map_one, Complex.conj_conj]
    exact hne3 (Subtype.ext (by rw [orbitPartner_val]; linear_combination hconjstep))

/-- The radius-`R` height band: all zeros of `ξ` within `R` of `ρ_in`'s
imaginary part (`heightBand`'s own definition, `R` freed from the fixed `1/2`). -/
private noncomputable def heightBandR (R : ℝ) (ρ_in : XiZeros) : Set XiZeros :=
  {ρ' : XiZeros | |ρ'.val.im - ρ_in.val.im| ≤ R}

private theorem heightBandR_finite (R : ℝ) (hR : 0 ≤ R) (ρ_in : XiZeros) :
    (heightBandR R ρ_in).Finite := by
  apply Set.Finite.subset (xiZeros_finite_norm_le (1 + (|ρ_in.val.im| + R)))
  intro u hu
  have hstrip := xiZero_shift_sq_lt_quarter u
  have h2 : (u.val.re - 1 / 2) ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith [hstrip]
  have habs : |u.val.re - 1 / 2| < 1 / 2 := abs_lt_of_sq_lt_sq h2 (by norm_num)
  have hreabs : |u.val.re| < 1 := by
    rw [abs_lt] at habs ⊢
    constructor <;> linarith [habs.1, habs.2]
  have hbandmem : |u.val.im - ρ_in.val.im| ≤ R := hu
  have himabs : |u.val.im| ≤ |ρ_in.val.im| + R := by
    calc |u.val.im| = |(u.val.im - ρ_in.val.im) + ρ_in.val.im| := by ring_nf
      _ ≤ |u.val.im - ρ_in.val.im| + |ρ_in.val.im| := abs_add_le _ _
      _ ≤ R + |ρ_in.val.im| := by linarith
      _ = |ρ_in.val.im| + R := by ring
  have hnorm : ‖u.val‖ ≤ |u.val.re| + |u.val.im| := Complex.norm_le_abs_re_add_abs_im u.val
  show ‖u.val‖ ≤ 1 + (|ρ_in.val.im| + R)
  linarith [hnorm, hreabs.le, himabs]

/-- The radius-`R` mirror band: `mirrorBand`'s own preimage-under-conjugation
argument, `R` freed from the fixed `1/2`. -/
private noncomputable def mirrorBandR (R : ℝ) (ρ_in : XiZeros) : Set XiZeros :=
  {ρ' : XiZeros | |(-ρ'.val.im) - ρ_in.val.im| ≤ R}

private theorem mirrorBandR_eq_preimage (R : ℝ) (ρ_in : XiZeros) :
    mirrorBandR R ρ_in = xiZerosConj ⁻¹' (heightBandR R ρ_in) := by
  ext ρ'
  show |(-ρ'.val.im) - ρ_in.val.im| ≤ R ↔ ρ' ∈ xiZerosConj ⁻¹' (heightBandR R ρ_in)
  have heq : (xiZerosConj ρ').val.im = -ρ'.val.im := by
    rw [xiZerosConj_val]; exact Complex.conj_im _
  show _ ↔ |(xiZerosConj ρ').val.im - ρ_in.val.im| ≤ R
  rw [heq]

private theorem mirrorBandR_finite (R : ℝ) (hR : 0 ≤ R) (ρ_in : XiZeros) :
    (mirrorBandR R ρ_in).Finite := by
  rw [mirrorBandR_eq_preimage]
  exact Set.Finite.preimage (fun a _ b _ hab => xiZerosConj_injective hab)
    (heightBandR_finite R hR ρ_in)

/-- The radius-`R` double band. -/
private noncomputable def bandSetR (R : ℝ) (ρ₀' : XiZeros) : Set XiZeros :=
  heightBandR R ρ₀' ∪ mirrorBandR R ρ₀'

private theorem bandSetR_finite (R : ℝ) (hR : 0 ≤ R) (ρ₀' : XiZeros) : (bandSetR R ρ₀').Finite :=
  (heightBandR_finite R hR ρ₀').union (mirrorBandR_finite R hR ρ₀')

private theorem bandDiffOrbitR_finite (R : ℝ) (hR : 0 ≤ R) (ρ₀' : XiZeros) :
    (bandSetR R ρ₀' \ orbitSet ρ₀').Finite :=
  (bandSetR_finite R hR ρ₀').subset Set.diff_subset

/-- **The wide root list** (used at `R = 1`, THE TRUNCATION DIAL's own choice —
piece (1) of the remainder map): shift-squares of every radius-`R` double-band
zero except `ρ₀'`'s own four-point Klein orbit. -/
private noncomputable def rootListR (R : ℝ) (hR : 0 ≤ R) (ρ₀' : XiZeros) : List ℂ :=
  ((bandDiffOrbitR_finite R hR ρ₀').toFinset).toList.map (fun ρ' => (ρ'.val - 1 / 2) ^ 2)

private theorem mem_bandDiffOrbitR_of_mem_rootListR {R : ℝ} {hR : 0 ≤ R} {ρ₀' : XiZeros} {r : ℂ}
    (hr : r ∈ rootListR R hR ρ₀') :
    ∃ ρ' : XiZeros, ρ' ∈ bandSetR R ρ₀' \ orbitSet ρ₀' ∧ r = (ρ'.val - 1 / 2) ^ 2 := by
  unfold rootListR at hr
  obtain ⟨ρ', hρ'mem, hρ'eq⟩ := List.mem_map.mp hr
  refine ⟨ρ', ?_, hρ'eq.symm⟩
  rwa [Finset.mem_toList, Set.Finite.mem_toFinset] at hρ'mem

/-- **The wide root list annihilates nothing at `ρ₀` itself** — the SAME
collision algebra as `annPoly_rootList_ne_zero` (radius-independent), now valid
at ANY radius `R`, in particular `R = 1`. -/
private theorem annPoly_rootListR_ne_zero (R : ℝ) (hR : 0 ≤ R) (ρ₀ : ℂ) (hξ : xi ρ₀ = 0) :
    annPoly (rootListR R hR (⟨ρ₀, hξ⟩ : XiZeros)) ρ₀ ≠ 0 := by
  set ρ₀' : XiZeros := ⟨ρ₀, hξ⟩ with hρ₀'def
  unfold annPoly
  refine List.prod_ne_zero ?_
  intro h0
  obtain ⟨r, hrmem, hreq⟩ := List.mem_map.mp h0
  obtain ⟨ρ', hρ'bandDiff, hρ'eq⟩ := mem_bandDiffOrbitR_of_mem_rootListR hrmem
  rw [Set.mem_diff, notMem_orbitSet_iff] at hρ'bandDiff
  obtain ⟨-, hne1, hne3, hne2, hne4⟩ := hρ'bandDiff
  have hf1 : (ρ₀'.val - 1 / 2) ^ 2 - r ≠ 0 := by
    rw [hρ'eq]; exact shift_sq_factor1_ne_zero ρ₀' ρ' hne1 hne4
  have hf2 : (ρ₀'.val - 1 / 2) ^ 2 - (starRingEnd ℂ) r ≠ 0 := by
    rw [hρ'eq]; exact shift_sq_factor2_ne_zero ρ₀' ρ' hne2 hne3
  exact (mul_ne_zero hf1 hf2) hreq

/-- **Pure algebra: a real quadratic pins the phase.** Given any nonzero complex `p`
and any nonzero real `B`, there is a real `u` making `p·(u+Bi)²` REAL (its imaginary
part vanishes), with `(u+Bi)² ≠ 0` — the closed-form root of the quadratic
`p.im·u² + 2·p.re·B·u − p.im·B² = 0`. -/
private theorem exists_real_root_phase_real (p : ℂ) (B : ℝ) (hB : B ≠ 0) :
    ∃ u : ℝ, (p * ((u : ℂ) + (B : ℂ) * Complex.I) ^ 2).im = 0 ∧
      ((u : ℂ) + (B : ℂ) * Complex.I) ^ 2 ≠ 0 := by
  set u : ℝ := B * (‖p‖ - p.re) / p.im with hudef
  refine ⟨u, ?_, ?_⟩
  · have hexpand : (p * ((u : ℂ) + (B : ℂ) * Complex.I) ^ 2).im
        = p.im * (u ^ 2 - B ^ 2) + p.re * (2 * u * B) := by
      simp only [pow_two]
      simp [Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im]
      ring
    rw [hexpand]
    rcases eq_or_ne p.im 0 with hpim0 | hpim0
    · have hu0 : u = 0 := by rw [hudef, hpim0]; simp
      rw [hu0, hpim0]; ring
    · have hN2 : ‖p‖ ^ 2 = p.re ^ 2 + p.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have hgoal : p.im * (u ^ 2 - B ^ 2) + p.re * (2 * u * B) = 0 := by
        rw [hudef]; field_simp; nlinarith [hN2]
      linarith [hgoal]
  · have hne : ((u : ℂ) + (B : ℂ) * Complex.I) ≠ 0 := by
      intro h
      have himeq : ((u : ℂ) + (B : ℂ) * Complex.I).im = 0 := by rw [h]; simp
      simp [Complex.add_im] at himeq
      exact hB himeq
    exact pow_ne_zero 2 hne

/-- **The phantom root, packaged for `annPoly`.** Prepending `r_φ` to any root list
`rs` with `annPoly rs ρ₀ ≠ 0` makes the extended polynomial's value at `ρ₀` REAL and
still non-zero — the reflection/conjugation-covariant dressing (`annPoly_reflect`/
`annPoly_conj`) is untouched, only this ONE new lemma is added. -/
private theorem exists_phantom_root (ρ₀ : ℂ) (hσ : ρ₀.re ≠ 1 / 2) (hγ : ρ₀.im ≠ 0)
    (rs : List ℂ) (hP : annPoly rs ρ₀ ≠ 0) :
    ∃ r_φ : ℝ, (annPoly ((r_φ : ℂ) :: rs) ρ₀).im = 0 ∧ annPoly ((r_φ : ℂ) :: rs) ρ₀ ≠ 0 := by
  set B : ℝ := ((ρ₀ - 1 / 2) ^ 2).im with hBdef
  have hB : B ≠ 0 := by
    have hBeq : ((ρ₀ - 1 / 2) ^ 2).im = 2 * (ρ₀.re - 1 / 2) * ρ₀.im := by
      rw [pow_two, Complex.mul_im]
      simp [Complex.sub_re, Complex.sub_im]
      ring
    rw [hBdef, hBeq]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (sub_ne_zero.mpr hσ)) hγ
  obtain ⟨u, hu_im, hu_ne⟩ := exists_real_root_phase_real (annPoly rs ρ₀) B hB
  set r_φ : ℝ := ((ρ₀ - 1 / 2) ^ 2).re - u with hrφdef
  have hkey : (ρ₀ - 1 / 2) ^ 2 - (r_φ : ℂ) = (u : ℂ) + (B : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [hrφdef]
    · simp [hBdef]
  have hconjrφ : (starRingEnd ℂ) (r_φ : ℂ) = (r_φ : ℂ) := Complex.conj_ofReal r_φ
  have hcons : annPoly ((r_φ : ℂ) :: rs) ρ₀
      = ((ρ₀ - 1 / 2) ^ 2 - (r_φ : ℂ)) * ((ρ₀ - 1 / 2) ^ 2 - (starRingEnd ℂ) (r_φ : ℂ))
        * annPoly rs ρ₀ := by
    unfold annPoly
    rw [List.map_cons, List.prod_cons]
  refine ⟨r_φ, ?_, ?_⟩
  · rw [hcons, hconjrφ, hkey, ← pow_two, mul_comm]
    exact hu_im
  · rw [hcons, hconjrφ, hkey, ← pow_two]
    exact mul_ne_zero hu_ne hP

private theorem exists_window_weilForm_neg_annihilator (ρ₀ : ℂ) (hξ : xi ρ₀ = 0)
    (hσ : ρ₀.re ≠ 1 / 2) (hγ : ρ₀.im ≠ 0) :
    ∃ x : ℝ, 1 < x ∧ ∃ g : ℝ → ℝ, IsWindow x g ∧ weilForm x g < 0 := by
  classical
  -- H3f UPDATE (2026-08-30, "ZONE 2 REBUILT ON THE TAPER CARRIER" dispatch) — THE INEQUALITY
  -- BELOW IS NOW CLOSED, and the tactic prelude that used to stand here (`exists_window_
  -- dressed_neg` → `retuned_phase_dominant` → `exists_window_gauss_close`: a BARE Gaussian
  -- times `Payment.mirrorBump`, at a width fixed for PHASE tuning and a cutoff level pulled
  -- from a non-quantitative `Tendsto`) is replaced by `RiemannHypothesis/ZoneTwoTaper.lean`'s
  -- `exists_window_weilForm_neg_taper`. Every diagnostic block below (H3, H3b, H3c, H3d, H3e)
  -- is PRESERVED VERBATIM as the record of how the closing route was found; only the tactics
  -- changed. What the rebuild fixes, in one line: the OLD prelude fixed the window BEFORE the
  -- comparison, so `t + r < 0` was being asked of an ARBITRARY window with a negative ρ₀-term
  -- — a statement that is FALSE in that generality (`TaperAssembly.lean`'s residue (1)). The
  -- new Zone 2 chooses the window AFTER the comparison, from the `Filter.Eventually`-in-`a`
  -- family `annihilatorOp rs (taperWindow a (resFreq ρ₀ a) (windowLevelAt (1/a)) _)`, and pays
  -- the far tail with the RESONANCE-SUPPRESSED envelope (`TaperAssembly.
  -- norm_mellinWindow_cosGaussWin_le_of_far` at `R = 7/8`, rate `exp(-(33/256)/a)`) against
  -- the `2m`-fold decay's `exp(1/(16a))` ceiling — a net `exp(-(17/256)/a)`, which is exactly
  -- the comparison `TaperAssembly.margin_ceiling_lt_strip_cap` proves is UNAVAILABLE to any
  -- route that discards the resonance factor (H3's own wall, re-derived and then side-stepped
  -- rather than attacked). The `L¹`/`mainConst` leg is still used — but only ONCE, paired with
  -- a single factor of the resonance-suppressed envelope, never squared.
  have hR : (0:ℝ) ≤ 1 := by norm_num
  obtain ⟨r_φ, hreal, hne⟩ :=
    exists_phantom_root ρ₀ hσ hγ (rootListR 1 hR (⟨ρ₀, hξ⟩ : XiZeros))
      (annPoly_rootListR_ne_zero 1 hR ρ₀ hξ)
  -- REMAINING GOAL: `t + r < 0`, i.e. `r < -t` (`ht_neg : t < 0` is in scope;
  -- `r`'s only handle is `hsummable`, convergence with no sign/size control).
  --
  -- GENUINE ATTEMPT MADE, OBSTRUCTION CONFIRMED (2026-07-11, H3 dispatch;
  -- independently cross-checked against `KnifeT34.lean`'s SAME-DAY Regions
  -- 2.95–2.96/T7–T10, which hit the identical wall by a different route —
  -- see that file's own extensive docstring for the parallel finding):
  --
  -- The dispatch's recommended closing move — replace `g` (built here via
  -- `retuned_phase_dominant`'s cutoff-transfer, `exists_window_gauss_close`,
  -- a bare untuned Gaussian at a FIXED width `a`) by the RESONANT/detuned
  -- family (`detunedWindow a μ x hx`, `μ := resFreq ρ₀ a`, φ-retuned per
  -- `exists_retuned_width`'s technique) so that `AnnihilatorTail.
  -- annihilatorFarTail_zeroTransform_bound` applies to bound `r`, THEN send
  -- `a → 0` (where the resonant margin `-t(a)` grows like `exp(σ₀²/(2a))`,
  -- `σ₀ := ρ₀.re - 1/2`) — was checked quantitatively, term by term, against
  -- `AnnihilatorTail.gaussianLegConst`'s own closed form, and does NOT
  -- close, for a reason INTRINSIC to that bound's construction, not a
  -- bookkeeping gap:
  --
  -- `gaussianLegConst rs a μ` (`AnnihilatorTail.lean`) is built from
  -- `mellinWindow_cosGaussWin_norm_le`'s bound, which caps the shift term
  -- `(ρ'.re-1/2)²` by the UNIVERSAL strip bound `1/4`
  -- (`KnifeConstruction.xiZero_shift_sq_lt_quarter`, true for EVERY zero of
  -- ξ, not sharpened to ρ₀'s own `σ₀² < 1/4`) — giving the per-zero envelope
  -- `exp(1/(16a))`, SQUARED inside `gaussianLegConst`'s own definition to
  -- `exp(1/(8a))`. Since `σ₀² < 1/4` strictly (every zero of ξ satisfies the
  -- open-strip bound), `1/8 > σ₀²/2` ALWAYS, so the tail bound's exponential
  -- rate in `1/a` strictly EXCEEDS the resonant margin's rate at EVERY width
  -- `a`, not merely in a limit: `gaussianLegConst rs a μ ~ (const)/a ·
  -- exp(1/(8a))` while `-t(a) ~ (const)/a · exp(σ₀²/(2a))`, so their ratio
  -- `→ ∞` as `a → 0` (the tail wins) and ALSO `→ ∞` as `a → ∞` (the tail's
  -- `Dk(a)` factor grows polynomially in `a` while `-t(a) → 0`) — the crude,
  -- ρ-UNIFORM strip cap baked into the Gaussian leg's own proof (needed
  -- there for an UNCONDITIONAL, `R`-independent bound valid over every zero
  -- at once, `AnnihilatorTail.lean`'s own docstring) makes it provably too
  -- weak to ever be beaten by a margin pinned to one specific zero's
  -- narrower `σ₀² < 1/4`, REGARDLESS of the width chosen. This is the exact
  -- annihilator-route incarnation of the SAME obstruction `KnifeT34.lean`'s
  -- T10 names for its (unrelated, extremal-recentering) route: "the
  -- COMPETITOR/(−t) RATIO... is what the comparison needs, and that ratio
  -- ... DIVERGES, not vanishes, as a → 0" — there, traced to a missing
  -- QUANTITATIVE lower bound `|Im ρ| ≥ c₀ > 0` on zeros of ξ ("genuinely
  -- absent, confirmed by direct search of Xi.lean, Hadamard.lean,
  -- RealZeros.lean, XiConj.lean"); here, the SAME missing ingredient would
  -- be needed to replace the universal `1/4` cap by an extremal, ρ₀-specific
  -- one inside a NEW (unbuilt) sharper far-tail bound for the annihilator
  -- — genuinely new construction, not composition of what already exists.
  --
  -- Route (a) of the dispatch (a quantitative `retuned_phase_dominant`
  -- variant compared against a generic `K(g)` for the SAME cutoff-transfer
  -- family) was also examined: the dispatch's own text anticipates its
  -- fate ("K(g) ... STAY BOUNDED as τ→0 ... then need m > K_uniform — NOT
  -- guaranteed") — `retuned_phase_dominant`'s margin (Stage 3 there) is a
  -- FIXED `|Im(pG)|/2` at the retuned width, and nothing in this file's
  -- toolbox supplies a matching upper bound `K` for the SAME window family
  -- known to be smaller; building one is the identical open construction.
  --
  -- What DOES close unconditionally here (Zones 1–2 above, pure trio): the
  -- root list from the double band minus the Klein orbit, its `annPoly ≠ 0`
  -- (the algebra `KnifeConstruction`'s design note asked for), and the
  -- phase-dominant dressed window via `retuned_phase_dominant`. What remains
  -- is exactly the domination inequality every prior attempt at this
  -- theorem (`KnifeConstruction.exists_window_weilForm_neg`,
  -- `KnifeT34.exists_window_weilForm_neg_recentered`) also left open, for
  --
  -- ============================================================
  -- H3b UPDATE (2026-07-11, THE TRUNCATION DIAL dispatch — additive, the
  -- H3 finding above stands unchanged): genuine further attempt made, the
  -- SAME goal resisted, but the diagnosis is now substantially SHARPER and
  -- `exists_phantom_root`, `zeroTransform_annihilatorOp_of_real`,
  -- `re_zeroTransform_annihilatorOp_of_real`, Zone 2.5 above). Full account:
  --
  -- (1) THE UNIVERSAL-CAP WALL IS GENUINELY AVOIDABLE, confirmed by hand
  -- computation cross-checked against the dispatch's own predicted numbers:
  -- H3's `gaussianLegConst` wall traces to using `mellinWindow_cosGaussWin_
  -- norm_le`'s bound (`KnifeConstruction`) as a GLOBAL sup over ALL γ' via
  -- the elementary lemma `AnnihilatorTail.pow_one_add_sq_mul_exp_le`, which
  -- is achieved essentially AT the resonance γ'≈μ (the peak), reproducing
  -- the universal `1/4` strip cap's full `exp(1/(8a))` rate even for zeros
  -- that are FAR from resonance. If instead the far-tail sum is restricted
  -- to zeros `R`-far from `±μ` (`R > 1/2`, matching a WIDER band than
  -- `heightBand`/`mirrorBand`'s own radius `1/2` — Zone 1's `bandSet` would
  -- need a wider band def, a genuine but mechanical adaptation of
  -- `KnifeConstruction.heightBand`/`heightBand_finite`'s own proof pattern,
  -- swapping `1/2` for the new `R`), a HALF-RATE SPLIT avoids re-deriving
  -- the peak value: writing `exp(-c·t²) = exp(-(c/2)·t²)·exp(-(c/2)·t²)`
  -- (`t := γ'-μ`, `c := 1/(4a)`), apply the EXISTING elementary lemma
  -- (Stage 2, `pow_one_add_sq_mul_exp_le`) to the FIRST factor at the
  -- REDUCED rate `c/2` (a bounded-as-`a→0` sup, same qualitative behaviour
  -- as the current `Dk`, just a factor bigger), and bound the SECOND factor
  -- by the TRIVIAL pointwise fact `t² ≥ R² ⟹ exp(-(c/2)t²) ≤ exp(-(c/2)R²)`
  -- for `R`-far zeros (no monotonicity/calculus needed — a SUP-based
  -- monotonicity argument was tried first and correctly avoided: it would
  -- have needed "the Gaussian-times-polynomial hump has narrowed inside
  -- radius `R`" as an EXTRA a-threshold lemma, more machinery than the
  -- half-rate split). Net per-zero rate: `exp(1/(16a))` (universal cap,
  -- unchanged) times `exp(-R²/(8a))` (the R-far trivial bound) gives
  -- `exp((1 − 2R²)/(16a))` — DECAYING (not growing) in `1/a` once `R² >
  -- 1/2`, e.g. `R := 1` gives rate `−1/(16a)`, strictly negative — the
  -- SIGN FLIP versus H3's `+1/(8a)` that was the actual obstruction. This
  -- is a genuinely NEW, checked, buildable fact (not previously identified
  -- by H3 or by `KnifeT34`'s independent T7–T10 route) — but it is a
  -- REFINEMENT of `AnnihilatorTail.lean`'s Stage 4 (`gaussianLeg_dressed_
  -- bound_le`), not a one-line patch: it needs (a) the wider band, (b) a
  -- new Stage-4-shaped theorem parametrized by `R` instead of using the
  -- global elementary lemma directly, (c) re-threading Stage 5's cutoff leg
  -- (`annihilatorCutoffLeg_bound`) — CLOSED via `KnifeT2Pow` but behind an
  -- OPAQUE existential constant whose `a`-DEPENDENCE is never exposed in
  -- its statement; before reusing it here that dependence must be checked
  -- (or a fresh explicit-in-`a` cutoff bound built) since an undetected
  -- growing-in-`a` cutoff constant would silently re-open the same wall one
  -- leg over.
  --
  -- (2) A SECOND, INDEPENDENT wall was found and RESOLVED while chasing (1):
  -- switching Zone 2 to the resonant family (`detunedWindow a (resFreq ρ₀
  -- a) x hx`, needed for (1)'s `R`-far argument to have any bite — a BARE,
  -- non-resonant Gaussian's transform is peaked at `γ = 0`, not `±γ₀`, so
  -- it supplies NO localized decay away from `±γ₀` at all, confirmed by
  -- direct computation of `mellinWindow_gauss_re/_im`'s shape) removes the
  -- one free parameter (`a` itself) that `exists_retuned_width`/
  -- `retuned_phase_dominant` used to align the annihilator polynomial
  -- `annPoly rs ρ₀`'s own fixed phase against the window's phase — `μ :=
  -- resFreq ρ₀ a = ρ₀.im − πa/(ρ₀.re−½)` is a DETERMINISTIC function of the
  -- SAME `a` the margin/tail rate comparison needs left free, so the two
  -- real "phantom" root `r_φ` to the root list — not tied to any actual
  -- zero (harmless: `zeroTransform_annihilated` only needs membership for
  -- zeros we WANT annihilated) — chosen in EXPLICIT closed form
  -- (`exists_real_root_phase_real`: solve the quadratic `p.im·u² +
  -- 2·p.re·B·u − p.im·B² = 0`, `B := ((ρ₀−½)²).im ≠ 0`, `p := annPoly rs
  -- ρ₀`, discriminant `4B²‖p‖² > 0` since `p ≠ 0`, root `u := B·(‖p‖ −
  -- p.re)/p.im`, degenerating cleanly to `u = 0` when `p.im = 0` via Lean's
  -- `x/0 = 0`) so that `annPoly (r_φ :: rs) ρ₀` is REAL and non-zero
  -- (`exists_phantom_root`). This decouples phase-alignment from `a`
  -- ENTIRELY: no retuning of `a` is needed downstream, because a REAL
  -- scalar dressing does not just PRESERVE phase dominance, it makes the
  -- dressed transform an EXACT rescaling — `zeroTransform (annihilatorOp
  -- rs g) ρ₀ = ((annPoly rs ρ₀).re)² · zeroTransform g ρ₀` whenever `annPoly
  -- rs ρ₀` is real (`zeroTransform_annihilatorOp_of_real`, pure algebra:
  -- `mellinWindow_annihilatorOp` + `zeroTransform_sq` + `(ab)² = a²b²`), so
  -- `Re(zeroTransform(dressed) ρ₀) = ((annPoly rs ρ₀).re)² · Re(zeroTransform
  -- g ρ₀)` (`re_zeroTransform_annihilatorOp_of_real`) — meaning the ENTIRE
  -- quantitative margin already proved for the UNDRESSED resonant window
  -- (`KnifeT7Margin.neg_t_ge_of_neg_zeroTransform_ge`/`_explicit`, fully
  -- explicit in `(a, C₁)`, ALREADY SORRY-FREE modulo its own `hEim`
  -- hypothesis) transports VERBATIM to the phantom-dressed window, scaled
  -- by a fixed positive constant. No new phase-dominance construction is
  -- needed for Zone 2 at all once the phantom root is used — a genuine
  -- simplification versus H3's plan.
  --
  -- (3) What is STILL missing to close `t + r < 0` outright (the honest
  -- Gaussian-leg refinement as an actual theorem (the algebra is checked by
  -- hand above but not yet formalized); (ii) expose or rebuild Stage 5's
  -- cutoff-leg constant with explicit `a`-dependence so its rate can be
  -- checked against (i)'s; (iii) discharge `KnifeT7Margin`'s own `hEim`
  -- hypothesis (itself staged as an open joint in THAT file — but tractable:
  -- `marginErrorBound ρ₀ a C₁ ~ exp(σ₀²/(4a))/(C₁√a)` and the margin's own
  -- `|Im G| ≳ marginP·marginE0 ~ exp((σ₀²−δ²)/(4a))/√a` with `δ = detuning
  -- ρ₀ a = O(a) → 0`, so the ratio of the two tends to the CONSTANT
  -- `1/(C₁√π)` as `a → 0` — choosing `C₁` large enough should make `hEim`
  -- hold for small `a`, a rate comparison of the SAME shape as `gaussCos_
  -- resonant_dominant_core`, not a new kind of argument); (iv) the four-
  -- point orbit's OWN contribution (mechanically ≤ 0, reusing `KnifeT34.
  -- orbitSet_sum_le` VERBATIM — it is stated generically in the window,
  -- so it applies unchanged to `G := annihilatorOp (r_φ :: rs) g`, no new
  -- lemma needed) plus (v) a final `Filter.eventually (nhdsWithin 0 (Ioi 0))`
  -- assembly threading (i)–(iv) together with the standing constraints `a <
  -- tunedWidth ρ₀ / 2`, `a ≤ ρ₀.im² / (2 log 2)`. Each of (i)–(v) is now a
  -- CONCRETE, individually-tractable analytic lemma (none is a "genuinely
  -- new missing ingredient" the way H3's `|Im ρ| ≥ c₀` gap was) — but
  -- assembling all five inside one dispatch's budget was not achieved
  -- closing path for the next session.
  -- ============================================================
  --
  -- H3c UPDATE (2026-07-11, "THE COMPLETE ASSEMBLY, ONE COMMITTED DRIVE"
  -- dispatch — additive, H3/H3b above stand unchanged). Genuine attempt at
  -- ALL FIVE remaining pieces, in order. TWO of five are now BUILT and
  -- SORRY-FREE (Zone 1b/`heightBandR`/`mirrorBandR`/`bandSetR`/`rootListR`/
  -- `annPoly_rootListR_ne_zero`, ready at `R = 1`; Zone 1c/
  -- `orbitSet_erase_sum_neg`, the orbit's own contribution proved STRICTLY
  -- negative — stronger than the `≤ 0` the plan asked for, generic in any
  -- window `G`, applies unchanged to the eventual dressed window). Piece
  -- (3) ("expose Stage 5's `a`-dependence") was investigated IN FULL, not
  -- merely estimated, and reveals a SECOND, DEEPER wall than H3/H3b found —
  -- one that piece (2)'s R-far refinement CANNOT reach, because it lives in
  -- a different leg entirely. Full account:
  --
  -- (1) THE NEW WALL, confirmed by direct computation from the corpus's OWN
  -- closed forms (not estimated): the SAME window `g := detunedWindow a μ x
  -- hx` must simultaneously satisfy `hEim` (KnifeT7Margin's error transfer
  -- AT `ρ₀`) and feed `AnnihilatorTail.annihilatorCutoffLeg_bound` (the
  -- FAR-TAIL cutoff leg, at every OTHER zero). `hEim`'s error bound
  -- (`KnifeT7Margin.mellinWindow_detunedWindow_error_bound_explicit`) is
  -- built on `KnifeConstruction.gaussTail_drift_bound`, whose OWN hypothesis
  -- `hn : |c| / (2*a) < n` forces the cutoff radius `n₀ :=
  -- marginCutoffRadius σ₀ a C₁ = |σ₀|/(2a) + C₁/√a` (`σ₀ := ρ₀.re - 1/2`,
  -- ρ₀'s OWN fixed off-line shift) to grow like `1/a` as `a → 0`,
  -- REGARDLESS of `C₁`'s value (`C₁/√a` is subdominant; `|σ₀|/(2a)` is the
  -- forced leading term) — this is intrinsic to the drift-tilted Gaussian
  -- tail-cutoff TECHNIQUE itself (the drift term `c·w` in `e^{-aw²+cw}`
  -- shifts the mass to `w = c/(2a) → ∞`), not a bookkeeping choice. Hence
  -- `x := marginWindowLevel σ₀ a C₁ = exp(2n₀+1)` is FORCED to blow up like
  -- `exp(|σ₀|/a)`. Feeding this SAME `x` into
  -- `AnnihilatorTail.annihilatorCutoffLeg_bound` (built on
  -- `KnifeT2Pow.mellinWindow_decay_uniform_pow`, whose own constant is `C =
  -- 2^k·D0 + 2^k·D2k` with `D0 = E·∫|g|`, `D2k = E·(…)`, and CRUCIALLY `E :=
  -- exp(K·L)`, `L := log(x)/2`, `K := |0-1/2|+|1-1/2| = 1` — the CRUDE,
  -- σ-uniform strip range `[0,1]`, the SAME kind of universal non-extremal
  -- cap the ORIGINAL H3 wall traced its own obstruction to, now recurring
  -- one leg over) gives `E = √x = exp(n₀ + 1/2)`, so `E ~ exp(|σ₀|/(2a))`
  -- and — since `D0, D2k`'s OTHER factors (`∫|detunedWindow|`,
  -- `∫|iteratedDeriv i detunedWindow|`) are genuinely POLYNOMIAL, not
  -- exponential, in `1/a` (`detunedWindow a μ x hx w = exp(-aw²)·cos(μw)·
  -- mirrorBump x hx w`, KnifeConstruction.lean:991-992 — a truncated
  -- Gaussian with no further exponential dependence beyond `x`'s own
  -- truncation radius) — the FINAL cutoff-leg constant `Ccut ~ Cd² ~
  -- E²·poly(1/a) ~ exp(|σ₀|/a)·poly(1/a)`.
  --
  -- (2) THIS RATE BEATS THE MARGIN, UNCONDITIONALLY, at every `ρ₀`: the
  -- margin's own leading term (`KnifeT7Margin.marginP a ^ 2 * (marginE0 ρ₀ a
  -- * (marginE0 ρ₀ a - 2 * marginEplus ρ₀ a))`, dominant as `a → 0` since
  -- `marginEplus ρ₀ a → 0` exponentially faster and `detuning ρ₀ a → 0`)
  -- scales like `exp(σ₀²/(2a))`. Since `|σ₀| < 1/2` always (the strip
  -- bound), `|σ₀| > σ₀²/2` for EVERY such `σ₀` (linear beats quadratic
  -- below `2`), so `exp(|σ₀|/a)` STRICTLY exceeds `exp(σ₀²/(2a))` at every
  -- width `a`, for EVERY `ρ₀` — not merely in a limit. This is the EXACT
  -- same "the ratio the comparison needs DIVERGES, not vanishes, as a → 0"
  -- pattern H3's original wall and `KnifeT34`'s independent T7–T10 route
  -- both found — now relocated to the CUTOFF leg rather than the Gaussian
  -- leg, and genuinely NEW (neither H3 nor H3b identified it; H3b's own
  -- point (3)(ii) explicitly flagged the RISK — "an undetected growing-in-a
  -- cutoff constant would silently re-open the same wall one leg over" —
  -- without checking it; this dispatch checked it and confirms the risk
  -- MATERIALIZES).
  --
  -- (3) WHY PIECE (2) CANNOT FIX THIS: the R-far half-rate split only
  -- refines the GAUSSIAN leg's own `gaussianLegConst` (Stage 4) — it never
  -- touches `x`'s forced growth, which is pinned to `ρ₀`'s OWN fixed shift
  -- `σ₀` via `marginWindowLevel`, entirely independent of the far-tail
  -- filtering radius `R`. Piece (1) (now built, Zone 1b above) and piece
  -- (5) (now built, Zone 1c above) are genuine, reusable, unblocked
  -- progress; piece (2) remains concretely buildable in isolation (the
  -- hand-checked algebra in H3b's own account above is correct) but
  -- deferred here since building it cannot, by itself, close `t + r < 0`
  -- while piece (3)'s wall stands unaddressed — spending further budget on
  -- it would not move the goal.
  --
  -- (4) THE ACTUAL REMAINING INGREDIENT (root cause, precisely located):
  -- `AnnihilatorTail.lean`'s own header (lines 52–71) records CHOOSING the
  -- "ECONOMY route" (`KnifeT2Pow.mellinWindow_decay_uniform_pow`, a crude
  -- GENERIC, support-radius-uniform IBP decay bound) over the "dress the
  -- amplitude" route the original H2 design anticipated, specifically
  -- because T2R's OWN drift-aware bound (`KnifeT2.
  -- cutoff_error_height_decay_rate`, which — per that file's own docstring,
  -- LIBRARY_MAP-cited — carries the SAME `exp(1/(8a))`-scale rate as the
  -- Gaussian leg, i.e. is NOT the source of the wall found here) only
  -- decays like `1/(1+γ'²)`, ONE power, not enough to beat the annihilator
  -- polynomial's own `(1+γ'²)^(4n)` growth. The ECONOMY route buys
  -- arbitrary polynomial order at the cost of the crude, support-radius-
  -- uniform `E := exp(K·L)` toll this dispatch traces precisely. Closing
  -- `t + r < 0` via this route genuinely requires a K-FOLD polynomial-order
  -- generalization of T2R's OWN drift-aware bound (not KnifeT2Pow's generic
  -- one) — a new construction on the same scale as `KnifeT2Pow.lean` itself
  -- (a new file, several hundred lines: iterated IBP against the
  -- DRIFT-TILTED amplitude `e^{-aw²+cw}` rather than the plain compactly-
  -- supported one), NOT a mechanical bookkeeping/exposure step. This is the
  -- genuinely open mathematical ingredient — confirmed, precisely located,
  -- and distinguished from H3's `|Im ρ| ≥ c₀` gap (which THIS route's
  -- phantom-root trick, Zone 2.5, genuinely retired) — kept as the SAME
  -- ============================================================
  --
  -- H3d UPDATE (2026-07-11, "BUILD THE BEAM, THEN CLOSE" dispatch — additive
  -- to H3/H3b/H3c above, which stand unchanged). Two pieces attempted per the
  -- dispatch's own design (hole (i): `n₀` is a LOWER bound in `gaussTail_
  -- drift_bound`, not a forced value; hole (ii): replace the economy route's
  -- crude `exp(K·L)` toll with a drift-aware, completed-square bound).
  --
  -- PIECE (B) — BUILT, GREEN, SORRY-FREE, confirms hole (i) exactly:
  -- `RiemannHypothesis/KnifeT7MarginRadius.lean` (new file, additive,
  -- `KnifeT7Margin.lean` untouched). `windowLevelAt n := exp(2n+1)` and
  -- `mellinWindow_detunedWindow_error_bound_at_radius` re-run `KnifeT7Margin`
  -- Part 2's SAME proof (widen `S = {rIn < |·|}` to `T = {n < |·|}`, apply
  -- `gaussTail_drift_bound` at `n`) with the cutoff radius `n` FREE instead of
  -- pinned to `marginCutoffRadius σ₀ a C₁`; `windowLevelAt_le_rIn` shows `n ≤
  -- rIn` holds UNCONDITIONALLY for every `n` (the `min(·,3/20) ≤ 3/20`
  -- argument never used anything about `marginCutoffRadius` beyond feeding
  -- `x := exp(2n+1)`). At the dial `n := 1/a`: BOTH of `gaussTail_drift_
  -- bound`'s hypotheses hold for EVERY `a > 0` given only the standing strip
  -- bound `|σ₀| < 1/2` (`lt_inv_of_abs_shift_lt_two`, `one_lt_windowLevelAt_
  -- inv` — no "`a` small enough" side condition needed, stronger than
  -- expected), and the resulting error bound has the EXPLICIT closed form
  -- `marginErrorBoundAt_inv_eq`: `(2/(2−|σ₀|))·exp((|σ₀|−1)/a)` — since
  -- `|σ₀| < 1/2 < 1`, this DECAYS to `0` exponentially fast as `a → 0⁺`,
  -- the exact opposite of the OLD `marginErrorBound`'s `exp(σ₀²/(4a))`
  -- (which GROWS). This retires hole (i) outright: `hEim` was never
  -- structurally forced to fail at small `a` — `marginCutoffRadius`'s
  -- particular `C₁/√a`-slack choice simply never tried the smaller dial.
  --
  -- PIECE (A) — RESISTS, a DEEPER and more FUNDAMENTAL wall than H3c's,
  -- confirmed by reading Mathlib source directly (not estimated): the
  -- dispatch's own route (iterate `mellinWindow_deriv2`; Leibniz-expand
  -- `detunedWindow`'s `2k`-th derivative; bound `mirrorBump`'s own
  -- derivatives to order `2k` by "the same route the corpus used" for
  -- `M1, M2`) requires those bump-derivative bounds to be `x`-INDEPENDENT
  -- (`x := windowLevelAt (1/a) → ∞` as `a → 0`, forced — Piece (B) above
  -- confirms `n ~ 1/a` is the SMALLEST viable dial, not merely a convenient
  -- one, since `gaussTail_drift_bound`'s hypothesis `|σ₀|/(2a) < n` already
  -- forces `n = Ω(1/a)` for any FIXED nonzero `σ₀`). This `x`-uniformity is
  -- NOT extractable from Mathlib's `ContDiffBump` API, and this is not a
  -- missing lemma to search for — it is a STRUCTURAL fact about the API's
  -- design: `Payment.mirrorBump x hx w = (someContDiffBumpBase ℝ).toFun
  -- (rOut/rIn) (rIn⁻¹ • w)` (`ContDiffBump.apply`,
  -- `Mathlib/Analysis/Calculus/BumpFunction/Basic.lean:126`), and
  -- `someContDiffBumpBase E := Nonempty.some hb.out` (`Basic.lean:98-100`)
  -- extracts its witness via `Classical.choice` on the Prop `HasContDiffBump
  -- E := ⟨out : Nonempty (ContDiffBumpBase E)⟩` — an OPAQUE selection with
  -- ZERO definitional connection to any concrete instance (confirmed: ℝ has
  -- a concrete candidate, `ContDiffBumpBase.ofInnerProductSpace`,
  -- `Mathlib/.../BumpFunction/InnerProduct.lean:32-34`, `toFun R x =
  -- smoothTransition((R−‖x‖)/(R−1))` — an EXPLICIT closed form that, worked
  -- by hand, DOES give `x`-uniform derivative bounds on `mirrorBump`, via
  -- the exact cancellation `mirrorBump x hx w = smoothTransition((rOut−|w|)
  -- ·(20/3))` on the transition band once `rOut−rIn = 3/20` is fixed [true
  -- for `x` above a small threshold] — but `someContDiffBumpBase ℝ` is
  -- PROVABLY not know-ably equal to `.ofInnerProductSpace`'s data: `Nonempty`
  -- is a `Prop`, proof-irrelevant, so `Classical.choice` on it forgets WHICH
  -- witness the ambient `HasContDiffBump ℝ` instance supplied, and
  -- `ContDiffBumpBase` is NOT a subsingleton — different instances give
  -- genuinely different `toFun`s). The PUBLIC `ContDiffBumpBase` interface
  -- exposes exactly FOUR properties (`mem_Icc`, `symmetric`, `smooth :
  -- ContDiffOn ℝ ⊤ (uncurry toFun) (Ioi 1 ×ˢ univ)` — QUALITATIVE, not a
  -- bound — `eq_one`, `support`) and NO quantitative derivative-magnitude
  -- fact at ANY order, let alone one uniform as `R := rOut/rIn → 1⁺` (which
  -- is exactly the regime `x → ∞` forces, since `rOut−rIn` is capped at
  -- `3/20` while `rIn → ∞`). Consequently `KnifeT2.mirrorBump_deriv_bounded`
  -- / `_deriv2_bounded` (the ONLY derivative information the corpus
  -- extracts, via `Continuous.bounded_above_of_compact_support` — the best
  -- possible from the public API) give constants `M1, M2` with NO known
  -- `x`-dependence bound, and CANNOT be strengthened to `x`-uniform ones
  -- without either (a) a new Mathlib theorem bounding `ContDiffBumpBase`'s
  -- derivatives uniformly as `R → 1⁺` (an upstream contribution, not a
  -- corpus one — the abstraction is deliberately opaque), or (b) replacing
  -- `Payment.mirrorBump`'s `ContDiffBump`-based construction with a
  -- DIFFERENT, concretely-defined taper carrying its own explicit derivative
  -- bounds (a genuine redefinition of `Payment.mirrorBump`, hence of
  -- `detunedWindow`, `cosGaussWin`'s consumers, `KnifeT2`, `KnifeT34`,
  -- `KnifeT7Margin`, `AnnihilatorTail` — everything downstream — FAR beyond
  -- "additive only"). **This is not a new discovery invented by this
  -- dispatch**: `KnifeT2.cutoff_error_height_decay_rate`'s OWN docstring
  -- (`KnifeT2.lean:1093-1099`, written 2026-07-11 by an earlier session)
  -- ALREADY flags precisely this: "Their `x`-UNIFORMITY … is NOT settled
  -- here … a uniform-in-`x` bound is a separate, open question left to T7's
  -- assembly." This dispatch's contribution is CONFIRMING that open question
  -- is the actual wall (via `windowLevelAt_le_rIn`/Piece B showing `n = 1/a`
  -- is forced, hence `x → ∞` is forced, hence the `x`-uniformity gap is
  -- squarely in the load-bearing path) and TRACING it to its precise root
  -- cause in Mathlib's `ContDiffBump` internals (the `Classical.choice`
  -- opacity above) rather than leaving it as an estimate. A SECOND,
  -- independent check: even granting an `x`-independent bound
  -- `Cd ≤ P(1/a,μ,k)·exp(1/(8a))` for `detunedWindow` ITSELF (the flat
  -- completed-square route applied directly, no support restriction), the
  -- resulting cutoff-leg constant `Ccut ~ Cd²` would scale like
  -- `exp(1/(4a))`, which still EXCEEDS the margin's own ceiling
  -- `exp(σ₀²/(2a)) < exp(1/(8a))` (`|σ₀| < 1/2 ⟹ σ₀² < 1/4`) at every `a` —
  -- so Piece (A) as the dispatch specified it (Leibniz on `detunedWindow`
  -- directly) would not even close the comparison if `x`-uniformity were
  -- free; ONLY a `2k`-fold generalization of `KnifeT2`'s Stage-7
  -- SUPPORT-RESTRICTED route (`cutoff_error_height_decay_rate`, integrating
  -- the `gTilde`-type error over `|w| ≥ rIn` only, picking up the ADDITIONAL
  -- Gaussian-tail suppression `~ exp(-a·rIn²) ~ exp(-1/a)` that beats the
  -- drift toll) has the right shape to win — and that route needs
  -- `mirrorBump`'s OWN derivatives to orders up to `2k = 2(2n+1)`, `x`-
  -- uniformly, i.e. the SAME wall, one level further in. Kept as the SAME
  -- one Mathlib-API-level obstruction (build new upstream `ContDiffBumpBase`
  -- derivative-uniformity machinery, or redefine `Payment.mirrorBump` on a
  -- concrete taper — either is a substantial, separately-scoped project, not
  -- a bookkeeping step).
  -- ============================================================
  --
  -- H3e UPDATE (2026-07-11, "THE TAPER CAMPAIGN" dispatch — additive to
  -- H3/H3b/H3c/H3d above, which stand unchanged). H3d's OWN prescribed exit
  -- ("redefine `Payment.mirrorBump` on a concrete taper") was executed as
  -- option (b): a NEW, additive file, `RiemannHypothesis/TaperWindow.lean`,
  -- replaces `ContDiffBump`'s opaque `Classical.choice` witness by
  -- `Real.smoothTransition` (Mathlib, `expNegInvGlue`-based, no
  -- `Classical.choice` anywhere in ITS construction), for the SAME fixed
  -- transition width `δ = 3/20` `Payment.mirrorBump` already uses. Result,
  -- BUILT, GREEN, SORRY-FREE (`#print axioms` on every declaration below
  -- prints exactly the standard trio, verified 2026-07-11):
  --
  -- (1) `taper (L w : ℝ) : ℝ` — the concrete taper, `= 1` on `|w| ≤ L/2 − δ`,
  -- `= 0` on `|w| ≥ L/2`, smooth, even (`taper_contDiff`, `taper_even`,
  -- `taper_eq_one`, `taper_support`, `taper_nonneg`, `taper_le_one`) — the
  -- full qualitative interface `ContDiffBumpBase` exposes for
  -- `Payment.mirrorBump`, reproduced from a CONCRETE formula.
  --
  -- (2) `taper_iteratedDeriv_bounded : ∀ n, ∃ M, 0 ≤ M ∧ ∀ L w, ‖iteratedDeriv
  -- n (taper L) w‖ ≤ M` — **THE WALL H3D NAMED IS RETIRED**: a genuinely
  -- `L`-UNIFORM (hence `x`-uniform, `x = exp L`) bound on every derivative
  -- order, something H3d confirmed by direct Mathlib-source reading is
  -- STRUCTURALLY unavailable for `Payment.mirrorBump`'s `ContDiffBumpBase`
  -- data (`Classical.choice` forgets which witness is in play; the public
  -- interface carries no derivative-magnitude fact at any order). The route:
  -- `Real.smoothTransition` is CONSTANT outside `[0,1]`, so its own
  -- derivatives (order ≥ 1) vanish there (`Set.EqOn.iteratedDeriv_of_isOpen`
  -- + `iteratedDeriv_const`); continuity on the compact `[0,1]`
  -- (`ContDiff.continuous_iteratedDeriv`) then gives an evaluation-point-free
  -- bound at every order (`smoothTransition_iteratedDeriv_bounded`); the
  -- FIXED affine reparametrization `w ↦ (L/2 ∓ w)/δ` (chain rule,
  -- `iteratedDeriv_comp_const_mul`/`_comp_const_add`, Mathlib's
  -- `IteratedDeriv/Lemmas.lean`) multiplies this by the FIXED constant
  -- `(1/δ)^n` — no `L`-dependence enters anywhere, because `δ` never varies;
  -- Leibniz for the product (`iteratedDeriv_fun_mul`, stated DIRECTLY for
  -- `iteratedDeriv` on a field — no `iteratedFDeriv`/iterated-norm detour
  -- needed) combines the two factor bounds into `taper`'s own.
  --
  -- (3) `taperWindow (a μ x : ℝ) (hx : 1 < x) : ℝ → ℝ := fun w ↦ cosGaussWin a
  -- μ w * taper (Real.log x) w` and `isWindow_taperWindow : IsWindow x
  -- (taperWindow a μ x hx)` — the `Payment.mirrorBump`-free drop-in
  -- replacement for `KnifeConstruction.detunedWindow`, proved a genuine
  -- window by the SAME smoothness/evenness/support argument as
  -- `detunedWindow_isWindow`, factor for factor.
  --
  -- (4) WHAT THIS RETIRES, PRECISELY: H3d's Piece (A) diagnosis was that the
  -- `2k`-fold generalization of `KnifeT2`'s Stage-7 support-restricted route
  -- (`cutoff_error_height_decay_rate`) — the ONLY route with the right
  -- exponential RATE to beat the annihilator polynomial's growth — needs
  -- `mirrorBump`'s own derivatives bounded to order `2k`, `x`-uniformly, and
  -- that this is "NOT extractable from Mathlib's `ContDiffBump` API… a
  -- STRUCTURAL fact about the API's design", not a missing-lemma search.
  -- `taper_iteratedDeriv_bounded` supplies EXACTLY that missing fact, for the
  -- `taper`-based replacement, at every order, with a fully explicit proof.
  --
  -- (5) WHAT STILL REMAINS (the honest residue, why this stays the SAME ONE
  -- touched): retiring the `x`-uniformity BLOCKER is not the same as having
  -- BUILT the `2k`-fold engine itself. `KnifeT2.lean`'s Stages 1–7 (1250
  -- lines) hand-derive `cosGaussWin`'s own closed-form 1st/2nd derivatives
  -- and a single IBP step for `k = 1`; the mission's route (iterate
  -- `Annihilator.mellinWindow_deriv2` — the EXACT Mellin-multiplier identity,
  -- not an IBP inequality — `k` times against `taperWindow`, then bound the
  -- `2k`-th derivative's `L¹` norm against the drift-tilted amplitude via
  -- `KnifeConstruction.gaussTail_drift_bound`'s completing-the-square) needs,
  -- beyond piece (1)/(2) above: (i) a bound on `iteratedDeriv j (cosGaussWin a
  -- μ) w` at EVERY order `j` (not just `j ≤ 2`, `KnifeT2`'s `cosGaussWin1`/
  -- `cosGaussWin2`) — structurally a Hermite-polynomial-times-Gaussian ladder
  -- (provable by induction: differentiating `P(w)cos(μw)+Q(w)sin(μw))
  -- e^{-aw²}` stays in that same shape with `deg P, deg Q` increasing by `≤1`
  -- each step), not yet formalized; (ii) the Leibniz expansion of
  -- `iteratedDeriv (2k) taperWindow`, using (i) and `taper_iteratedDeriv_
  -- bounded`, restricted (per the dispatch's own suggested shortcut) to the
  -- ANNULUS `L/2−δ ≤ |w| ≤ L/2` for every term where `taper` is
  -- differentiated (since `taper`'s derivatives of order `≥ 1` vanish
  -- identically outside that annulus — provable the SAME way as `taper_
  -- iteratedDeriv_bounded`'s own vanishing-outside-`[0,1]` step, transported
  -- through the affine reparametrization — this is what was meant to let the
  -- construction avoid full Hermite bookkeeping on the CUTOFF legs, though
  -- (i) is still needed for the UNCUT leg where `taper ≡ 1`); (iii) the
  -- completing-the-square `L¹` bound itself, threading `gaussTail_drift_
  -- bound`'s existing closed form (or a whole-line variant of it) against
  -- (i)+(ii)'s polynomial envelope; (iv) porting `KnifeT7Margin`'s five
  -- `KnifeT7MarginRadius.lean` lemmas from `detunedWindow` to `taperWindow`
  -- (should transport with no new phase-dominance content, since they
  -- consume only the bump-interface facts `taper_eq_one`/`_support`/`_le_one`/
  -- `_contDiff`/`_even` piece (1)/(2) already supply, plus Gaussian algebra —
  -- NOT attempted this dispatch, budget spent on (i)–(iii)'s scoping); (v)
  -- the final `Filter.eventually` assembly comparing the new cutoff-leg rate
  -- against the margin's `exp(σ₀²/(2a))` ceiling and against `orbitSet_erase_
  -- (i)–(v) is now CONCRETE and INDIVIDUALLY tractable (none is an
  -- unavailable-API wall the way H3d's finding was) — but assembling a
  -- `KnifeT2`-scale (order-1250-line) construction generalized to arbitrary
  -- `k`, correctly, was genuinely not achievable inside this dispatch's
  -- budget without risking an unverified or incorrect claim; kept honest as
  -- former root cause and re-mapped to a concrete (i)–(v) construction plan.
  -- ============================================================
  --
  -- H3f (2026-08-30): CLOSED. The construction, in five moves.
  -- (1) `rootListR 1` — the radius-1 double band minus the Klein orbit (Zone 1b, unchanged);
  -- (2) `exists_phantom_root` (Zone 2.5, unchanged) — one extra REAL root makes `annPoly`
  --     real and non-zero at ρ₀, so the dressing is a positive scalar there;
  -- (3) `ZoneTwoTaper.eventually_taper_margin` — the taper carrier's own quantitative margin
  --     (`KnifeT7Margin.mellinWindow_cosGaussWin_margin_and_bounds` is carrier-free; the only
  --     new input is `TaperMarginRadius.mellinWindow_detunedWindow_error_bound_at_radius_taper`
  --     at the `n := 1/a` dial, whose closed form DECAYS like `exp((|σ₀|-1)/a)`);
  -- (4) `ZoneTwoTaper.tendsto_farConst` — the far tail, resonance kept, `→ 0` as `a → 0⁺`;
  -- (5) `ZoneTwoTaper.weilForm_neg_of_annihilated_near_of_dominated_far` — the explicit-formula
  --     assembly: band zeros are LITERAL zeros, the three other orbit points are strictly
  --     negative, and every remaining zero is dominated by `farConst a · (m_ρ/‖ρ‖²)`.
  refine ZoneTwoTaper.exists_window_weilForm_neg_taper ρ₀ hξ hσ hγ
    ((r_φ : ℂ) :: rootListR 1 hR (⟨ρ₀, hξ⟩ : XiZeros)) hreal hne ?_
  intro ρ' horb hband
  refine List.mem_cons_of_mem _ ?_
  have hmem : ρ' ∈ bandSetR 1 (⟨ρ₀, hξ⟩ : XiZeros) \ orbitSet (⟨ρ₀, hξ⟩ : XiZeros) := by
    refine ⟨?_, horb⟩
    show ρ' ∈ heightBandR 1 (⟨ρ₀, hξ⟩ : XiZeros) ∪ mirrorBandR 1 (⟨ρ₀, hξ⟩ : XiZeros)
    rcases hband with h | h
    · refine Set.mem_union_left _ ?_
      show |ρ'.val.im - ρ₀.im| ≤ 1
      exact h
    · refine Set.mem_union_right _ ?_
      show |(-ρ'.val.im) - ρ₀.im| ≤ 1
      have hrw : (-ρ'.val.im) - ρ₀.im = -(ρ'.val.im + ρ₀.im) := by ring
      rw [hrw, abs_neg]
      exact h
  simp only [rootListR]
  refine List.mem_map.mpr ⟨ρ', ?_, rfl⟩
  rw [Finset.mem_toList, Set.Finite.mem_toFinset]
  exact hmem

private theorem domination_annihilator : DominationHypothesis :=
  fun ρ₀ hξ hσ =>
    exists_window_weilForm_neg_annihilator ρ₀ hξ hσ (xiZero_im_ne_zero hξ)

end RH.Thesis.AnnihilatorAssembly

end

section

namespace RH.Thesis

theorem _root_.P2MW.S_RH_Thesis_weil_criterion_windows_proved.solution :
    StabilityHypothesis → ∀ s : ℂ, IsNontrivialZero s → s.re = 1 / 2 :=
  weil_criterion_of_domination AnnihilatorAssembly.domination_annihilator

end RH.Thesis

end
