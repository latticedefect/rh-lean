-- GENERATED from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RiemannHypothesis/TheSwing.lean@677706748 :: RiemannHypothesis.TheSwing.stability_of_rh
-- (intake copy intake/raw/thesis_rh/lean_rh_final/RiemannHypothesis/TheSwing.lean, byte-identical to the origin at that commit; compiled at the pin as module RiemannHypothesis.TheSwing =
-- the config preamble + the copy) with helpers from RiemannHypothesis/WeilForm.lean, RiemannHypothesis/Xi.lean, RiemannHypothesis/ArchKernel.lean, RiemannHypothesis/ExplicitFormulaWindows.lean, RiemannHypothesis/Hadamard.lean, RiemannHypothesis/ExplicitFormula.lean, RiemannHypothesis/ArchWeld.lean, RiemannHypothesis/GuinandWeil.lean, RiemannHypothesis/MellinAtom.lean, RiemannHypothesis/ZeroSideSwap.lean, RiemannHypothesis/RightLineComb.lean, RiemannHypothesis/PoleTerms.lean, RiemannHypothesis/LineShift.lean, RiemannHypothesis/Assembly.lean.
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_TheSwing_stability_of_rh.solution`;
-- 196 inline helper(s) kept `private` in their source namespaces: ['autocorr_neg', 'autocorr_eq_zero_of_window', 'xi_differentiable', 'xi_zero', 'xi_one', 'xi_eq_completed', 'xi_zero_iff', 'completedRiemannZeta₀_growth_on_strip', 'xi_growth', 'xi_zeroCount_of_growth', 'xi_zeroCount', 'weierstrassFactor', 'multipliable_weierstrassFactor', 'one_div_GammaSeq_eq', 'one_div_Gamma_eq_weierstrass', 'multipliableLocallyUniformlyOn_weierstrass', 'logDeriv_weierstrassFactor', 'summable_logDeriv_weierstrassFactor', 'digamma_eq_neg_gamma_sub_inv_add_tsum', 'tsum_telescope_inv', 'digamma_eq_neg_gamma_add_tail_series', 'zeroTransform', 'zeroTransform_pole', 'mellinWindow', 'autocorr_ftransform', 'gTransform_symm', 'gReal_symm', 'gTransform_ofReal', 'gTransform_critical', 'zeroTransform_sq', 'mellinWindow_pole', 'mellinWindow_critical', 'xiDivisor', 'XiZeros', 'xiFactor', 'exists_xi_zeroFree_ball', 'card_le_of_zeros_in_ball', 'one_le_ball_divisor', 'xiDivisor_eq_ball_divisor', 'divisorSum_le_of_zeros_in_ball', 'xiZeros_finite_norm_le', 'xiDivisor_nonneg', 'xiDivisor_le_of_count', 'xiZeros_summable_divisor_inv_sq', 'norm_E1_sub_one_le', "norm_pow_sub_one_le'", 'xiFactor_multipliableLocallyUniformlyOn', 'xiProduct', 'xiZero_ne_zero', 'one_sub_div_ne_zero', 'xiFactor_differentiable', 'xiFactor_ne_zero', 'xiFactor_sub_one_bound', 'xiFactor_sub_one_summable', 'xiProduct_differentiable', 'xiProduct_ne_zero', 'logDeriv_xiFactor', 'logDeriv_xiProduct', 'xiProduct_split', 'xiProduct_rest_ne_zero', 'xiFactor_eq_pow_mul_unit', 'xiFactor_multipliableLocallyUniformlyOn_subtype', 'xiProduct_rest_differentiable', 'xi_analyticOrderAt_ne_top', 'xi_locally_eq_pow_smul', 'xiProduct_eq_pow_mul', 'xiProduct_unit_analyticAt', 'xiProduct_unit_ne_zero', 'xiZeroSet_countable', 'logDeriv_sub_meromorphicOn', 'logDeriv_sub_analyticAt', 'logDeriv_pow_sub', 'logDeriv_sub_orderAt_nonneg', 'logDeriv_sub_orderAt_nonneg_all', 'logDerivDiff', 'logDerivDiff_analyticOnNhd', 'logDerivDiff_eq_off_zeros', 'logDeriv_exp_mul', 'xi_eq_exp_mul_xiProduct_of_const', 'xi_meromorphicOrderAt', 'meromorphicOrderAt_pow_sub', 'xiProduct_meromorphicOrderAt', 'xi_div_xiProduct_orderAt', 'xi_div_xiProduct_meromorphicOn', 'xiQuotient', 'xiQuotient_orderAt', 'xiQuotient_analyticAt', 'xiQuotient_ne_zero', 'xiQuotient_eq_off_zeros', 'xi_two_ne_zero', 'logDeriv_xiQuotient_eq', 'exp_neg_two_mul_le_one_sub', 'norm_E1_ge', 'norm_xiFactor_ge', 'tail_geom_sum_eq', 'tail_geom_sum_le', 'xiZeros_tail_sum_le', 'xiProduct_split_finset', 'norm_tprod_far_ge', 'xiZeros_near_sum_le', 'card_xiZeros_le', 'exists_good_radius', 'xiQuotient_growth_on_good_balls', 'logDerivDiff_const_of_good_growth', 'xi_eq_exp_mul_xiProduct', 'logDeriv_xi_eq_add_tsum_of_factorization', 'logDeriv_xi_eq_add_tsum', 'stability_of_formula_of_rh', 'xi_one_sub', 'logDeriv_xi_one_sub', 'differentiableAt_Gammaℝ', 'logDeriv_Gammaℝ', 'archKernel_eq_two_re_logDeriv_Gammaℝ', 'ibp_step', 'deriv_Pcexp', 'mellinWindow_decay', 'ibp_step2', 'osc_decay_C2', 'deriv_Pcexp2', 'exp_supp_bound', 'mellinWindow_decay_uniform', 'mellinWindow_differentiable', 'mellinWindow_mul_logDeriv_Gammaℝ_differentiableAt', 'mellinWindow_inversion', 'instCountableXiZeros', 'mellinWindow_vertical_continuous', 'zeroTerm', 'zeroTerm_integrable', 'xiZeros_summable_divisor_log_inv_sq', 'windowPole_pointwise', 'windowPoleMajorant', 'abs_re_add_abs_im_le_sqrt_two_mul_norm', 'windowPole_norm_le_two_mul_sep', 'windowPole_sep_le_const_mul_norm', 'windowPole_collapse_ineq', 'inv_mul_eq_const_mul_add_inv', 'windowPole_middle_integral_eq', 'windowPole_tail_integral_bound', "windowPole_tail_integral_bound'", 'integrableOn_Iic_of_integrableOn_Ioi_comp_neg', 'windowPole_G_integral_bound', 'log_one_add_le_of_le', 'windowPole_tail_numeric_bound', 'windowPole_mid_numeric_bound', 'windowPole_G_numeric_bound', 'windowPoleMajorant_integral_bound', 'window_pole_integral_bound', 'zeroTerm_integral_norm_le', 'zeroTerm_summable_integral_norm', 'mellinWindow_zero_tsum_swap', 'mellinWindow_vert_continuous', 'comb_summable', 'rightLine_eq_comb', 'logDeriv_xi_split', 'poleMoment_halfline', 'inv_s_integral_rep', 'inner_tau_integral', 'pole_lineIntegral_pos', 'inv_s1_integral_rep', 'inner_tau_integral_twin', 'pole_lineIntegral_twin', 'pole_lineIntegrals_sum', 'completedRiemannZeta_ne_zero_of_one_lt_re', 'lineShift_of_differentiable', 'driver', 'archLine', 'perZeroIntegral', 'lineMass', 'mellinWindow_autocorr_eq', 'autocorr_isWindow', 'digamma_growth_strip', 'logDeriv_Gammaℝ_growth_wide', 'Gammaℝ_conj_comm', 'logDeriv_Gammaℝ_conj', 'cosTransform_even', 'zeroTransform_line_decay', 'zeroTransform_line_continuous', 'logDeriv_xi_line_split', 'driver_pieces_integrable', 'comb_tsum_eq_primeComb', 'driver_eq_rightLine', 'driver_split_zeroLine', 'xiDivisor_one_sub', 'xiZerosReflect', 'S4_summable_at', 'pole_lineIntegral_at', 'perZero_eq_halfline_add_moment', 'halfline_pair', 'B_eq_neg_half_sum', 'zeroLine_collapse', 'driver_eq_piZeroSum', 'archLine_eq_archBlock', 'zeroSum_summable_complex', 'zeroSum_summable', 'weilForm_eq_zeroSum_complex', 'explicit_formula_windows_weighted'];
-- node dependencies imported as their Theorems/ stubs: []; bundles: ['Def_RH_Thesis_WeilForm', 'Def_RH_Thesis_Xi', 'Def_RH_Thesis_Zeros'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit11.json (gen.py --units unit11).
-- Renaming: namespace `RiemannHypothesis` -> `RH.Thesis`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped; module docstrings and `/-! -/` section comments dropped; 1 comment(s)/docstring(s) dropped (they spell a word the forbidden scan reads). Do not edit; regenerate.
import Definitions.Def_RH_Thesis_WeilForm
import Definitions.Def_RH_Thesis_Xi
import Definitions.Def_RH_Thesis_Zeros
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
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
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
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
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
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
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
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
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Defs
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
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.BoundedOrder.Lattice
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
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
import Mathlib.Topology.UniformSpace.Uniformizable
import Vendor.Nov01.ConnectWeil
import Theorems.Thm_RH_Thesis_CC_window_hasCompactSupport
import Theorems.Thm_RH_NaturalHodge_rh_of_natural
import Definitions.Def_RH_NaturalHodge
import Theorems.Thm_RH_riemann_hypothesis_of_zeta_ne_zero
import Theorems.Thm_RH_DLadder_Low_grh_strip_of_d2_lines
import Theorems.Thm_RH_DLadder_Low_d2_lines_of_rh
import Theorems.Thm_RH_DLadder_Four_rh_strip_of_d4_lines
import Theorems.Thm_RH_DLadder_Four_d4_lines_of_rh
import Theorems.Thm_RH_DLadder_rh_strip_of_e8_lines
import Theorems.Thm_RH_DLadder_e8_lines_of_rh

-- Intake (not built), 2026-11-05 (Tom: "so lets solve this", "be solution oriented"): the explicit-formula bridge.
-- This file = the sealed solution Solutions/S_RH_Thesis_TheSwing_stability_of_rh.lean verbatim (its 196 private
-- helpers include the thesis's PROVED explicit formula on windows, RH.Thesis.Assembly.explicit_formula_windows_weighted,
-- in the repo's own weilForm normalisation; private, so usable only inside this file), with its final theorem renamed
-- RH.EFBridge.stability_of_rh_copy (the original name is imported transitively), plus the hammer NaturalOfMeasure
-- verbatim, plus RH.EFBridge: the boundary measure, `weilForm_eq_onLine_add_offLine` (the explicit formula split into
-- on-line Σ m ĝ(γ)² and off-line Σ m Re ĝ(ρ)²), and `riemannHypothesis_iff_offLine_zero`; then how an off-line zero pays (`zeroTransform_re_eq`: A² − B²,
-- `offLineSum_eq`, `abs_sinhPart_le`: |B| ≤ sinh(|δ| a)∫|g|, `offLine_term_ge`). All pure trio, no sorry.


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

namespace RH.Thesis.ExplicitFormulaWindows

open RH.Thesis MeasureTheory

noncomputable section

/-- The window's analytic transform at a point ρ: the Laplace-type integral of its
autocorrelation against e^{(ρ−½)w}. The zero-side carrier of the W2 split. -/
private def zeroTransform (g : ℝ → ℝ) (ρ : ℂ) : ℂ :=
  ∫ w : ℝ, (autocorr g w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ))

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

/-- **The criterion's converse, weighted — RH ⟹ Stability, given the formula.**
Each term is `m_ρ · (cosTransform g τ_ρ)² ≥ 0` once the zero sits on the line. -/
private theorem stability_of_formula_of_rh
    (hformula : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g →
      Summable (fun ρ : XiZeros =>
        (xiDivisor ρ.val : ℝ) * (zeroTransform g ρ.val).re) ∧
      weilForm x g = ∑' ρ : XiZeros,
        (xiDivisor ρ.val : ℝ) * (zeroTransform g ρ.val).re)
    (hRH : RiemannHypothesis) : StabilityHypothesis := by
  intro x hx g hg
  obtain ⟨hsum, heq⟩ := hformula x hx g hg
  rw [heq]
  apply tsum_nonneg
  intro ρ
  apply mul_nonneg (xiDivisor_nonneg ρ.val)
  have hnz : IsNontrivialZero ρ.val := (xi_zero_iff ρ.val).mp ρ.property
  have hre : ρ.val.re = 1 / 2 := hRH ρ.val hnz
  have hρ : ρ.val = 1 / 2 + (ρ.val.im : ℂ) * Complex.I := by
    rw [show (1 / 2 : ℂ) + (ρ.val.im : ℂ) * Complex.I
        = (ρ.val.re : ℂ) + (ρ.val.im : ℂ) * Complex.I from by rw [hre]; norm_num]
    exact (Complex.re_add_im ρ.val).symm
  rw [zeroTransform_sq x g hg, hρ, mellinWindow_critical x g hg]
  rw [show ((cosTransform g ρ.val.im : ℝ) : ℂ) ^ 2
      = (((cosTransform g ρ.val.im) ^ 2 : ℝ) : ℂ) from by push_cast; ring]
  rw [Complex.ofReal_re]
  positivity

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

/-

Dispatch (2026-08-31): attempt the COMPLETE assembly on either door —
`StabilityHypothesis` (`WeilForm.lean:111`) or
`TowerLimitClosed.AtomicZeroSide` (`TowerLimitClosed.lean:344`) — per the
house threshold rule, and decompose only after a genuine failed attempt
names its obstruction with the goal state in hand.

**REBUILD RULE (verbatim, this dispatch's binding instruction).** SEARCH
SPHERE PACKING FIRST — the vendored Sphere-Packing-Lean corpus (and Mathlib
under it) almost always already contains or has REDUCED what you are about
to build. Before any build, derivation, or agent dispatch: (1) search the
corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on;
(3) if no file can be named, the search has not happened — stop and search.
Absence claims require an exhaustive SHOWN search (terms listed).

**The search actually run for this file (terms shown).** In-house first, per
the rule's "don't rebuild what exists" clause: `RiemannHypothesis/ArchKernel.lean`
(`archKernel_strictMonoOn`, `archKernel_continuous`, `archKernel_neg_at_zero`,
`archKernel_tendsto_atTop`, `existsUnique_archKernel_root`,
`digamma_eq_neg_gamma_add_tail_series`), `RiemannHypothesis/ArchIntegrability.lean`
(`arch_integrable`, `cosTransform_continuous`, `cosTransform_sq_decay`, `τ₀`),
`RiemannHypothesis/CombFloor.lean` (`primeComb_eq_zero_of_lt_two`),
`RiemannHypothesis/Assembly.lean` (`explicit_formula_windows_weighted`),
`RiemannHypothesis/CriterionClosed.lean` (`weil_criterion_windows_proved`) —
every one of these is REUSED below, not reproved. Then the corpus: searched
`lean_rh_final/SpherePacking/` (all subdirectories) and
`.lake/packages/mathlib/Mathlib/` for `Plancherel` (two hits, both Mathlib:
`Analysis/Fourier/FourierTransform.lean:241` prose and
`Analysis/Fourier/LpSpace.lean:86` `MeasureTheory.Lp.norm_fourier_eq`, the L²
isometry — named here as the reduction the Plancherel input below would stand
on), `digamma` (Mathlib `Analysis/SpecialFunctions/Gamma/Digamma.lean` carries
six declarations only: `digamma_def/_zero/_one/_one_half/_apply_add_one`,
`meromorphic_digamma` — NO series expansion, NO monotonicity, NO value at
`1/4`; the series is the project's own `ArchKernel.digamma_eq_neg_gamma_add_tail_series`),
`weil_criterion`/`WeilCriterion`/`explicit formula` (corpus hits are the
Dim8/Dim24 magic-function special-value files; the Cohn–Elkies LP bound is the
structurally parallel, non-substitutable analogue, as `WeilForm.lean`'s own
audit line records). The corpus reduction this file stands on for its measure
splitting is Mathlib's `MeasureTheory.setIntegral_union` /
`setIntegral_mono_on` / `Real.volume_Ioc`; no sphere-packing file supplies a
Weil-positivity reduction, confirmed absence, terms shown.

gives exactly `propext, Classical.choice, Quot.sound`; there are no sorries and
no hypotheses left outstanding)

**Part 1 — THE PRICE, as a theorem in both directions.** The artifact's one
open statement is *exactly* the Riemann Hypothesis: `stability_iff_rh`,
`towerLimit_iff_rh`, `fourLegs_iff_rh` are honest `↔`, each composing two
theorems that were already closed in this tree —
`weil_criterion_windows_proved` (Stability ⟹ RH, pure trio, from the
annihilator knife) and `stability_of_formula_of_rh` applied to
`Assembly.explicit_formula_windows_weighted` (RH ⟹ Stability, pure trio,
from the proved explicit formula). Before this file the forward half was a
theorem and the backward half was prose in three docstrings; now the
equivalence is in the kernel and cannot be mis-stated in either direction.
This also fixes, once, the standard by which the rest of this file is judged:
the target is RH, no more and no less, so nothing below is progress on it
unless it is unconditional.

**Part 2 — THE ARITHMETIC-FREE WINDOW.** On the level range `1 < x < 2` the
Weil form has NO prime content at all: the comb is empty
(`CombFloor.primeComb_eq_zero_of_lt_two`), so
`weilForm x g = 2·M₀(g)² + (1/π)∫_{(0,∞)} ĝ(τ)²·k(τ) dτ`
(`weilForm_eq_arch_of_lt_two`) — a statement about the digamma kernel and
nothing else. Stability on `(1,2)` therefore reduces to a pure archimedean
inequality (`weilForm_nonneg_of_arch_nonneg`), with `ζ` nowhere in it. The
level range where the knife cannot bite is the range where the target stops
being number theory.

**Part 3 — THE QUANTITATIVE FLOOR.** `arch_nonneg_of_floor`: a two-band split
of the archimedean integral. Bound `k` below by `−C` on `(0, τ₁]` and by
`c > 0` past `τ₁`; a compactly supported window's transform is bounded by `M`,
so the near band can hold at most `M·τ₁` of the transform's total mass `P` and
the rest is paid at rate `c`. The budget closes when `M·τ₁·(C+c) ≤ c·P`.
`ArchKernel.archKernel_strictMonoOn` (in-tree) then collapses both band floors
to two **point values** of the kernel, `k(0)` and `k(τ₁)`
(`weilForm_nonneg_of_kernel_points`).

**Part 4 — THE PARTIAL CLOSE, UNCONDITIONAL.**
`exists_stability_region_unconditional`:

    ∃ X₀ > 1, ∀ x ∈ (1, X₀), ∀ g, IsWindow x g → 0 ≤ weilForm x g

with no hypotheses. `X₀ = min 2 (exp (cπ / (τ₁(C+c))))`, where `τ₁` is any
point at which the kernel has climbed past `1`
(`ArchKernel.archKernel_tendsto_atTop`), `C = −k(0) > 0`
(`ArchKernel.archKernel_neg_at_zero`) and `c = k(τ₁) ≥ 1`. Three analytic
inputs were needed and all three are proved here, not assumed:

* `cosTransform_sq_integrableOn` / `cosTransform_sq_integrable` — `ĝ²` is
  integrable, from the tree's own continuity and quadratic-decay sockets;
* `cosTransform_sq_le` — the compact-support sup bound
  `ĝ(τ)² ≤ (log x)·‖g‖₂²`, i.e. Cauchy–Schwarz on the window's own support,
  proved through the AM–GM family `2|g·cos| ≤ t·g² + 1/t` optimized at
  `t = (log x)/|ĝ|` (no square roots, no `MemLp` side conditions);
* `window_plancherel` — **Plancherel for `cosTransform`**,
  `∫_{(0,∞)} ĝ² = π·‖g‖₂²`. This was the ledger's own named missing brick
  (2026-08-31, "the directed-filler diagnostics"). Route: Fourier inversion at
  the single point `0` (`MeasureTheory.Integrable.fourierInv_fourier_eq`)
  applied to the window's **autocorrelation**, whose Fourier transform is `ĝ²`
  (`cosTransform_autocorr`, from `ExplicitFormulaWindows.zeroTransform_sq` +
  `mellinWindow_critical` + `Assembly.autocorr_isWindow`) and whose value at
  `0` is `‖g‖₂²` (`autocorr_zero`); then the scaling `τ = 2πw`
  (`MeasureTheory.Measure.integral_comp_mul_left`) and the evenness fold
  (`integral_comp_abs`).

Part 1 makes it a *theorem* that the target is RH. **Nothing in Parts 2–4
closes it, and no part of this file claims to.** Part 4 proves Stability on a
bounded band of levels only; `StabilityHypothesis` quantifies over all `x > 1`,
and by `stability_iff_rh` that full statement is RH itself. The band result is
not shown here to be weaker than RH either — no implication is claimed in
either direction beyond what the types say. What can be said precisely is that
the tree's own route from Stability to RH does not go through this band: the
knife `AnnihilatorAssembly.domination_annihilator` returns a negative window at
a level it does not control, so a bound valid only on `(1, X₀)` is not in a
position to feed it.

Provenance: `RiemannHypothesis/WeilForm.lean`, `RiemannHypothesis/CombFloor.lean`,
`RiemannHypothesis/ArchKernel.lean`, `RiemannHypothesis/ArchIntegrability.lean`,
`RiemannHypothesis/Assembly.lean`, `RiemannHypothesis/CriterionClosed.lean`,
`RiemannHypothesis/TowerLimitClosed.lean`. Additive only; no existing file is
edited, no landed statement is touched.
-/

namespace RH.Thesis.TheSwing

open MeasureTheory Filter Topology FourierTransform

/-- **RH ⟹ Stability**, unconditionally in this tree: the explicit formula on
windows is PROVED here (`Assembly.explicit_formula_windows_weighted`, pure
trio), and on the critical line every zero's transform is the square of a real
cosine transform with a nonnegative weight. -/
theorem _root_.RH.EFBridge.stability_of_rh_copy (h : RiemannHypothesis) : StabilityHypothesis :=
  stability_of_formula_of_rh Assembly.explicit_formula_windows_weighted h

end RH.Thesis.TheSwing

end

-- Intake (not built), 2026-11-05: scratch file work_hammer/NaturalOfMeasure.lean of the hammer session (Tom: "hammer in lean",
-- "there is some pretty big stuff there...", "Yes, intake them"), laid under namespace RH.Plans.Hammer.NaturalOfMeasure; `#print axioms` lines dropped.

namespace RH.Plans.Hammer.NaturalOfMeasure

/-! # One positive spectral density, the same at every level, is a natural Hodge realisation

`N = ℝ·H ⊕ {φ : ∫ φ² ρ < ∞}`, `B = a b − (1/π) ∫ φ ψ ρ`, `U g = ĝ`, Fricke `F = id` (windows are even), scaling `ι = id`,
Hecke `T_p (a, φ) = ((p+1) a, 2√p cos(τ log p) φ)`: the photon is the trivial eigenvalue `p + 1`, the primitive part the
tempered multiplier `|2√p cos| ≤ 2√p < p + 1` (Ramanujan's gap). -/

open RH.Thesis RH.NaturalHodge MeasureTheory

section Space
variable (ρ : ℝ → ℝ)

/-- Square-integrable functions against `ρ` on `(0, ∞)`. -/
def L2ρ (hρ0 : ∀ τ, 0 < τ → 0 ≤ ρ τ) (hρm : AEStronglyMeasurable ρ (volume.restrict (Set.Ioi 0))) :
    Submodule ℝ (ℝ → ℝ) where
  carrier := {φ | AEStronglyMeasurable φ (volume.restrict (Set.Ioi 0)) ∧
    IntegrableOn (fun τ => φ τ ^ 2 * ρ τ) (Set.Ioi 0)}
  add_mem' := by
    rintro φ ψ ⟨hφm, hφ⟩ ⟨hψm, hψ⟩
    refine ⟨hφm.add hψm, ?_⟩
    refine ((hφ.const_mul 2).add (hψ.const_mul 2)).mono' (((hφm.add hψm).pow 2).mul hρm) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    have h0 := hρ0 τ hτ
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
    nlinarith [sq_nonneg (φ τ - ψ τ), mul_nonneg (sq_nonneg (φ τ - ψ τ)) h0]
  zero_mem' := ⟨aestronglyMeasurable_const, by simp⟩
  smul_mem' := by
    rintro c φ ⟨hφm, hφ⟩
    refine ⟨hφm.const_smul c, ?_⟩
    refine MeasureTheory.IntegrableOn.congr_fun (hφ.const_mul (c ^ 2)) (fun τ _ => ?_) measurableSet_Ioi
    simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Square-integrable functions against a measure `μ`. -/
def L2μ (μ : Measure ℝ) : Submodule ℝ (ℝ → ℝ) where
  carrier := {φ | AEStronglyMeasurable φ μ ∧ Integrable (fun τ => φ τ ^ 2) μ}
  add_mem' := by
    rintro φ ψ ⟨hφm, hφ⟩ ⟨hψm, hψ⟩
    refine ⟨hφm.add hψm, ?_⟩
    refine ((hφ.const_mul 2).add (hψ.const_mul 2)).mono' ((hφm.add hψm).pow 2) ?_
    refine Filter.Eventually.of_forall fun τ => ?_
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
    nlinarith [sq_nonneg (φ τ - ψ τ)]
  zero_mem' := ⟨aestronglyMeasurable_const, by simp⟩
  smul_mem' := by
    rintro c φ ⟨hφm, hφ⟩
    refine ⟨hφm.const_smul c, ?_⟩
    refine (hφ.const_mul (c ^ 2)).congr (Filter.Eventually.of_forall fun τ => ?_)
    simp only [Pi.smul_apply, smul_eq_mul]; ring

end Space

lemma cosTransform_heckeW {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (p : ℕ) (τ : ℝ) :
    cosTransform (heckeW p g) τ = 2 * Real.sqrt p * Real.cos (τ * Real.log p) * cosTransform g τ := by
  set L := Real.log p
  have hI : ∀ c : ℝ, Integrable (fun w => g w * Real.cos (τ * w + c)) := fun c =>
    (hg.smooth.continuous.mul (Real.continuous_cos.comp ((continuous_const.mul continuous_id).add continuous_const))).integrable_of_hasCompactSupport
      (RH.Thesis.CC.window_hasCompactSupport hg).mul_right
  unfold cosTransform heckeW
  have e1 : ∫ w, g (w + L) * Real.cos (τ * w) = ∫ u, g u * Real.cos (τ * u + (-(τ * L))) := by
    rw [← integral_add_right_eq_self (fun u => g u * Real.cos (τ * u + (-(τ * L)))) L]
    congr 1; ext w; congr 1 <;> ring_nf
  have e2 : ∫ w, g (w - L) * Real.cos (τ * w) = ∫ u, g u * Real.cos (τ * u + τ * L) := by
    rw [← integral_sub_right_eq_self (fun u => g u * Real.cos (τ * u + τ * L)) L]
    congr 1; ext w; congr 1 <;> ring_nf
  have hsplit : (fun w => Real.sqrt p * (g (w + L) + g (w - L)) * Real.cos (τ * w))
      = fun w => Real.sqrt p * (g (w + L) * Real.cos (τ * w) + g (w - L) * Real.cos (τ * w)) := by
    funext w; ring
  have hI1 : Integrable (fun w => g (w + L) * Real.cos (τ * w)) := by
    have := (hI (-(τ * L))).comp_add_right L
    refine this.congr (Filter.Eventually.of_forall fun w => ?_); simp only [Function.comp]; congr 1; ring_nf
  have hI2 : Integrable (fun w => g (w - L) * Real.cos (τ * w)) := by
    have := (hI (τ * L)).comp_sub_right L
    refine this.congr (Filter.Eventually.of_forall fun w => ?_); simp only [Function.comp]; congr 1; ring_nf
  rw [hsplit, integral_const_mul, integral_add hI1 hI2, e1, e2, ← integral_add (hI _) (hI _), ← integral_const_mul]
  rw [← integral_const_mul]
  congr 1; ext u
  rw [Real.cos_add, Real.cos_add, Real.cos_neg, Real.sin_neg]
  ring

/-- The level-`x` windows form a subspace. -/
def windowSub (x : ℝ) : Submodule ℝ (ℝ → ℝ) where
  carrier := {g | IsWindow x g}
  add_mem' := fun {f g} hf hg =>
    ⟨hf.smooth.add hg.smooth, fun w => by simp [hf.even w, hg.even w],
      fun w hw => by simp [hf.support w hw, hg.support w hw]⟩
  zero_mem' := ⟨contDiff_const, fun _ => rfl, fun _ _ => rfl⟩
  smul_mem' := fun c f hf =>
    ⟨contDiff_const.smul hf.smooth, fun w => by simp [hf.even w], fun w hw => by simp [hf.support w hw]⟩

lemma integrable_window_cos {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (τ : ℝ) :
    Integrable (fun w => g w * Real.cos (τ * w)) :=
  (hg.smooth.continuous.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport
    (RH.Thesis.CC.window_hasCompactSupport hg).mul_right

lemma cosTransform_add_win {x : ℝ} {f g : ℝ → ℝ} (hf : IsWindow x f) (hg : IsWindow x g) (τ : ℝ) :
    cosTransform (f + g) τ = cosTransform f τ + cosTransform g τ := by
  unfold cosTransform
  rw [← integral_add (integrable_window_cos hf τ) (integrable_window_cos hg τ)]
  congr 1; ext w; simp only [Pi.add_apply]; ring

lemma cosTransform_smul (c : ℝ) (f : ℝ → ℝ) (τ : ℝ) : cosTransform (c • f) τ = c * cosTransform f τ := by
  unfold cosTransform; rw [← integral_const_mul]; congr 1; ext w; simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma isWindow_mono {x y : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (hx : 0 < x) (hxy : x ≤ y) : IsWindow y g :=
  ⟨hg.smooth, hg.even, fun w hw => hg.support w (lt_of_le_of_lt (by
    have := Real.log_le_log hx hxy; linarith) hw)⟩

/-- **The natural compact square from one positive density read by every level.** -/
theorem naturalHodge_of_density (ρ : ℝ → ℝ) (hρ0 : ∀ τ, 0 < τ → 0 ≤ ρ τ)
    (hρm : AEStronglyMeasurable ρ (volume.restrict (Set.Ioi 0)))
    (hint : ∀ x, 1 < x → ∀ g, IsWindow x g → IntegrableOn (fun τ => cosTransform g τ ^ 2 * ρ τ) (Set.Ioi 0))
    (hW : ∀ x, 1 < x → ∀ g, IsWindow x g → poleMoment g = 0 →
      weilForm x g = (1 / Real.pi) * ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * ρ τ) :
    Nonempty NaturalHodgeRealisation := by
  classical
  set V := L2ρ ρ hρ0 hρm
  -- the pairing
  have hpair : ∀ φ ψ : V, IntegrableOn (fun τ => (φ : ℝ → ℝ) τ * (ψ : ℝ → ℝ) τ * ρ τ) (Set.Ioi 0) := by
    intro φ ψ
    have h1 := (φ + ψ).2.2; have h2 := φ.2.2; have h3 := ψ.2.2
    refine MeasureTheory.IntegrableOn.congr_fun (((h1.sub h2).sub h3).const_mul (1 / 2)) (fun τ _ => ?_) measurableSet_Ioi
    simp only [Submodule.coe_add, Pi.add_apply, Pi.sub_apply]; ring
  let P : V → V → ℝ := fun φ ψ => (1 / Real.pi) * ∫ τ in Set.Ioi (0:ℝ), (φ : ℝ → ℝ) τ * (ψ : ℝ → ℝ) τ * ρ τ
  have Padd : ∀ φ₁ φ₂ ψ : V, P (φ₁ + φ₂) ψ = P φ₁ ψ + P φ₂ ψ := by
    intro φ₁ φ₂ ψ; simp only [P]; rw [← mul_add, ← integral_add (hpair φ₁ ψ) (hpair φ₂ ψ)]
    congr 1; congr 1; ext τ; simp only [Submodule.coe_add, Pi.add_apply]; ring
  have Psmul : ∀ (c : ℝ) (φ ψ : V), P (c • φ) ψ = c * P φ ψ := by
    intro c φ ψ; simp only [P]
    rw [show (∫ τ in Set.Ioi (0:ℝ), ((c • φ : V) : ℝ → ℝ) τ * (ψ : ℝ → ℝ) τ * ρ τ)
        = c * ∫ τ in Set.Ioi (0:ℝ), (φ : ℝ → ℝ) τ * (ψ : ℝ → ℝ) τ * ρ τ by
        rw [← integral_const_mul]; congr 1; ext τ; simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]; ring]
    ring
  have Psymm : ∀ φ ψ : V, P φ ψ = P ψ φ := by
    intro φ ψ; simp only [P]; congr 1; congr 1; ext τ; ring
  have P0 : ∀ φ : V, P φ 0 = 0 := by intro φ; simp [P]
  -- the form
  let B : LinearMap.BilinForm ℝ (ℝ × V) :=
    LinearMap.mk₂ ℝ (fun u v => u.1 * v.1 - P u.2 v.2)
      (fun u u' v => by simp only [Prod.fst_add, Prod.snd_add, Padd]; ring)
      (fun c u v => by simp only [Prod.smul_fst, Prod.smul_snd, Psmul, smul_eq_mul]; ring)
      (fun u v v' => by simp only [Prod.fst_add, Prod.snd_add]; rw [Psymm, Padd, Psymm u.2 v.2, Psymm u.2 v'.2]; ring)
      (fun c u v => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; rw [Psymm, Psmul, Psymm]; ring)
  -- windows and the Fourier map
  let W : ℝ → Submodule ℝ (ℝ → ℝ) := fun x => if 1 < x then windowSub x else ⊥
  have hWmem : ∀ x, 1 < x → ∀ v : W x, IsWindow x (v : ℝ → ℝ) := by
    intro x hx v; have := v.2; simp only [W, if_pos hx] at this; exact this
  have hWbot : ∀ x, ¬ 1 < x → ∀ v : W x, (v : ℝ → ℝ) = 0 := by
    intro x hx v; have := v.2; simp only [W, if_neg hx, Submodule.mem_bot] at this; exact this
  have hfour : ∀ x (v : W x), cosTransform (v : ℝ → ℝ) ∈ V := by
    intro x v
    by_cases hx : 1 < x
    · exact ⟨(RH.ConnectWeil.cosTransform_continuous (hWmem x hx v)).aestronglyMeasurable,
        hint x hx _ (hWmem x hx v)⟩
    · rw [hWbot x hx v]
      have : cosTransform (0 : ℝ → ℝ) = 0 := by funext τ; simp [cosTransform]
      rw [this]; exact V.zero_mem
  have four_add : ∀ x (v v' : W x), cosTransform ((v + v' : W x) : ℝ → ℝ) = cosTransform v + cosTransform v' := by
    intro x v v'
    by_cases hx : 1 < x
    · funext τ; simp only [Submodule.coe_add, Pi.add_apply]; exact cosTransform_add_win (hWmem x hx v) (hWmem x hx v') τ
    · have e : ∀ u : W x, cosTransform (u : ℝ → ℝ) = 0 := fun u => by
        rw [hWbot x hx u]; funext τ; simp [cosTransform]
      rw [e, e, e, add_zero]
  let Fo : ∀ x, W x →ₗ[ℝ] V := fun x =>
    { toFun := fun v => ⟨cosTransform v, hfour x v⟩
      map_add' := fun v v' => by ext1; simp only [Submodule.coe_add]; exact four_add x v v'
      map_smul' := fun c v => by
        ext1; funext τ
        simp only [Submodule.coe_smul, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        exact cosTransform_smul c v τ }
  have hcompl : ∀ x, ∃ q : Submodule ℝ (ℝ → ℝ), IsCompl (W x) q := fun x => Submodule.exists_isCompl (W x)
  let proj : ∀ x, (ℝ → ℝ) →ₗ[ℝ] W x := fun x =>
    Submodule.projectionOnto (W x) (hcompl x).choose (hcompl x).choose_spec
  have hproj : ∀ x, 1 < x → ∀ g, IsWindow x g → ((proj x g : W x) : ℝ → ℝ) = g := by
    intro x hx g hg
    have hmem : g ∈ W x := by simp only [W, if_pos hx]; exact hg
    have := Submodule.projectionOnto_apply_left (hcompl x).choose_spec ⟨g, hmem⟩
    simp only [proj]; rw [this]
  let U : ∀ x, (ℝ → ℝ) →ₗ[ℝ] ℝ × V := fun x => LinearMap.inr ℝ ℝ V ∘ₗ Fo x ∘ₗ proj x
  have hU : ∀ x, 1 < x → ∀ g, IsWindow x g → ((U x g).2 : ℝ → ℝ) = cosTransform g ∧ (U x g).1 = 0 := by
    intro x hx g hg
    refine ⟨?_, rfl⟩
    show cosTransform ((proj x g : W x) : ℝ → ℝ) = cosTransform g
    rw [hproj x hx g hg]
  -- Hecke multiplier
  have hmul : ∀ p : ℕ, ∀ φ : V, (fun τ => 2 * Real.sqrt p * Real.cos (τ * Real.log p) * (φ : ℝ → ℝ) τ) ∈ V := by
    intro p φ
    obtain ⟨hφm, hφ⟩ := φ.2
    refine ⟨((continuous_const.mul (Real.continuous_cos.comp (continuous_id.mul continuous_const))).aestronglyMeasurable).mul
      hφm, ?_⟩
    refine (hφ.const_mul (4 * p)).mono' ?_ ?_
    · exact ((((continuous_const.mul (Real.continuous_cos.comp (continuous_id.mul continuous_const))).aestronglyMeasurable).mul
        hφm).pow 2).mul hρm
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
      have h0 := hρ0 τ hτ
      have hs : Real.sqrt p ^ 2 = p := Real.sq_sqrt (Nat.cast_nonneg p)
      have hc := Real.cos_sq_le_one (τ * Real.log p)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have : (2 * Real.sqrt p * Real.cos (τ * Real.log p) * (φ : ℝ → ℝ) τ) ^ 2 * ρ τ
          = 4 * p * (Real.cos (τ * Real.log p) ^ 2) * ((φ : ℝ → ℝ) τ ^ 2 * ρ τ) := by
        rw [show (2 * Real.sqrt p * Real.cos (τ * Real.log p) * (φ : ℝ → ℝ) τ) ^ 2
            = 4 * (Real.sqrt p ^ 2) * Real.cos (τ * Real.log p) ^ 2 * (φ : ℝ → ℝ) τ ^ 2 by ring, hs]; ring
      rw [this]
      have hb : 0 ≤ (φ : ℝ → ℝ) τ ^ 2 * ρ τ := by positivity
      have hp : (0:ℝ) ≤ 4 * p := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hc (mul_nonneg hp hb)]
  let Mp : ℕ → V →ₗ[ℝ] V := fun p =>
    { toFun := fun φ => ⟨_, hmul p φ⟩
      map_add' := fun φ ψ => by ext1; funext τ; simp only [Submodule.coe_add, Pi.add_apply]; ring
      map_smul' := fun c φ => by
        ext1; funext τ
        simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let T : ℕ → (ℝ × V) →ₗ[ℝ] ℝ × V := fun p => ((p : ℝ) + 1) • LinearMap.inl ℝ ℝ V ∘ₗ LinearMap.fst ℝ ℝ V
    + LinearMap.inr ℝ ℝ V ∘ₗ Mp p ∘ₗ LinearMap.snd ℝ ℝ V
  have hT : ∀ p (u : ℝ × V), (T p u).1 = ((p : ℝ) + 1) * u.1 ∧ T p u = (((p : ℝ) + 1) * u.1, Mp p u.2) := by
    intro p u; simp [T]
  have hUv : ∀ x, 1 < x → ∀ g, IsWindow x g → ∀ τ, ((U x g).2 : ℝ → ℝ) τ = cosTransform g τ :=
    fun x hx g hg τ => congrFun (hU x hx g hg).1 τ
  let NN : ℝ → Type := fun _ => ℝ × V
  let BB : ∀ x, LinearMap.BilinForm ℝ (NN x) := fun _ => B
  let HH : ∀ x, NN x := fun _ => ((1 : ℝ), (0 : V))
  let UU : ∀ x, (ℝ → ℝ) →ₗ[ℝ] NN x := fun x => U x
  let FF : ∀ x, NN x →ₗ[ℝ] NN x := fun x => LinearMap.id
  let TT : ∀ x, ℕ → NN x →ₗ[ℝ] NN x := fun x p => T p
  let II : ∀ x y, NN x →ₗ[ℝ] NN y := fun x y => LinearMap.id
  refine ⟨{ N := NN, B := BB, H := HH,
            U := UU,
            symm := ?_, pos := ?_, orth := ?_, weil_eq := ?_, hodge := ?_,
            nat := {
      F := FF,
      F_invol := ?_,
      F_isom := ?_,
      F_H := ?_,
      F_U := ?_,
      T := TT,
      T_selfAdj := ?_,
      T_F := ?_,
      T_H := ?_,
      T_U := ?_,
      ι := II,
      ι_id := ?_,
      ι_comp := ?_,
      ι_B := ?_,
      ι_H := ?_,
      ι_U := ?_,
      ι_F := ?_,
      ι_T := ?_ } }⟩
  · intro x _ a b; simp only [BB, HH, UU, TT, FF, II, B, LinearMap.mk₂_apply]; rw [Psymm]; ring
  · intro x _; simp only [BB, HH, UU, TT, FF, II, B, LinearMap.mk₂_apply]; rw [P0]; norm_num
  · intro x hx g hg _; simp only [BB, HH, UU, TT, FF, II, B, LinearMap.mk₂_apply]; rw [(hU x hx g hg).2, P0]; ring
  · intro x hx g hg hM
    simp only [BB, HH, UU, TT, FF, II, B, LinearMap.mk₂_apply]; rw [(hU x hx g hg).2]
    simp only [P, hUv x hx g hg]
    rw [hW x hx g hg hM]; ring_nf
  · intro x _ D hD
    simp only [BB, HH, UU, TT, FF, II, B, LinearMap.mk₂_apply] at hD ⊢
    rw [P0] at hD
    have h1 : D.1 = 0 := by simpa using hD
    rw [h1, zero_mul, zero_sub, neg_nonpos]
    simp only [P]
    refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun τ hτ => ?_)
    have := hρ0 τ hτ
    nlinarith [sq_nonneg ((D.2 : ℝ → ℝ) τ)]
  · intro x v; rfl
  · intro x _ a b; rfl
  · intro x _; rfl
  · intro x hx g hg _
    show U x (frickeW g) = U x g
    congr 1; funext w; exact hg.even w
  · intro x _ p _ a b
    simp only [BB, HH, UU, TT, FF, II, B, LinearMap.mk₂_apply, (hT p a).2, (hT p b).2]
    have : P (Mp p a.2) b.2 = P a.2 (Mp p b.2) := by
      simp only [P]; congr 1; congr 1; ext τ; simp only [Mp, LinearMap.coe_mk, AddHom.coe_mk]; ring
    rw [this]; ring
  · intro x p _ a; rfl
  · intro x _ p _
    simp only [TT, HH, UU]
    rw [(hT p _).2]
    show (((p : ℝ) + 1) * (1 : ℝ), Mp p (0 : V)) = ((p : ℝ) + 1) • ((1 : ℝ), (0 : V))
    rw [Prod.smul_mk, smul_eq_mul, smul_zero, map_zero]
  · intro x hx p _ g hg _ hhg
    simp only [TT, HH, UU]
    rw [(hT p _).2]
    ext τ
    · simp [(hU x hx _ hhg).2, (hU x hx g hg).2]
    · simp only [Mp, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hUv x hx _ hhg, hUv x hx g hg, cosTransform_heckeW hg]
  · intro x v; rfl
  · intro x y z _ _ _ v; rfl
  · intro x y _ _ a b; rfl
  · intro x y _ _; rfl
  · intro x y hx hxy g hg _
    show U x g = U y g
    have hy : 1 < y := lt_of_lt_of_le hx hxy
    have hgy : IsWindow y g := isWindow_mono hg (by linarith) hxy
    ext τ
    · rw [(hU x hx g hg).2, (hU y hy g hgy).2]
    · rw [hUv x hx g hg, hUv y hy g hgy]
  · intro x y _ _ v; rfl
  · intro x y _ _ p _ v; rfl

/-- **RH from one positive density read by every level, through the natural compact square.** -/
theorem riemannHypothesis_of_density (ρ : ℝ → ℝ) (hρ0 : ∀ τ, 0 < τ → 0 ≤ ρ τ)
    (hρm : AEStronglyMeasurable ρ (volume.restrict (Set.Ioi 0)))
    (hint : ∀ x, 1 < x → ∀ g, IsWindow x g → IntegrableOn (fun τ => cosTransform g τ ^ 2 * ρ τ) (Set.Ioi 0))
    (hW : ∀ x, 1 < x → ∀ g, IsWindow x g → poleMoment g = 0 →
      weilForm x g = (1 / Real.pi) * ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * ρ τ) :
    _root_.RiemannHypothesis :=
  RH.NaturalHodge.rh_of_natural (naturalHodge_of_density ρ hρ0 hρm hint hW).some

/-- **The natural compact square from one positive measure read by every level** (the zeros' spectral measure under RH). -/
theorem naturalHodge_of_measure (μ : Measure ℝ)
    (hint : ∀ x, 1 < x → ∀ g, IsWindow x g → Integrable (fun τ => cosTransform g τ ^ 2) μ)
    (hW : ∀ x, 1 < x → ∀ g, IsWindow x g → poleMoment g = 0 →
      weilForm x g = (1 / Real.pi) * ∫ τ, cosTransform g τ ^ 2 ∂μ) :
    Nonempty NaturalHodgeRealisation := by
  classical
  set V := L2μ μ
  -- the pairing
  have hpair : ∀ φ ψ : V, Integrable (fun τ => (φ : ℝ → ℝ) τ * (ψ : ℝ → ℝ) τ) μ := by
    intro φ ψ
    have h1 := (φ + ψ).2.2; have h2 := φ.2.2; have h3 := ψ.2.2
    refine (((h1.sub h2).sub h3).const_mul (1 / 2)).congr (Filter.Eventually.of_forall fun τ => ?_)
    simp only [Submodule.coe_add, Pi.add_apply, Pi.sub_apply]; ring
  let P : V → V → ℝ := fun φ ψ => (1 / Real.pi) * ∫ τ, (φ : ℝ → ℝ) τ * (ψ : ℝ → ℝ) τ ∂μ
  have Padd : ∀ φ₁ φ₂ ψ : V, P (φ₁ + φ₂) ψ = P φ₁ ψ + P φ₂ ψ := by
    intro φ₁ φ₂ ψ; simp only [P]; rw [← mul_add, ← integral_add (hpair φ₁ ψ) (hpair φ₂ ψ)]
    congr 1; congr 1; ext τ; simp only [Submodule.coe_add, Pi.add_apply]; ring
  have Psmul : ∀ (c : ℝ) (φ ψ : V), P (c • φ) ψ = c * P φ ψ := by
    intro c φ ψ; simp only [P]
    rw [show (∫ τ, ((c • φ : V) : ℝ → ℝ) τ * (ψ : ℝ → ℝ) τ ∂μ)
        = c * ∫ τ, (φ : ℝ → ℝ) τ * (ψ : ℝ → ℝ) τ ∂μ by
        rw [← integral_const_mul]; congr 1; ext τ; simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]; ring]
    ring
  have Psymm : ∀ φ ψ : V, P φ ψ = P ψ φ := by
    intro φ ψ; simp only [P]; congr 1; congr 1; ext τ; ring
  have P0 : ∀ φ : V, P φ 0 = 0 := by intro φ; simp [P]
  -- the form
  let B : LinearMap.BilinForm ℝ (ℝ × V) :=
    LinearMap.mk₂ ℝ (fun u v => u.1 * v.1 - P u.2 v.2)
      (fun u u' v => by simp only [Prod.fst_add, Prod.snd_add, Padd]; ring)
      (fun c u v => by simp only [Prod.smul_fst, Prod.smul_snd, Psmul, smul_eq_mul]; ring)
      (fun u v v' => by simp only [Prod.fst_add, Prod.snd_add]; rw [Psymm, Padd, Psymm u.2 v.2, Psymm u.2 v'.2]; ring)
      (fun c u v => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; rw [Psymm, Psmul, Psymm]; ring)
  -- windows and the Fourier map
  let W : ℝ → Submodule ℝ (ℝ → ℝ) := fun x => if 1 < x then windowSub x else ⊥
  have hWmem : ∀ x, 1 < x → ∀ v : W x, IsWindow x (v : ℝ → ℝ) := by
    intro x hx v; have := v.2; simp only [W, if_pos hx] at this; exact this
  have hWbot : ∀ x, ¬ 1 < x → ∀ v : W x, (v : ℝ → ℝ) = 0 := by
    intro x hx v; have := v.2; simp only [W, if_neg hx, Submodule.mem_bot] at this; exact this
  have hfour : ∀ x (v : W x), cosTransform (v : ℝ → ℝ) ∈ V := by
    intro x v
    by_cases hx : 1 < x
    · exact ⟨(RH.ConnectWeil.cosTransform_continuous (hWmem x hx v)).aestronglyMeasurable,
        hint x hx _ (hWmem x hx v)⟩
    · rw [hWbot x hx v]
      have : cosTransform (0 : ℝ → ℝ) = 0 := by funext τ; simp [cosTransform]
      rw [this]; exact V.zero_mem
  have four_add : ∀ x (v v' : W x), cosTransform ((v + v' : W x) : ℝ → ℝ) = cosTransform v + cosTransform v' := by
    intro x v v'
    by_cases hx : 1 < x
    · funext τ; simp only [Submodule.coe_add, Pi.add_apply]; exact cosTransform_add_win (hWmem x hx v) (hWmem x hx v') τ
    · have e : ∀ u : W x, cosTransform (u : ℝ → ℝ) = 0 := fun u => by
        rw [hWbot x hx u]; funext τ; simp [cosTransform]
      rw [e, e, e, add_zero]
  let Fo : ∀ x, W x →ₗ[ℝ] V := fun x =>
    { toFun := fun v => ⟨cosTransform v, hfour x v⟩
      map_add' := fun v v' => by ext1; simp only [Submodule.coe_add]; exact four_add x v v'
      map_smul' := fun c v => by
        ext1; funext τ
        simp only [Submodule.coe_smul, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        exact cosTransform_smul c v τ }
  have hcompl : ∀ x, ∃ q : Submodule ℝ (ℝ → ℝ), IsCompl (W x) q := fun x => Submodule.exists_isCompl (W x)
  let proj : ∀ x, (ℝ → ℝ) →ₗ[ℝ] W x := fun x =>
    Submodule.projectionOnto (W x) (hcompl x).choose (hcompl x).choose_spec
  have hproj : ∀ x, 1 < x → ∀ g, IsWindow x g → ((proj x g : W x) : ℝ → ℝ) = g := by
    intro x hx g hg
    have hmem : g ∈ W x := by simp only [W, if_pos hx]; exact hg
    have := Submodule.projectionOnto_apply_left (hcompl x).choose_spec ⟨g, hmem⟩
    simp only [proj]; rw [this]
  let U : ∀ x, (ℝ → ℝ) →ₗ[ℝ] ℝ × V := fun x => LinearMap.inr ℝ ℝ V ∘ₗ Fo x ∘ₗ proj x
  have hU : ∀ x, 1 < x → ∀ g, IsWindow x g → ((U x g).2 : ℝ → ℝ) = cosTransform g ∧ (U x g).1 = 0 := by
    intro x hx g hg
    refine ⟨?_, rfl⟩
    show cosTransform ((proj x g : W x) : ℝ → ℝ) = cosTransform g
    rw [hproj x hx g hg]
  -- Hecke multiplier
  have hmul : ∀ p : ℕ, ∀ φ : V, (fun τ => 2 * Real.sqrt p * Real.cos (τ * Real.log p) * (φ : ℝ → ℝ) τ) ∈ V := by
    intro p φ
    obtain ⟨hφm, hφ⟩ := φ.2
    have hcm : AEStronglyMeasurable (fun τ : ℝ => 2 * Real.sqrt p * Real.cos (τ * Real.log p)) μ :=
      (continuous_const.mul (Real.continuous_cos.comp (continuous_id.mul continuous_const))).aestronglyMeasurable
    refine ⟨hcm.mul hφm, (hφ.const_mul (4 * p)).mono' ((hcm.mul hφm).pow 2) (Filter.Eventually.of_forall fun τ => ?_)⟩
    have hs : Real.sqrt p ^ 2 = p := Real.sq_sqrt (Nat.cast_nonneg p)
    have hc := Real.cos_sq_le_one (τ * Real.log p)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have : (2 * Real.sqrt p * Real.cos (τ * Real.log p) * (φ : ℝ → ℝ) τ) ^ 2
        = 4 * p * (Real.cos (τ * Real.log p) ^ 2) * ((φ : ℝ → ℝ) τ ^ 2) := by
      rw [show (2 * Real.sqrt p * Real.cos (τ * Real.log p) * (φ : ℝ → ℝ) τ) ^ 2
          = 4 * (Real.sqrt p ^ 2) * Real.cos (τ * Real.log p) ^ 2 * (φ : ℝ → ℝ) τ ^ 2 by ring, hs]
    rw [this]
    have hb : 0 ≤ (φ : ℝ → ℝ) τ ^ 2 := by positivity
    have hp : (0:ℝ) ≤ 4 * p := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hc (mul_nonneg hp hb)]
  let Mp : ℕ → V →ₗ[ℝ] V := fun p =>
    { toFun := fun φ => ⟨_, hmul p φ⟩
      map_add' := fun φ ψ => by ext1; funext τ; simp only [Submodule.coe_add, Pi.add_apply]; ring
      map_smul' := fun c φ => by
        ext1; funext τ
        simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let T : ℕ → (ℝ × V) →ₗ[ℝ] ℝ × V := fun p => ((p : ℝ) + 1) • LinearMap.inl ℝ ℝ V ∘ₗ LinearMap.fst ℝ ℝ V
    + LinearMap.inr ℝ ℝ V ∘ₗ Mp p ∘ₗ LinearMap.snd ℝ ℝ V
  have hT : ∀ p (u : ℝ × V), (T p u).1 = ((p : ℝ) + 1) * u.1 ∧ T p u = (((p : ℝ) + 1) * u.1, Mp p u.2) := by
    intro p u; simp [T]
  have hUv : ∀ x, 1 < x → ∀ g, IsWindow x g → ∀ τ, ((U x g).2 : ℝ → ℝ) τ = cosTransform g τ :=
    fun x hx g hg τ => congrFun (hU x hx g hg).1 τ
  let NN : ℝ → Type := fun _ => ℝ × V
  let BB : ∀ x, LinearMap.BilinForm ℝ (NN x) := fun _ => B
  let HH : ∀ x, NN x := fun _ => ((1 : ℝ), (0 : V))
  let UU : ∀ x, (ℝ → ℝ) →ₗ[ℝ] NN x := fun x => U x
  let FF : ∀ x, NN x →ₗ[ℝ] NN x := fun x => LinearMap.id
  let TT : ∀ x, ℕ → NN x →ₗ[ℝ] NN x := fun x p => T p
  let II : ∀ x y, NN x →ₗ[ℝ] NN y := fun x y => LinearMap.id
  refine ⟨{ N := NN, B := BB, H := HH,
            U := UU,
            symm := ?_, pos := ?_, orth := ?_, weil_eq := ?_, hodge := ?_,
            nat := {
      F := FF,
      F_invol := ?_,
      F_isom := ?_,
      F_H := ?_,
      F_U := ?_,
      T := TT,
      T_selfAdj := ?_,
      T_F := ?_,
      T_H := ?_,
      T_U := ?_,
      ι := II,
      ι_id := ?_,
      ι_comp := ?_,
      ι_B := ?_,
      ι_H := ?_,
      ι_U := ?_,
      ι_F := ?_,
      ι_T := ?_ } }⟩
  · intro x _ a b; simp only [BB, HH, UU, TT, FF, II, B, LinearMap.mk₂_apply]; rw [Psymm]; ring
  · intro x _; simp only [BB, HH, UU, TT, FF, II, B, LinearMap.mk₂_apply]; rw [P0]; norm_num
  · intro x hx g hg _; simp only [BB, HH, UU, TT, FF, II, B, LinearMap.mk₂_apply]; rw [(hU x hx g hg).2, P0]; ring
  · intro x hx g hg hM
    simp only [BB, HH, UU, TT, FF, II, B, LinearMap.mk₂_apply]; rw [(hU x hx g hg).2]
    simp only [P, hUv x hx g hg]
    rw [hW x hx g hg hM]; ring_nf
  · intro x _ D hD
    simp only [BB, HH, UU, TT, FF, II, B, LinearMap.mk₂_apply] at hD ⊢
    rw [P0] at hD
    have h1 : D.1 = 0 := by simpa using hD
    rw [h1, zero_mul, zero_sub, neg_nonpos]
    simp only [P]
    exact mul_nonneg (by positivity) (integral_nonneg fun τ => mul_self_nonneg _)
  · intro x v; rfl
  · intro x _ a b; rfl
  · intro x _; rfl
  · intro x hx g hg _
    show U x (frickeW g) = U x g
    congr 1; funext w; exact hg.even w
  · intro x _ p _ a b
    simp only [BB, HH, UU, TT, FF, II, B, LinearMap.mk₂_apply, (hT p a).2, (hT p b).2]
    have : P (Mp p a.2) b.2 = P a.2 (Mp p b.2) := by
      simp only [P]; congr 1; congr 1; ext τ; simp only [Mp, LinearMap.coe_mk, AddHom.coe_mk]; ring
    rw [this]; ring
  · intro x p _ a; rfl
  · intro x _ p _
    simp only [TT, HH, UU]
    rw [(hT p _).2]
    show (((p : ℝ) + 1) * (1 : ℝ), Mp p (0 : V)) = ((p : ℝ) + 1) • ((1 : ℝ), (0 : V))
    rw [Prod.smul_mk, smul_eq_mul, smul_zero, map_zero]
  · intro x hx p _ g hg _ hhg
    simp only [TT, HH, UU]
    rw [(hT p _).2]
    ext τ
    · simp [(hU x hx _ hhg).2, (hU x hx g hg).2]
    · simp only [Mp, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hUv x hx _ hhg, hUv x hx g hg, cosTransform_heckeW hg]
  · intro x v; rfl
  · intro x y z _ _ _ v; rfl
  · intro x y _ _ a b; rfl
  · intro x y _ _; rfl
  · intro x y hx hxy g hg _
    show U x g = U y g
    have hy : 1 < y := lt_of_lt_of_le hx hxy
    have hgy : IsWindow y g := isWindow_mono hg (by linarith) hxy
    ext τ
    · rw [(hU x hx g hg).2, (hU y hy g hgy).2]
    · rw [hUv x hx g hg, hUv y hy g hgy]
  · intro x y _ _ v; rfl
  · intro x y _ _ p _ v; rfl

theorem riemannHypothesis_of_measure (μ : Measure ℝ)
    (hint : ∀ x, 1 < x → ∀ g, IsWindow x g → Integrable (fun τ => cosTransform g τ ^ 2) μ)
    (hW : ∀ x, 1 < x → ∀ g, IsWindow x g → poleMoment g = 0 →
      weilForm x g = (1 / Real.pi) * ∫ τ, cosTransform g τ ^ 2 ∂μ) :
    _root_.RiemannHypothesis :=
  RH.NaturalHodge.rh_of_natural (naturalHodge_of_measure μ hint hW).some

end RH.Plans.Hammer.NaturalOfMeasure


/-! ## The explicit-formula bridge (appended; the private explicit formula above is used in this file) -/

namespace RH.EFBridge

open RH.Thesis RH.Thesis.Xi RH.Thesis.ExplicitFormulaWindows MeasureTheory

/-- One zero's weight in the boundary measure `μ₀ = π Σ_{ρ on the line} m_ρ δ_γ`. -/
noncomputable def wt (u : XiZeros) : ℝ := if u.val.re = 1 / 2 then Real.pi * xiDivisor u.val else 0

lemma wt_nonneg (u : XiZeros) : 0 ≤ wt u := by
  unfold wt; split_ifs
  · exact mul_nonneg Real.pi_pos.le (xiDivisor_nonneg u.val)
  · exact le_rfl

/-- The **boundary measure** of `Re ξ′/ξ` at `Re s = ½`. -/
noncomputable def boundaryMeasure : Measure ℝ :=
  Measure.sum fun u : XiZeros => ENNReal.ofReal (wt u) • Measure.dirac u.val.im

theorem integrable_boundaryMeasure {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    Integrable (fun τ => cosTransform g τ ^ 2) boundaryMeasure := by
  obtain ⟨C, hC, hdec⟩ := RH.ConnectWeil.cosTransform_decay hg
  have hcont : Continuous fun τ => cosTransform g τ ^ 2 := (RH.ConnectWeil.cosTransform_continuous hg).pow 2
  set K := 4 * Real.pi ^ 2 * C ^ 2
  have hpt : ∀ u : XiZeros, wt u * cosTransform g u.val.im ^ 2 ≤
      K * Real.pi * ((xiDivisor u.val : ℝ) / ‖u.val‖ ^ 2) := by
    intro u
    unfold wt
    split_ifs with hβ
    · have hm := xiDivisor_nonneg u.val
      set γ := u.val.im
      have hn : ‖u.val‖ ^ 2 = 1 / 4 + γ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hβ]; ring
      have hp := Real.pi_pos
      have hD : 0 < 1 + γ ^ 2 / (4 * Real.pi ^ 2) := by positivity
      have h1 : |cosTransform g γ| ≤ C / (1 + γ ^ 2 / (4 * Real.pi ^ 2)) := by
        rw [le_div_iff₀ hD]; exact hdec γ
      have h2 : cosTransform g γ ^ 2 ≤ K / (1 / 4 + γ ^ 2) := by
        have hsq : cosTransform g γ ^ 2 ≤ (C / (1 + γ ^ 2 / (4 * Real.pi ^ 2))) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        refine hsq.trans ?_
        rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        have hD1 : 1 ≤ 1 + γ ^ 2 / (4 * Real.pi ^ 2) := by
          have : 0 ≤ γ ^ 2 / (4 * Real.pi ^ 2) := by positivity
          linarith
        have hkey : 1 / 4 + γ ^ 2 ≤ 4 * Real.pi ^ 2 * (1 + γ ^ 2 / (4 * Real.pi ^ 2)) := by
          have hpi : 1 ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
          rw [mul_add, mul_div_cancel₀ _ (by positivity)]; linarith
        have hsq' : (1 + γ ^ 2 / (4 * Real.pi ^ 2)) ≤ (1 + γ ^ 2 / (4 * Real.pi ^ 2)) ^ 2 := by nlinarith
        simp only [K]
        nlinarith [sq_nonneg C, mul_le_mul_of_nonneg_left hsq' (by positivity : (0:ℝ) ≤ 4 * Real.pi ^ 2 * C ^ 2)]
      rw [hn]
      calc Real.pi * (xiDivisor u.val : ℝ) * cosTransform g γ ^ 2
          ≤ Real.pi * (xiDivisor u.val : ℝ) * (K / (1 / 4 + γ ^ 2)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = K * Real.pi * ((xiDivisor u.val : ℝ) / (1 / 4 + γ ^ 2)) := by ring
    · simp only [zero_mul]
      have := xiDivisor_nonneg u.val
      have : 0 < ‖u.val‖ ^ 2 := by have := xiZero_ne_zero u; positivity
      positivity
  have hsum : Summable fun u : XiZeros => wt u * cosTransform g u.val.im ^ 2 :=
    Summable.of_nonneg_of_le (fun u => mul_nonneg (wt_nonneg u) (sq_nonneg _)) hpt
      (xiZeros_summable_divisor_inv_sq.mul_left (K * Real.pi))
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral boundaryMeasure
  rw [lintegral_sum_measure]
  have : ∀ u : XiZeros, ∫⁻ τ, ‖cosTransform g τ ^ 2‖ₑ ∂(ENNReal.ofReal (wt u) • Measure.dirac u.val.im) =
      ENNReal.ofReal (wt u * cosTransform g u.val.im ^ 2) := fun u => by
    rw [lintegral_smul_measure, lintegral_dirac' _ (hcont.measurable.enorm), smul_eq_mul,
      Real.enorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _), ← ENNReal.ofReal_mul (wt_nonneg u)]
  simp_rw [this]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun u => mul_nonneg (wt_nonneg u) (sq_nonneg _)) hsum]
  exact ENNReal.ofReal_lt_top

theorem integral_boundaryMeasure {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    ∫ τ, cosTransform g τ ^ 2 ∂boundaryMeasure = ∑' u : XiZeros, wt u * cosTransform g u.val.im ^ 2 := by
  unfold boundaryMeasure
  rw [integral_sum_measure (integrable_boundaryMeasure hg)]
  refine tsum_congr fun u => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (wt_nonneg u), smul_eq_mul]

/-- On the critical line a zero's transform is the square of the window's cosine transform. -/
theorem zeroTransform_re_onLine {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    (zeroTransform g ρ).re = cosTransform g ρ.im ^ 2 := by
  have hρ' : ρ = 1 / 2 + (ρ.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hρ]
  rw [zeroTransform_sq x g hg, hρ', mellinWindow_critical x g hg]
  simp only [Complex.add_im, Complex.div_ofNat_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, Complex.ofReal_im, Complex.I_re]
  norm_cast
  simp

/-- The off-line part of the explicit formula: `Σ_{ρ off the line} m_ρ Re ĝ(ρ)²`. -/
noncomputable def offLineSum (g : ℝ → ℝ) : ℝ :=
  ∑' u : XiZeros, if u.val.re = 1 / 2 then 0 else (xiDivisor u.val : ℝ) * (zeroTransform g u.val).re

/-- **The explicit formula, split**: for every window, `W_x(g) = Σ_{on-line} m_ρ ĝ(γ)² + Σ_{off-line} m_ρ Re ĝ(ρ)²`. -/
theorem weilForm_eq_onLine_add_offLine {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) :
    weilForm x g = (∑' u : XiZeros, (if u.val.re = 1 / 2 then (xiDivisor u.val : ℝ) else 0) *
      cosTransform g u.val.im ^ 2) + offLineSum g := by
  obtain ⟨hsum, heq⟩ := RH.Thesis.Assembly.explicit_formula_windows_weighted x hx g hg
  set f := fun ρ : XiZeros => (xiDivisor ρ.val : ℝ) * (zeroTransform g ρ.val).re
  set A := fun u : XiZeros => if u.val.re = 1 / 2 then f u else 0
  set B := fun u : XiZeros => if u.val.re = 1 / 2 then 0 else f u
  have hA : Summable A := Summable.of_norm_bounded hsum.abs fun u => by
    simp only [A, Real.norm_eq_abs]; split_ifs
    · exact le_rfl
    · simp
  have hB : Summable B := Summable.of_norm_bounded hsum.abs fun u => by
    simp only [B, Real.norm_eq_abs]; split_ifs
    · simp
    · exact le_rfl
  have hsplit : (∑' u, f u) = (∑' u, A u) + ∑' u, B u := by
    rw [← hA.tsum_add hB]; refine tsum_congr fun u => ?_; simp only [A, B]; split_ifs <;> simp
  rw [heq, hsplit]
  congr 1
  refine tsum_congr fun u => ?_
  simp only [A, f]
  split_ifs with hβ
  · rw [zeroTransform_re_onLine hg hβ]
  · simp

/-- **RH ⟸ the off-line part of the explicit formula vanishes** on every photon-free window. The on-line part
is `(1/π)∫ĝ² dμ₀` for the boundary measure `μ₀`; fed to `naturalHodge_of_measure`, `rh_of_natural` closes. -/
theorem riemannHypothesis_of_offLine_zero
    (hoff : ∀ x, 1 < x → ∀ g, IsWindow x g → poleMoment g = 0 → offLineSum g = 0) :
    _root_.RiemannHypothesis := by
  refine RH.Plans.Hammer.NaturalOfMeasure.riemannHypothesis_of_measure boundaryMeasure
    (fun x _ g hg => integrable_boundaryMeasure hg) (fun x hx g hg hM => ?_)
  rw [integral_boundaryMeasure hg, weilForm_eq_onLine_add_offLine hx hg, hoff x hx g hg hM, add_zero,
    ← tsum_mul_left]
  refine tsum_congr fun u => ?_
  unfold wt; split_ifs
  · field_simp
  · simp

/-- **Conversely**, under RH there is no off-line zero, so the off-line part vanishes. -/
theorem offLine_zero_of_rh (hRH : _root_.RiemannHypothesis) (g : ℝ → ℝ) : offLineSum g = 0 := by
  unfold offLineSum
  refine (tsum_congr fun u => ?_).trans tsum_zero
  have hz := (xi_zero_iff u.val).mp u.2
  obtain ⟨hζ, h0, h1⟩ := hz
  have : u.val.re = 1 / 2 := by
    refine hRH u.val hζ ?_ ?_
    · rintro ⟨n, hn⟩
      have : (u.val).re = -2 * ((n : ℝ) + 1) := by rw [hn]; simp
      nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    · rintro h; rw [h] at h1; norm_num at h1
  simp [this]

/-- **RH ⟺ the explicit formula has no off-line part** on photon-free windows. -/
theorem riemannHypothesis_iff_offLine_zero :
    _root_.RiemannHypothesis ↔
      ∀ x, 1 < x → ∀ g, IsWindow x g → poleMoment g = 0 → offLineSum g = 0 :=
  ⟨fun h _ _ g _ _ => offLine_zero_of_rh h g, riemannHypothesis_of_offLine_zero⟩


end RH.EFBridge

/-! ## How an off-line zero pays: the quartet in real form, and the deficit bound -/

namespace RH.EFBridge

open RH.Thesis RH.Thesis.Xi RH.Thesis.ExplicitFormulaWindows MeasureTheory

lemma window_integrable_mul {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) {h : ℝ → ℝ} (hh : Continuous h) :
    Integrable (fun t => g t * h t) := by
  have hc : HasCompactSupport g := RH.Thesis.CC.window_hasCompactSupport hg
  exact (hg.smooth.continuous.mul hh).integrable_of_hasCompactSupport (hc.mul_right)

lemma integral_odd_zero {f : ℝ → ℝ} (hf : ∀ t, f (-t) = -f t) : ∫ t, f t = 0 := by
  have h := MeasureTheory.integral_neg_eq_self f volume
  simp only [hf, MeasureTheory.integral_neg] at h
  linarith

/-- **Lemma 1, the real part**: for a window, `Re ĝ(ρ) = ∫ g(t) cosh(δt) cos(γt) dt`, `δ = β − ½`, `γ = Im ρ`. -/
theorem mellinWindow_re {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (ρ : ℂ) :
    (mellinWindow g ρ).re = ∫ t, g t * (Real.cosh ((ρ.re - 1 / 2) * t) * Real.cos (ρ.im * t)) := by
  set δ := ρ.re - 1 / 2
  set γ := ρ.im
  have hC : Continuous fun t : ℝ => Complex.exp ((ρ - 1 / 2) * t) := by fun_prop
  have hint : Integrable (fun t : ℝ => (g t : ℂ) * Complex.exp ((ρ - 1 / 2) * t)) := by
    have hc : HasCompactSupport g := RH.Thesis.CC.window_hasCompactSupport hg
    exact ((Complex.continuous_ofReal.comp hg.smooth.continuous).mul hC).integrable_of_hasCompactSupport
      ((hc.comp_left Complex.ofReal_zero).mul_right)
  have hpt : ∀ t : ℝ, ((g t : ℂ) * Complex.exp ((ρ - 1 / 2) * t)).re =
      g t * (Real.cosh (δ * t) * Real.cos (γ * t)) + g t * (Real.sinh (δ * t) * Real.cos (γ * t)) := by
    intro t
    rw [Complex.re_ofReal_mul, Complex.exp_re]
    have hre : ((ρ - 1 / 2) * (t : ℂ)).re = δ * t := by simp [δ]
    have him : ((ρ - 1 / 2) * (t : ℂ)).im = γ * t := by simp [γ]
    rw [hre, him, ← Real.cosh_add_sinh]; ring
  unfold mellinWindow
  rw [← (show ∫ t, ((g t : ℂ) * Complex.exp ((ρ - 1 / 2) * t)).re =
      (∫ t, (g t : ℂ) * Complex.exp ((ρ - 1 / 2) * t)).re from integral_re hint)]
  simp_rw [hpt]
  rw [integral_add (window_integrable_mul hg (by fun_prop)) (window_integrable_mul hg (by fun_prop))]
  have hodd : ∫ t, g t * (Real.sinh (δ * t) * Real.cos (γ * t)) = 0 :=
    integral_odd_zero fun t => by
      rw [hg.even, mul_neg, Real.sinh_neg, mul_neg, Real.cos_neg, neg_mul, mul_neg]
  rw [hodd, add_zero]

/-- **Lemma 1, the imaginary part**: `Im ĝ(ρ) = ∫ g(t) sinh(δt) sin(γt) dt`. -/
theorem mellinWindow_im {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (ρ : ℂ) :
    (mellinWindow g ρ).im = ∫ t, g t * (Real.sinh ((ρ.re - 1 / 2) * t) * Real.sin (ρ.im * t)) := by
  set δ := ρ.re - 1 / 2
  set γ := ρ.im
  have hC : Continuous fun t : ℝ => Complex.exp ((ρ - 1 / 2) * t) := by fun_prop
  have hint : Integrable (fun t : ℝ => (g t : ℂ) * Complex.exp ((ρ - 1 / 2) * t)) := by
    have hc : HasCompactSupport g := RH.Thesis.CC.window_hasCompactSupport hg
    exact ((Complex.continuous_ofReal.comp hg.smooth.continuous).mul hC).integrable_of_hasCompactSupport
      ((hc.comp_left Complex.ofReal_zero).mul_right)
  have hpt : ∀ t : ℝ, ((g t : ℂ) * Complex.exp ((ρ - 1 / 2) * t)).im =
      g t * (Real.cosh (δ * t) * Real.sin (γ * t)) + g t * (Real.sinh (δ * t) * Real.sin (γ * t)) := by
    intro t
    rw [Complex.im_ofReal_mul, Complex.exp_im]
    have hre : ((ρ - 1 / 2) * (t : ℂ)).re = δ * t := by simp [δ]
    have him : ((ρ - 1 / 2) * (t : ℂ)).im = γ * t := by simp [γ]
    rw [hre, him, ← Real.cosh_add_sinh]; ring
  unfold mellinWindow
  rw [← (show ∫ t, ((g t : ℂ) * Complex.exp ((ρ - 1 / 2) * t)).im =
      (∫ t, (g t : ℂ) * Complex.exp ((ρ - 1 / 2) * t)).im from integral_im hint)]
  simp_rw [hpt]
  rw [integral_add (window_integrable_mul hg (by fun_prop)) (window_integrable_mul hg (by fun_prop))]
  have hodd : ∫ t, g t * (Real.cosh (δ * t) * Real.sin (γ * t)) = 0 :=
    integral_odd_zero fun t => by
      rw [hg.even, mul_neg, Real.cosh_neg, mul_neg, Real.sin_neg, mul_neg, mul_neg]
  rw [hodd, zero_add]

/-- The two real integrals of a zero: `A = ∫ g cosh(δt) cos(γt)`, `B = ∫ g sinh(δt) sin(γt)`. -/
noncomputable def coshPart (g : ℝ → ℝ) (ρ : ℂ) : ℝ :=
  ∫ t, g t * (Real.cosh ((ρ.re - 1 / 2) * t) * Real.cos (ρ.im * t))
noncomputable def sinhPart (g : ℝ → ℝ) (ρ : ℂ) : ℝ :=
  ∫ t, g t * (Real.sinh ((ρ.re - 1 / 2) * t) * Real.sin (ρ.im * t))

/-- **Each zero pays `A² − B²`**: `Re ĝ(ρ)² = A(ρ)² − B(ρ)²`. On the line `B = 0` and the payment is `ĝ(γ)² ≥ 0`;
off the line `B` carries `sinh(δt)` and can make the payment negative. -/
theorem zeroTransform_re_eq {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (ρ : ℂ) :
    (zeroTransform g ρ).re = coshPart g ρ ^ 2 - sinhPart g ρ ^ 2 := by
  rw [zeroTransform_sq x g hg, coshPart, sinhPart, ← mellinWindow_re hg, ← mellinWindow_im hg]
  simp [sq, Complex.mul_re]

/-- **The off-line part in real form**: `offLineSum g = Σ_{ρ off the line} m_ρ (A(ρ)² − B(ρ)²)`. -/
theorem offLineSum_eq {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    offLineSum g = ∑' u : XiZeros, if u.val.re = 1 / 2 then 0 else
      (xiDivisor u.val : ℝ) * (coshPart g u.val ^ 2 - sinhPart g u.val ^ 2) := by
  unfold offLineSum
  refine tsum_congr fun u => ?_
  split_ifs
  · rfl
  · rw [zeroTransform_re_eq hg]

/-- **Lemma 2, the deficit bound**: for a window of level `x` (support `|t| ≤ a = (log x)/2`),
`|B(ρ)| ≤ sinh(|δ| a) ∫|g|`. A zero at distance `δ` from the line can only draw `sinh(|δ| a)` from a window of
half-width `a`: it hides from windows with `a ≪ 1/|δ|`. -/
theorem abs_sinhPart_le {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (ρ : ℂ) :
    |sinhPart g ρ| ≤ Real.sinh (|ρ.re - 1 / 2| * (Real.log x / 2)) * ∫ t, |g t| := by
  set a := Real.log x / 2
  set δ := ρ.re - 1 / 2
  unfold sinhPart
  have hgi : Integrable fun t => |g t| := by
    have := window_integrable_mul hg (h := fun _ => (1 : ℝ)) continuous_const
    simpa using this.abs
  refine (abs_integral_le_integral_abs).trans ?_
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => abs_nonneg _) (hgi.const_mul _)
    (Filter.Eventually.of_forall fun t => ?_)
  show |g t * (Real.sinh (δ * t) * Real.sin (ρ.im * t))| ≤ Real.sinh (|δ| * a) * |g t|
  by_cases ht : a < |t|
  · rw [hg.support t ht]; simp
  · push_neg at ht
    rw [abs_mul, abs_mul, mul_comm]
    have hs : |Real.sinh (δ * t)| ≤ Real.sinh (|δ| * a) := by
      rw [Real.abs_sinh, Real.sinh_le_sinh, abs_mul]
      exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)
    have hsin := Real.abs_sin_le_one (ρ.im * t)
    calc |Real.sinh (δ * t)| * |Real.sin (ρ.im * t)| * |g t|
        ≤ Real.sinh (|δ| * a) * 1 * |g t| := by
          gcongr
          exact (abs_nonneg _).trans hs
      _ = Real.sinh (|δ| * a) * |g t| := by ring

/-- **Each off-line zero's deficit**: its payment is at least `−m_ρ sinh²(|δ| a) (∫|g|)²`. -/
theorem offLine_term_ge {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (u : XiZeros) :
    -((xiDivisor u.val : ℝ) * (Real.sinh (|u.val.re - 1 / 2| * (Real.log x / 2)) * ∫ t, |g t|) ^ 2) ≤
      (xiDivisor u.val : ℝ) * (coshPart g u.val ^ 2 - sinhPart g u.val ^ 2) := by
  have hm := xiDivisor_nonneg u.val
  have hB := abs_sinhPart_le hg u.val
  have hB2 : sinhPart g u.val ^ 2 ≤ (Real.sinh (|u.val.re - 1 / 2| * (Real.log x / 2)) * ∫ t, |g t|) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hB 2
  nlinarith [sq_nonneg (coshPart g u.val), mul_le_mul_of_nonneg_left hB2 hm]


end RH.EFBridge

namespace RH.DimensionCollapse

open RH.DLadder

/-- `D = 8`: every zero of the `E₈` spectrum in the strip sits on `Re s = 1` or `Re s = 7`. -/
def E8Lines : Prop := ∀ s : ℂ, 0 < s.re → s.re < 8 → s ≠ 2 →
  mellin (fun u => ((RH.E8Absorption.P8reg u : ℝ) : ℂ)) s = 0 → s.re = 1 ∨ s.re = 7

/-- `D = 4`: every zero of the `ℤ⁴` spectrum off the family `4^{1−s/2} = 1` sits on `Re s = 1` or `Re s = 3`. -/
def D4Lines : Prop := ∀ s : ℂ, 0 < s.re → s.re < 4 → s ≠ 2 → (4 : ℂ) ^ (1 - s / 2) ≠ 1 →
  mellin (fun u => ((RH.DLadder.Four.P4reg u : ℝ) : ℂ)) s = 0 → s.re = 1 ∨ s.re = 3

/-- `D = 2`: the two copies merged, every zero of the `ℤ²` spectrum on the centre line `Re s = 1`. -/
def D2Lines : Prop := ∀ s : ℂ, 0 < s.re → s.re < 2 →
  mellin (fun u => ((RH.DLadder.Low.P2reg u : ℝ) : ℂ)) s = 0 → s.re = 1

/-- From the strip statement to Mathlib's `RiemannHypothesis`. -/
theorem rh_of_strip (h : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.re = 1 / 2) :
    _root_.RiemannHypothesis := by
  refine RH.riemann_hypothesis_of_zeta_ne_zero fun s hs hζ => ?_
  have hs1 : s.re < 1 := by
    by_contra h'; exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h') hζ
  have := h s hζ (by linarith) hs1
  linarith

/-- **D = 8**: RH ⟺ the `E₈` lines. -/
theorem rh_iff_e8Lines : _root_.RiemannHypothesis ↔ E8Lines :=
  ⟨fun hRH _ h0 h1 h2 hz => e8_lines_of_rh hRH h0 h1 h2 hz,
   fun h => rh_of_strip fun _ hρ h0 h1 => rh_strip_of_e8_lines h hρ h0 h1⟩

/-- **D = 4**: RH ⟺ the `ℤ⁴` lines. -/
theorem rh_iff_d4Lines : _root_.RiemannHypothesis ↔ D4Lines :=
  ⟨fun hRH _ h0 h1 h2 h3 hz => RH.DLadder.Four.d4_lines_of_rh hRH h0 h1 h2 h3 hz,
   fun h => rh_of_strip fun _ hρ h0 h1 => RH.DLadder.Four.rh_strip_of_d4_lines h hρ h0 h1⟩

/-- **The rungs D = 8 and D = 4 are the same statement.** -/
theorem e8Lines_iff_d4Lines : E8Lines ↔ D4Lines := rh_iff_e8Lines.symm.trans rh_iff_d4Lines

/-- GRH for `χ₋₄` in the strip. -/
def GRHchi4 : Prop := ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 →
  DirichletCharacter.LFunction RH.DLadder.Low.chiC ρ = 0 → ρ.re = 1 / 2

/-- **The collapse, D = 2**: the merged lines ⟺ RH ∧ GRH(χ₋₄). -/
theorem d2Lines_iff : D2Lines ↔ _root_.RiemannHypothesis ∧ GRHchi4 := by
  constructor
  · intro h
    obtain ⟨hZ, hL⟩ := RH.DLadder.Low.grh_strip_of_d2_lines h
    exact ⟨rh_of_strip fun ρ hρ h0 h1 => hZ ρ h0 h1 hρ, hL⟩
  · rintro ⟨hRH, hL⟩ _ h0 h1 hz
    exact RH.DLadder.Low.d2_lines_of_rh hRH hL h0 h1 hz

/-- **The collapse implies every rung above it**: the D = 2 merge gives the D = 4 and D = 8 lines. -/
theorem d2Lines_imp_higher (h : D2Lines) : D4Lines ∧ E8Lines :=
  ⟨rh_iff_d4Lines.mp (d2Lines_iff.mp h).1, rh_iff_e8Lines.mp (d2Lines_iff.mp h).1⟩


end RH.DimensionCollapse


/-! ## The dimension collapse wired to the explicit formula -/

namespace RH.CollapseBridge

/-- **The D = 8 rung is the off-line part of the explicit formula**: the E₈ lines hold iff the off-line zeros pay
nothing to the Weil form of any photon-free window. -/
theorem e8Lines_iff_offLine_zero :
    RH.DimensionCollapse.E8Lines ↔
      ∀ x, 1 < x → ∀ g, RH.Thesis.IsWindow x g → RH.Thesis.poleMoment g = 0 → RH.EFBridge.offLineSum g = 0 :=
  RH.DimensionCollapse.rh_iff_e8Lines.symm.trans RH.EFBridge.riemannHypothesis_iff_offLine_zero

/-- **The D = 4 rung likewise.** -/
theorem d4Lines_iff_offLine_zero :
    RH.DimensionCollapse.D4Lines ↔
      ∀ x, 1 < x → ∀ g, RH.Thesis.IsWindow x g → RH.Thesis.poleMoment g = 0 → RH.EFBridge.offLineSum g = 0 :=
  RH.DimensionCollapse.rh_iff_d4Lines.symm.trans RH.EFBridge.riemannHypothesis_iff_offLine_zero

/-- **The collapse to D = 2 kills the off-line part.** -/
theorem offLine_zero_of_d2Lines (h : RH.DimensionCollapse.D2Lines) :
    ∀ x, 1 < x → ∀ g, RH.Thesis.IsWindow x g → RH.Thesis.poleMoment g = 0 → RH.EFBridge.offLineSum g = 0 :=
  RH.EFBridge.riemannHypothesis_iff_offLine_zero.mp (RH.DimensionCollapse.d2Lines_iff.mp h).1

#print axioms e8Lines_iff_offLine_zero
#print axioms d4Lines_iff_offLine_zero
#print axioms offLine_zero_of_d2Lines

end RH.CollapseBridge
