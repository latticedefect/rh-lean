-- GENERATED from intake/raw/plans_2026-10-31/deeprh/DeepRHPrime.lean@138fc3b (namespace ZetaPoleDoor, renamed RH.DeepRH, and namespace RH.DeepRH) :: ZetaPoleDoor.zeta_pole_corrected_door
-- (intake copy intake/raw/plans_2026-10-31/deeprh/DeepRHPrime.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.DeepRHPrime = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_DeepRH_zeta_pole_corrected_door.solution`;
-- 15 inline helper(s) kept `private` in their source namespaces: ['kern_nonneg', 'kern_le_one', 'log_mul_kern', 'measurable_kern', 'norm_kern_le', 'norm_cpow_le', 'norm_log_le', 'integrableOn_rpow_kern', 'Ereal', 'hasDerivAt_Ereal', 'Ereal_eq', 'differentiableAt_EN', 'EN_ofReal', 'tendsto_EN_real', 'isPreconnected_slit'];
-- node dependencies imported as their Theorems/ stubs: []; bundles: ['Def_RH_DeepRH_PoleCorrection'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit12.json (gen.py --units unit12).
-- Renaming: namespace `EulerProbe` -> `RH.Euler`, namespace `ZetaPoleDoor` -> `RH.DeepRH`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_DeepRH_PoleCorrection
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.ZeroLEOne
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Countable.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.NNRat.Defs
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Insert
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.OuterMeasure.AE
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Filter.Tendsto
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Lattice
import Mathlib.Order.Notation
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
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Bases
import Mathlib.Topology.Basic
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Continuous
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.EMetricSpace.Defs
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Instances.Discrete
import Mathlib.Topology.Instances.Nat
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.NhdsWithin
import Mathlib.Topology.Order
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.Separation.GDelta
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

section

open Complex Filter Topology MeasureTheory Set

namespace RH.DeepRH

private lemma kern_nonneg {t : ℝ} (ht : 1 < t) : 0 ≤ kern t :=
  div_nonneg (by have : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ ht; linarith) (Real.log_pos ht).le

private lemma kern_le_one {t : ℝ} (ht : 1 < t) : kern t ≤ 1 := by
  rw [kern, div_le_one (Real.log_pos ht)]
  exact Real.one_sub_inv_le_log_of_pos (by linarith)

private lemma log_mul_kern {t : ℝ} (ht : 1 < t) : Real.log t * kern t = 1 - t⁻¹ := by
  rw [kern]; field_simp [(Real.log_pos ht).ne']

private lemma measurable_kern : Measurable kern := by
  unfold kern; fun_prop

private lemma norm_kern_le {t : ℝ} (ht : 1 < t) : ‖((kern t : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (kern_nonneg ht)]
  exact kern_le_one ht

private lemma norm_cpow_le {t B : ℝ} {x : ℂ} (ht : 1 < t) (htB : t ≤ B) (hx : -1 < x.re) :
    ‖(t : ℂ) ^ (-x)‖ ≤ B := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), Complex.neg_re]
  calc t ^ (-x.re) ≤ t ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le ht.le (by linarith)
    _ = t := Real.rpow_one t
    _ ≤ B := htB

private lemma norm_log_le {t B : ℝ} (ht : 1 < t) (htB : t ≤ B) : ‖Complex.log (t : ℂ)‖ ≤ B := by
  rw [← Complex.ofReal_log (by linarith), Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.log_nonneg ht.le)]
  have := Real.log_le_sub_one_of_pos (show 0 < t by linarith)
  linarith

private lemma integrableOn_rpow_kern {σ : ℝ} (hσ : 1 < σ) :
    IntegrableOn (fun t => t ^ (-σ) * kern t) (Ioi 1) := by
  refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (a := -σ) (by linarith) one_pos) ?_ ?_
  · exact ((by fun_prop : Measurable fun t : ℝ => t ^ (-σ)).mul measurable_kern).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 1 < t := ht
    have h0 : 0 ≤ t ^ (-σ) := Real.rpow_nonneg (by linarith) _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (kern_nonneg ht'))]
    exact mul_le_of_le_one_right h0 (kern_le_one ht')

private noncomputable def Ereal (σ : ℝ) : ℝ := ∫ t in Ioi (1:ℝ), t ^ (-σ) * kern t

private lemma hasDerivAt_Ereal {σ : ℝ} (hσ : 1 < σ) : HasDerivAt Ereal (-(1/(σ-1) - 1/σ)) σ := by
  have hε0 : 0 < (σ - 1) / 2 := by linarith
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (1:ℝ)))
    (F := fun x t => t ^ (-x) * kern t) (F' := fun x t => t ^ (-x) * Real.log t * (-1) * kern t)
    (x₀ := σ) (bound := fun t => t ^ (-(σ - (σ - 1) / 2))) (Metric.ball_mem_nhds σ hε0) ?meas
    (integrableOn_rpow_kern hσ) ?meas' ?bd
    (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos) ?diff
  · have hval : ∫ t in Ioi (1:ℝ), t ^ (-σ) * Real.log t * (-1) * kern t = -(1/(σ-1) - 1/σ) := by
      have hcongr : ∫ t in Ioi (1:ℝ), t ^ (-σ) * Real.log t * (-1) * kern t
          = ∫ t in Ioi (1:ℝ), -(t ^ (-σ) - t ^ (-σ - 1)) := by
        refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
        have ht' : 1 < t := ht
        have h1 : t ^ (-σ - 1) = t ^ (-σ) / t := Real.rpow_sub_one (by linarith) _
        have h2 := log_mul_kern ht'
        rw [h1]
        calc t ^ (-σ) * Real.log t * (-1) * kern t = -(t ^ (-σ) * (Real.log t * kern t)) := by ring
          _ = _ := by rw [h2]; ring
      rw [hcongr, integral_neg, integral_sub (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos)
        (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos),
        integral_Ioi_rpow_of_lt (by linarith) one_pos, integral_Ioi_rpow_of_lt (by linarith) one_pos]
      simp only [Real.one_rpow]
      have : σ - 1 ≠ 0 := by linarith
      have : σ ≠ 0 := by linarith
      have : -σ + 1 ≠ 0 := by linarith
      have : -σ - 1 + 1 ≠ 0 := by linarith
      field_simp
      ring
    rw [← hval]; exact key.2
  · exact Eventually.of_forall fun x =>
      ((by fun_prop : Measurable fun t : ℝ => t ^ (-x)).mul measurable_kern).aestronglyMeasurable
  · exact (((by fun_prop : Measurable fun t : ℝ => t ^ (-σ) * Real.log t * (-1))).mul
      measurable_kern).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht x hx
    have ht' : 1 < t := ht
    have hx' : |x - σ| < (σ - 1) / 2 := by simpa [Real.dist_eq] using hx
    have h0 : 0 ≤ t ^ (-x) := Real.rpow_nonneg (by linarith) _
    have hlk : t ^ (-x) * Real.log t * (-1) * kern t = -(t ^ (-x) * (1 - t⁻¹)) := by
      rw [← log_mul_kern ht']; ring
    have hti : 0 ≤ 1 - t⁻¹ := by have : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ ht'; linarith
    have hti' : 1 - t⁻¹ ≤ 1 := by
      have : 0 < t⁻¹ := by positivity
      linarith
    rw [hlk, norm_neg, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 hti)]
    calc t ^ (-x) * (1 - t⁻¹) ≤ t ^ (-x) := mul_le_of_le_one_right h0 hti'
      _ ≤ t ^ (-(σ - (σ - 1) / 2)) := by
        apply Real.rpow_le_rpow_of_exponent_le ht'.le
        have := (abs_lt.mp hx').1
        linarith
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht x _
    have ht0 : 0 < t := by have : 1 < t := ht; linarith
    exact (((Real.hasStrictDerivAt_const_rpow ht0 (-x)).hasDerivAt.comp x
      (hasDerivAt_neg x)).mul_const (kern t))

private lemma Ereal_eq : ∃ K : ℝ, ∀ σ : ℝ, 1 < σ → Ereal σ = K - Real.log (σ - 1) + Real.log σ := by
  have hd : ∀ σ : ℝ, 1 < σ →
      HasDerivAt (fun x => Ereal x + Real.log (x - 1) - Real.log x) 0 σ := by
    intro σ hσ
    have h1 : HasDerivAt (fun x : ℝ => Real.log (x - 1)) (1 / (σ - 1)) σ := by
      have := ((hasDerivAt_id σ).sub_const 1).log (by simp; linarith)
      simpa using this
    have h2 := Real.hasDerivAt_log (show σ ≠ 0 by linarith)
    exact (((hasDerivAt_Ereal hσ).add h1).sub h2).congr_deriv (by rw [one_div σ]; ring)
  obtain ⟨K, hK⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero (isPreconnected_Ioi (a := (1:ℝ)))
    (f := fun x => Ereal x + Real.log (x - 1) - Real.log x)
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).deriv)
  exact ⟨K, fun σ hσ => by have := hK σ hσ; linarith⟩

private lemma differentiableAt_EN (N : ℕ) {s₀ : ℂ} (hs₀ : 1 / 2 < s₀.re) :
    DifferentiableAt ℂ (EN N) s₀ := by
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioc (1:ℝ) N))
    (F := fun s t => (t : ℂ) ^ (-s) * ((kern t : ℝ) : ℂ))
    (F' := fun s t => (t : ℂ) ^ (-s) * Complex.log t * (-1) * ((kern t : ℝ) : ℂ))
    (x₀ := s₀) (bound := fun _ => (N : ℝ) * N) (Metric.ball_mem_nhds s₀ one_pos) ?meas
    ?int ?meas' ?bd (integrable_const _) ?diff
  · exact key.2.differentiableAt
  · exact Eventually.of_forall fun x => by
      apply Measurable.aestronglyMeasurable
      have := measurable_kern
      fun_prop
  · refine Integrable.mono' (integrable_const ((N:ℝ) * N)) ?_ ?_
    · apply Measurable.aestronglyMeasurable
      have := measurable_kern
      fun_prop
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [norm_mul]
      have h1 : (1:ℝ) ≤ N := by linarith [ht.1, ht.2]
      calc ‖(t : ℂ) ^ (-s₀)‖ * ‖((kern t : ℝ) : ℂ)‖ ≤ N * 1 := by
            gcongr
            · exact norm_cpow_le ht.1 ht.2 (by linarith)
            · exact norm_kern_le ht.1
        _ ≤ N * N := by gcongr
  · apply Measurable.aestronglyMeasurable
    have := measurable_kern
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht x hx
    have hxr : -1 < x.re := by
      have h1 : ‖x - s₀‖ < 1 := by simpa [dist_eq_norm] using hx
      have h2 := Complex.abs_re_le_norm (x - s₀)
      rw [Complex.sub_re] at h2
      have := (abs_lt.mp (lt_of_le_of_lt h2 h1)).1
      linarith
    rw [norm_mul, norm_mul, norm_mul, norm_neg, norm_one, mul_one]
    have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
    calc ‖(t : ℂ) ^ (-x)‖ * ‖Complex.log t‖ * ‖((kern t : ℝ) : ℂ)‖ ≤ (N * N) * 1 := by
          gcongr
          · exact norm_cpow_le ht.1 ht.2 hxr
          · exact norm_log_le ht.1 ht.2
          · exact norm_kern_le ht.1
      _ = N * N := mul_one _
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht x _
    have ht0 : (t : ℂ) ≠ 0 := by have : 1 < t := ht.1; exact_mod_cast (by linarith : t ≠ 0)
    exact ((hasDerivAt_neg x).const_cpow (Or.inl ht0)).mul_const _

private lemma EN_ofReal (N : ℕ) (σ : ℝ) :
    EN N σ = ((∫ t in Ioc (1 : ℝ) N, t ^ (-σ) * kern t : ℝ) : ℂ) := by
  rw [EN, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
  have ht0 : 0 ≤ t := by linarith [ht.1]
  rw [Complex.ofReal_mul, Complex.ofReal_cpow ht0]
  push_cast
  rfl

private lemma tendsto_EN_real {σ : ℝ} (hσ : 1 < σ) :
    Tendsto (fun N : ℕ => ∫ t in Ioc (1 : ℝ) N, t ^ (-σ) * kern t) atTop (𝓝 (Ereal σ)) := by
  have h := intervalIntegral_tendsto_integral_Ioi 1 (integrableOn_rpow_kern hσ)
    tendsto_natCast_atTop_atTop
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [intervalIntegral.integral_of_le (by exact_mod_cast hN)]

private lemma isPreconnected_slit : IsPreconnected ({s : ℂ | 1 / 2 < s.re} \ {1}) := by
  have hA1 : IsPreconnected ({s : ℂ | 1 / 2 < s.re} ∩ {s : ℂ | 0 < s.im}) :=
    (convex_halfSpace_re_gt _ |>.inter (convex_halfSpace_im_gt _)).isPreconnected
  have hA2 : IsPreconnected ({s : ℂ | 1 / 2 < s.re} ∩ {s : ℂ | s.im < 0}) :=
    (convex_halfSpace_re_gt _ |>.inter (convex_halfSpace_im_lt _)).isPreconnected
  have hA3 : IsPreconnected {s : ℂ | 1 < s.re} := (convex_halfSpace_re_gt _).isPreconnected
  have hA4 : IsPreconnected ({s : ℂ | 1 / 2 < s.re} ∩ {s : ℂ | s.re < 1}) :=
    (convex_halfSpace_re_gt _ |>.inter (convex_halfSpace_re_lt _)).isPreconnected
  have h13 := hA1.union (2 + I) (by norm_num) (by norm_num) hA3
  have h132 := h13.union (2 - I) (by norm_num) (by norm_num) hA2
  have h1324 := h132.union ((3/4 : ℂ) + I) (by norm_num) (by norm_num) hA4
  convert h1324 using 1
  ext s
  simp only [Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff, Set.mem_singleton_iff]
  change (1 / 2 < s.re ∧ ¬ s = 1) ↔
    (((1 / 2 < s.re ∧ 0 < s.im) ∨ 1 < s.re) ∨ (1 / 2 < s.re ∧ s.im < 0)) ∨ (1 / 2 < s.re ∧ s.re < 1)
  constructor
  · rintro ⟨h1, h2⟩
    rcases lt_trichotomy s.im 0 with h | h | h
    · left; right; exact ⟨h1, h⟩
    · rcases lt_trichotomy s.re 1 with h' | h' | h'
      · right; exact ⟨h1, h'⟩
      · exact absurd (Complex.ext (by simpa using h') (by simpa using h)) h2
      · left; left; right; exact h'
    · left; left; left; exact ⟨h1, h⟩
  · rintro (((⟨h1, h⟩ | h) | ⟨h1, h⟩) | ⟨h1, h⟩)
    · exact ⟨h1, fun e => by rw [e] at h; simp at h⟩
    · exact ⟨by linarith, fun e => by rw [e] at h; simp at h⟩
    · exact ⟨h1, fun e => by rw [e] at h; simp at h⟩
    · exact ⟨h1, fun e => by rw [e] at h; simp at h⟩

theorem _root_.P2MW.S_RH_DeepRH_zeta_pole_corrected_door.solution (g : ℂ → ℂ)
    (hg : TendstoLocallyUniformlyOn
      (fun (N : ℕ) (s : ℂ) => (∏ p ∈ N.primesBelow, (1 - (p : ℂ) ^ (-s))) *
        Complex.exp (∫ t in Set.Ioc (1 : ℝ) N, (t : ℂ) ^ (-s) * (((1 - t⁻¹) / Real.log t : ℝ) : ℂ)))
      g Filter.atTop {s : ℂ | 1 / 2 < s.re}) :
    ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0 := by
  change TendstoLocallyUniformlyOn (fun (N : ℕ) (s : ℂ) =>
    (∏ p ∈ N.primesBelow, (1 - (p : ℂ) ^ (-s))) * Complex.exp (EN N s)) g atTop
    {s : ℂ | 1 / 2 < s.re} at hg
  have hUo : IsOpen {s : ℂ | 1 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hP : ∀ N : ℕ, Differentiable ℂ (fun s : ℂ => ∏ p ∈ N.primesBelow, (1 - (p : ℂ) ^ (-s))) := by
    intro N
    refine Differentiable.fun_finsetProd (fun p hp => ?_)
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primesBelow hp).ne_zero
    exact (differentiable_const 1).sub (differentiable_neg.const_cpow (Or.inl hp0))
  have hgd : DifferentiableOn ℂ g {s : ℂ | 1 / 2 < s.re} := by
    refine hg.differentiableOn (Eventually.of_forall fun N => ?_) hUo
    intro s hs
    exact ((hP N s).mul (differentiableAt_EN N hs).cexp).differentiableWithinAt
  obtain ⟨K, hK⟩ := Ereal_eq
  set c : ℂ := (Real.exp K : ℂ) with hc
  have hc0 : c ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos K).ne'
  have hreal : ∀ σ : ℝ, 1 < σ → g σ * ((σ : ℂ) - 1) * riemannZeta σ = c * σ := by
    intro σ hσ
    have hσ' : 1 < (σ : ℂ).re := by simpa using hσ
    have hC := hg.tendsto_at (show (σ : ℂ) ∈ {s : ℂ | 1 / 2 < s.re} by
      simp only [Set.mem_ofPred_eq, Complex.ofReal_re]; linarith)
    have hz : riemannZeta σ ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hσ'
    have hPl : Tendsto (fun N : ℕ => ∏ p ∈ N.primesBelow, (1 - (p : ℂ) ^ (-(σ : ℂ)))) atTop
        (𝓝 (riemannZeta σ)⁻¹) := by
      have := (riemannZeta_eulerProduct hσ').inv₀ hz
      simpa [Finset.prod_inv_distrib] using this
    have hEl : Tendsto (fun N : ℕ => Complex.exp (EN N σ)) atTop
        (𝓝 (Complex.exp (Ereal σ))) := by
      simp_rw [EN_ofReal]
      exact (Complex.continuous_exp.tendsto _).comp
        ((Complex.continuous_ofReal.tendsto _).comp (tendsto_EN_real hσ))
    have hlim := tendsto_nhds_unique hC (hPl.mul hEl)
    rw [hlim, hK σ hσ, ← Complex.ofReal_exp, Real.exp_add, Real.exp_sub,
      Real.exp_log (by linarith), Real.exp_log (by linarith)]
    have hσ1 : (σ : ℂ) - 1 ≠ 0 := by
      rw [sub_ne_zero]; exact_mod_cast hσ.ne'
    push_cast
    field_simp
    rw [hc, Complex.ofReal_exp]
    ring
  set V : Set ℂ := {s : ℂ | 1 / 2 < s.re} \ {1} with hV
  have hVo : IsOpen V := hUo.sdiff isClosed_singleton
  have hFa : AnalyticOnNhd ℂ (fun s => g s * (s - 1) * riemannZeta s) V := by
    refine DifferentiableOn.analyticOnNhd ?_ hVo
    intro s hs
    refine (((hgd.mono sdiff_subset) s hs).mul ((differentiableWithinAt_id).sub_const 1)).mul ?_
    exact (differentiableAt_riemannZeta hs.2).differentiableWithinAt
  have hGa : AnalyticOnNhd ℂ (fun s => c * s) V :=
    (differentiableOn_id.const_mul c).analyticOnNhd hVo
  have h2 : (2 : ℂ) ∈ V := by
    refine ⟨by norm_num, by norm_num⟩
  have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ), g z * (z - 1) * riemannZeta z = c * z := by
    have hseq : Tendsto (fun n : ℕ => (((2 : ℝ) + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop
        (𝓝[≠] (2 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have h0 : Tendsto (fun n : ℕ => (2 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (2 + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
        rw [add_zero] at h0
        have := (Complex.continuous_ofReal.tendsto _).comp h0
        rw [show ((2 : ℝ) : ℂ) = 2 by norm_num] at this
        exact this
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        intro h
        have h' : ((2 : ℝ) + 1 / ((n : ℝ) + 1) : ℝ) = 2 := by exact_mod_cast h
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    refine hseq.frequently (Frequently.of_forall fun n => ?_)
    exact hreal _ (by have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
                      linarith)
  have heq := hFa.eqOn_of_preconnected_of_frequently_eq hGa isPreconnected_slit h2 hfreq
  intro s hs hz
  by_cases h1 : s = 1
  · subst h1; exact riemannZeta_one_ne_zero hz
  · have := heq ⟨hs, h1⟩
    simp only [hz, mul_zero] at this
    rcases mul_eq_zero.mp this.symm with h | h
    · exact hc0 h
    · rw [h, Complex.zero_re] at hs; linarith

end RH.DeepRH

end
