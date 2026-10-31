-- GENERATED from intake/raw/plans_2026-10-31/deeprh/DeepRHPrime.lean@138fc3b (namespace ZetaPoleDoor, renamed RH.DeepRH, and namespace RH.DeepRH) :: RH.DeepRH.zeta_ne_zero_of_primeSum
-- (intake copy intake/raw/plans_2026-10-31/deeprh/DeepRHPrime.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.DeepRHPrime = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_DeepRH_zeta_ne_zero_of_primeSum.solution`;
-- 7 inline helper(s) kept `private` in their source namespaces: ['kern_nonneg', 'kern_le_one', 'measurable_kern', 'norm_kern_le', 'norm_cpow_le', 'norm_log_le', 'differentiableAt_EN'];
-- node dependencies imported as their Theorems/ stubs: ['RH_DeepRH_stages_tendsto_of_primeSum', 'RH_DeepRH_tail_tendstoLocallyUniformlyOn', 'RH_DeepRH_zeta_pole_corrected_door']; bundles: ['Def_RH_DeepRH_PoleCorrection', 'Def_RH_DeepRH_PrimeSum'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit12.json (gen.py --units unit12).
-- Renaming: namespace `EulerProbe` -> `RH.Euler`, namespace `ZetaPoleDoor` -> `RH.DeepRH`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_DeepRH_PoleCorrection
import Definitions.Def_RH_DeepRH_PrimeSum
import Theorems.Thm_RH_DeepRH_stages_tendsto_of_primeSum
import Theorems.Thm_RH_DeepRH_tail_tendstoLocallyUniformlyOn
import Theorems.Thm_RH_DeepRH_zeta_pole_corrected_door
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.ZeroLEOne
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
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
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.OuterMeasure.AE
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Lattice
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
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Bases
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.EMetricSpace.Defs
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Separation.GDelta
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

end RH.DeepRH

namespace RH.DeepRH
open Complex Filter Topology

/-- **The leaf from the prime sum.** If `Σ_{p<N} p^{−s} − E_N(s)` converges locally uniformly on `Re s > 1/2`
(`E_N` the pole correction of `ZetaPoleDoor`), then `ζ(s) ≠ 0` for every `Re s > 1/2`. -/
theorem _root_.P2MW.S_RH_DeepRH_zeta_ne_zero_of_primeSum.solution (D : ℂ → ℂ)
    (hD : TendstoLocallyUniformlyOn (fun N s => primeSum N s - RH.DeepRH.EN N s) D atTop
      {s : ℂ | 1 / 2 < s.re}) :
    ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0 := by
  have hEc : ∀ N, ContinuousOn (RH.DeepRH.EN N) {s : ℂ | 1 / 2 < s.re} :=
    fun N s hs => (RH.DeepRH.differentiableAt_EN N hs).continuousAt.continuousWithinAt
  have h := RH.DeepRH.stages_tendsto_of_primeSum RH.DeepRH.EN hEc D hD _ RH.DeepRH.tail_tendstoLocallyUniformlyOn
  exact RH.DeepRH.zeta_pole_corrected_door _ h

end RH.DeepRH

end
