-- GENERATED from dag/plans/2026-10-29_closing_shot.md@99066a1 §9 :: RH.Shot.besselKernel_tendsto_Gamma
-- (intake copy intake/raw/plans_2026-10-29/closing_shot/S09_EdgeGamma.lean: the plan's code block verbatim; compiled at the pin as module Plans.ClosingShot.S09_EdgeGamma = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Shot_besselKernel_tendsto_Gamma.solution`;
-- 1 inline helper(s) kept `private` in their source namespaces: ['bessel_integral_tendsto_Gamma'];
-- node dependencies imported as their Theorems/ stubs: []; bundles: [].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit9.json (gen.py --units unit9).
-- Renaming: namespace `RH.ShotScratch` -> `RH.Shot`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_Bessel
import Theorems.Thm_RH_Bessel_ArchBessel_besselKernel_eq_cpow_mul_integral_exp_neg_sub_sq_div
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.OuterMeasure.AE
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Filter.Tendsto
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
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Bases
import Mathlib.Topology.Continuous
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.EMetricSpace.Defs
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.NhdsWithin
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Separation.GDelta
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Topology.UniformSpace.Defs

section

open MeasureTheory Set Filter Topology

namespace RH.Shot

private theorem bessel_integral_tendsto_Gamma (ν : ℂ) (hν : 0 < ν.re) :
    Tendsto (fun x : ℝ => ∫ τ in Ioi (0 : ℝ), (Real.exp (-(τ + x ^ 2 / (4 * τ))) : ℂ) * ((τ : ℂ) ^ (ν - 1)))
      (𝓝[>] 0) (𝓝 (Complex.Gamma ν)) := by
  rw [Complex.Gamma_eq_integral hν, Complex.GammaIntegral]
  apply tendsto_integral_filter_of_dominated_convergence (fun τ => Real.exp (-τ) * τ ^ (ν.re - 1))
  · exact Eventually.of_forall fun x => by
      apply Measurable.aestronglyMeasurable
      apply Measurable.mul
      · exact Complex.measurable_ofReal.comp (Real.measurable_exp.comp (by fun_prop))
      · exact (Complex.measurable_ofReal.pow_const _)
  · exact Eventually.of_forall fun x => by
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun τ hτ => ?_)
      have hτ' : (0:ℝ) < τ := hτ
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hτ', Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      simp only [Complex.sub_re, Complex.one_re]
      gcongr
      have : 0 ≤ x ^ 2 / (4 * τ) := by positivity
      linarith
  · exact Real.GammaIntegral_convergent hν
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun τ hτ => ?_)
    have hτ' : (0:ℝ) < τ := hτ
    have hc : ContinuousAt (fun x : ℝ => (Real.exp (-(τ + x ^ 2 / (4 * τ))) : ℂ) * ((τ : ℂ) ^ (ν - 1))) 0 := by
      fun_prop (disch := positivity)
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    have h0 : (Real.exp (-(τ + (0:ℝ) ^ 2 / (4 * τ))) : ℂ) * ((τ : ℂ) ^ (ν - 1))
        = (Real.exp (-τ) : ℂ) * ((τ : ℂ) ^ (ν - 1)) := by simp
    rw [h0] at this
    convert this using 1

/-- **The K-Bessel edge carries the archimedean Gamma factor.** For `Re ν > 0`, `(x/2)^ν · k_ν(x) → Γ(ν)` as `x → 0⁺`,
where `k_ν(x) = ∫₀^∞ e^{−x(t+1/t)/2} t^{ν−1} dt = 2K_ν(x)` is the sealed `besselKernel`. -/
theorem _root_.P2MW.S_RH_Shot_besselKernel_tendsto_Gamma.solution (ν : ℂ) (hν : 0 < ν.re) :
    Tendsto (fun x : ℝ => (((x / 2 : ℝ)) : ℂ) ^ ν * RH.Bessel.ArchBessel.besselKernel ν x)
      (𝓝[>] 0) (𝓝 (Complex.Gamma ν)) := by
  refine (bessel_integral_tendsto_Gamma ν hν).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : (0:ℝ) < x := hx
  rw [RH.Bessel.ArchBessel.besselKernel_eq_cpow_mul_integral_exp_neg_sub_sq_div ν x hx', ← mul_assoc,
    ← Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity)]
  have : ((x / 2 : ℝ) : ℂ) * ((2 / x : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul]; field_simp; simp
  rw [this, Complex.one_cpow, one_mul]

end RH.Shot

end
