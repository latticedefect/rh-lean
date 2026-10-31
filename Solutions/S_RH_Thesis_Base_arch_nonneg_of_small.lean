-- GENERATED from intake/raw/plans_2026-10-31/base/BaseCase.lean@71ec505 (namespace RH.Thesis.Base) :: RH.Thesis.Base.arch_nonneg_of_small
-- (intake copy intake/raw/plans_2026-10-31/base/BaseCase.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.BaseCase = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_Base_arch_nonneg_of_small.solution`;
-- 1 inline helper(s) kept `private` in their source namespaces: ['integrable_cosTransform_sq'];
-- node dependencies imported as their Theorems/ stubs: ['RH_Thesis_Base_abs_cosTransform_le_of_photonFree', 'RH_Thesis_Base_cos_sub_cosh_le', 'RH_Thesis_Base_fourier_sq_window', 'RH_Thesis_Base_plancherel_window', 'RH_Thesis_Base_sq_integral_abs_le']; bundles: [].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit14.json (gen.py --units unit14).
-- Renaming: references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_WeilForm
import Theorems.Thm_RH_Thesis_Base_abs_cosTransform_le_of_photonFree
import Theorems.Thm_RH_Thesis_Base_cos_sub_cosh_le
import Theorems.Thm_RH_Thesis_Base_fourier_sq_window
import Theorems.Thm_RH_Thesis_Base_plancherel_window
import Theorems.Thm_RH_Thesis_Base_sq_integral_abs_le
import Theorems.Thm_RH_Thesis_Golden_archKernel_mono
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.OuterMeasure.AE
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.Disjoint
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Heyting.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Interval.Set.Disjoint
import Mathlib.Order.Interval.Set.LinearOrder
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
import Mathlib.Topology.Bases
import Mathlib.Topology.EMetricSpace.Defs
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.Real

section

/-!

Photon-free positivity holds at every level `1 < x ≤ x₀` for some `x₀ > 1` (`photonFree_base`).
Route: Plancherel in the window normalisation `∫₀^∞ ĝ² = π ∫ g²` (`plancherel_window`, from Mathlib's
`HasCompactSupport.toSchwartzMap` + `SchwartzMap.integral_norm_sq_fourier`); the photon-free squeeze
`ĝ(τ) = ∫ g (cos τw − cosh(w/2))` (`cosTransform_photonFree`) with `|cos τw − cosh(w/2)| ≤ (T²/2 + ¼) a²`
(`cos_sub_cosh_le`) and Cauchy–Schwarz `(∫|g|)² ≤ log x ∫ g²` (`sq_integral_abs_le`) make the low band `[0, T]`
carry `O(a⁵)` of the mass; `k` is increasing (`archKernel_mono`, sealed) and `k(T) > 0` for some `T`
(`exists_archKernel_pos`, from the sealed `sharp_digamma_strip`); below `x = 2` the prime comb is empty.
Intake (not built).
-/

open RH.Thesis MeasureTheory Real

namespace RH.Thesis.Base

/-- `ĝ²` is integrable. -/
private lemma integrable_cosTransform_sq {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    Integrable (fun τ => cosTransform g τ ^ 2) := by
  obtain ⟨⟨S, hS⟩, hL⟩ := RH.Thesis.Base.fourier_sq_window hg
  have hF : Integrable (fun ξ => ‖FourierTransform.fourier S ξ‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (FourierTransform.fourier S).continuous.aestronglyMeasurable).mp
      ((FourierTransform.fourier S).memLp 2)
  rw [SchwartzMap.fourier_coe, hS, hL] at hF
  have h2 := hF.comp_mul_left' (R := (2 * π)⁻¹) (by positivity)
  refine h2.congr (Filter.Eventually.of_forall fun τ => ?_)
  simp only
  congr 2
  field_simp

/-- **The archimedean term is nonnegative on photon-free windows at small levels.** -/
theorem _root_.P2MW.S_RH_Thesis_Base_arch_nonneg_of_small.solution {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (hx : 1 < x) (hM : poleMoment g = 0)
    {T : ℝ} (hT : 0 < T) (hkT : 0 < archKernel T) (ha1 : Real.log x / 2 ≤ 1)
    (hsmall : (archKernel T - archKernel 0) * T * ((T ^ 2 / 2 + 1 / 4) * (Real.log x / 2) ^ 2) ^ 2
      * Real.log x ≤ archKernel T * π) :
    0 ≤ ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ := by
  by_cases hI : IntegrableOn (fun τ => cosTransform g τ ^ 2 * archKernel τ) (Set.Ioi 0)
  swap
  · rw [integral_undef hI]
  set G := ∫ w, g w ^ 2 with hGdef
  set B := (T ^ 2 / 2 + 1 / 4) * (Real.log x / 2) ^ 2 with hBdef
  have hG : 0 ≤ G := integral_nonneg (fun w => sq_nonneg _)
  have hsq := integrable_cosTransform_sq hg
  -- the low band
  have hlow : ∀ τ ∈ Set.Ioc (0 : ℝ) T, cosTransform g τ ^ 2 ≤ B ^ 2 * (Real.log x * G) := by
    intro τ hτ
    have hb := RH.Thesis.Base.abs_cosTransform_le_of_photonFree hg hM τ B
      (fun w hw => RH.Thesis.Base.cos_sub_cosh_le ha1 hτ.1.le hτ.2 hw)
    have hB0 : 0 ≤ B := by positivity
    have hC0 : 0 ≤ ∫ w, |g w| := integral_nonneg (fun w => abs_nonneg _)
    calc cosTransform g τ ^ 2 = |cosTransform g τ| ^ 2 := (sq_abs _).symm
      _ ≤ (B * ∫ w, |g w|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
      _ = B ^ 2 * (∫ w, |g w|) ^ 2 := by ring
      _ ≤ B ^ 2 * (Real.log x * G) :=
          mul_le_mul_of_nonneg_left (RH.Thesis.Base.sq_integral_abs_le hg hx) (sq_nonneg _)
  set I₁ := ∫ τ in Set.Ioc (0 : ℝ) T, cosTransform g τ ^ 2 with hI₁
  have hI₁le : I₁ ≤ T * (B ^ 2 * (Real.log x * G)) := by
    have := setIntegral_mono_on hsq.integrableOn (integrableOn_const (by simp))
      measurableSet_Ioc hlow
    rw [setIntegral_const] at this
    simpa [Real.volume_Ioc, hT.le] using this
  have hI₁0 : 0 ≤ I₁ := setIntegral_nonneg measurableSet_Ioc (fun τ _ => sq_nonneg _)
  -- split at T
  have hU : Set.Ioi (0 : ℝ) = Set.Ioc 0 T ∪ Set.Ioi T := (Set.Ioc_union_Ioi_eq_Ioi hT.le).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) T) (Set.Ioi T) := Set.Ioc_disjoint_Ioi le_rfl
  have hsplit_k : ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ
      = (∫ τ in Set.Ioc (0 : ℝ) T, cosTransform g τ ^ 2 * archKernel τ)
        + ∫ τ in Set.Ioi T, cosTransform g τ ^ 2 * archKernel τ := by
    rw [hU] at hI ⊢
    exact setIntegral_union hdisj measurableSet_Ioi (hI.mono_set Set.subset_union_left)
      (hI.mono_set Set.subset_union_right)
  have hsplit : π * G = I₁ + ∫ τ in Set.Ioi T, cosTransform g τ ^ 2 := by
    rw [← RH.Thesis.Base.plancherel_window hg, hU]
    exact setIntegral_union hdisj measurableSet_Ioi hsq.integrableOn hsq.integrableOn
  -- the two bands
  have hk1 : archKernel 0 * I₁ ≤ ∫ τ in Set.Ioc (0 : ℝ) T, cosTransform g τ ^ 2 * archKernel τ := by
    rw [hI₁, ← integral_const_mul]
    apply setIntegral_mono_on (hsq.integrableOn.const_mul _)
      (hI.mono_set (hU ▸ Set.subset_union_left)) measurableSet_Ioc
    intro τ hτ
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (RH.Thesis.Golden.archKernel_mono le_rfl hτ.1.le) (sq_nonneg _)
  have hk2 : archKernel T * ∫ τ in Set.Ioi T, cosTransform g τ ^ 2
      ≤ ∫ τ in Set.Ioi T, cosTransform g τ ^ 2 * archKernel τ := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on (hsq.integrableOn.const_mul _)
      (hI.mono_set (hU ▸ Set.subset_union_right)) measurableSet_Ioi
    intro τ hτ
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (RH.Thesis.Golden.archKernel_mono hT.le (le_of_lt hτ)) (sq_nonneg _)
  have hD : 0 ≤ archKernel T - archKernel 0 := sub_nonneg.mpr (RH.Thesis.Golden.archKernel_mono le_rfl hT.le)
  rw [hsplit_k]
  have key : (archKernel T - archKernel 0) * I₁ ≤ archKernel T * π * G := by
    calc (archKernel T - archKernel 0) * I₁
        ≤ (archKernel T - archKernel 0) * (T * (B ^ 2 * (Real.log x * G))) :=
          mul_le_mul_of_nonneg_left hI₁le hD
      _ = ((archKernel T - archKernel 0) * T * B ^ 2 * Real.log x) * G := by ring
      _ ≤ (archKernel T * π) * G := mul_le_mul_of_nonneg_right hsmall hG
  nlinarith [hk1, hk2, hsplit, key]

end RH.Thesis.Base

end
