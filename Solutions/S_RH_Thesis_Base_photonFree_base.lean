-- GENERATED from intake/raw/plans_2026-10-31/base/BaseCase.lean@71ec505 (namespace RH.Thesis.Base) :: RH.Thesis.Base.photonFree_base
-- (intake copy intake/raw/plans_2026-10-31/base/BaseCase.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.BaseCase = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_Base_photonFree_base.solution`;
-- 0 inline helper(s) kept `private` in their source namespaces: [];
-- node dependencies imported as their Theorems/ stubs: ['RH_Thesis_Base_arch_nonneg_of_small', 'RH_Thesis_Base_exists_archKernel_pos', 'RH_Thesis_Base_primeComb_eq_zero_of_lt_two']; bundles: [].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit14.json (gen.py --units unit14).
-- Renaming: references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_WeilForm
import Theorems.Thm_RH_Thesis_Base_arch_nonneg_of_small
import Theorems.Thm_RH_Thesis_Base_exists_archKernel_pos
import Theorems.Thm_RH_Thesis_Base_primeComb_eq_zero_of_lt_two
import Theorems.Thm_RH_Thesis_Golden_archKernel_mono
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.NNRat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Order.Interval.Set.Defs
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

/-- **The base case: photon-free positivity at every level `1 < x ≤ x₀`.** -/
theorem _root_.P2MW.S_RH_Thesis_Base_photonFree_base.solution : ∃ x₀ : ℝ, 1 < x₀ ∧ ∀ x : ℝ, 1 < x → x ≤ x₀ →
    ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → 0 ≤ weilForm x g := by
  obtain ⟨T, hT, hkT⟩ := RH.Thesis.Base.exists_archKernel_pos
  set D := archKernel T - archKernel 0
  have hD : 0 ≤ D := sub_nonneg.mpr (RH.Thesis.Golden.archKernel_mono le_rfl hT.le)
  set K := (D + 1) * T * (T ^ 2 / 2 + 1 / 4) ^ 2 with hK
  have hK0 : 0 < K := by positivity
  set a₀ := min (1 / 4) (archKernel T * π / (2 * K)) with ha₀
  have ha₀pos : 0 < a₀ := lt_min (by norm_num) (by positivity)
  have ha₀4 : a₀ ≤ 1 / 4 := min_le_left _ _
  have ha₀K : a₀ ≤ archKernel T * π / (2 * K) := min_le_right _ _
  refine ⟨Real.exp (2 * a₀), by rw [Real.one_lt_exp_iff]; linarith, ?_⟩
  intro x hx hxx₀ g hg hM
  have hlogx : Real.log x ≤ 2 * a₀ := by
    rw [← Real.log_exp (2 * a₀)]; exact Real.log_le_log (by linarith) hxx₀
  have hlog0 : 0 < Real.log x := Real.log_pos hx
  set a := Real.log x / 2 with ha
  have ha0 : 0 < a := by positivity
  have haa₀ : a ≤ a₀ := by rw [ha]; linarith
  have ha1 : a ≤ 1 := by linarith
  have hx2 : x < 2 := by
    have h1 : x ≤ Real.exp (1 / 2) := hxx₀.trans (Real.exp_le_exp.mpr (by linarith))
    have h2 : Real.exp (1 / 2) < 2 := by
      have := Real.exp_one_lt_d9
      have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_pos (1 / 2)]
    linarith
  have hsmall : D * T * ((T ^ 2 / 2 + 1 / 4) * a ^ 2) ^ 2 * Real.log x ≤ archKernel T * π := by
    have ha4 : a ^ 4 ≤ a := by
      have : a ^ 3 ≤ 1 := pow_le_one₀ ha0.le ha1
      nlinarith
    have hlx : Real.log x = 2 * a := by rw [ha]; ring
    calc D * T * ((T ^ 2 / 2 + 1 / 4) * a ^ 2) ^ 2 * Real.log x
        = 2 * (D * T * (T ^ 2 / 2 + 1 / 4) ^ 2) * (a ^ 4 * a) := by rw [hlx]; ring
      _ ≤ 2 * K * (a * a₀) := by
          apply mul_le_mul _ (mul_le_mul ha4 haa₀ ha0.le ha0.le) (by positivity) (by positivity)
          have : D * T * (T ^ 2 / 2 + 1 / 4) ^ 2 ≤ K := by
            rw [hK]; apply mul_le_mul_of_nonneg_right _ (by positivity)
            apply mul_le_mul_of_nonneg_right _ hT.le; linarith
          linarith
      _ ≤ 2 * K * a₀ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          nlinarith
      _ ≤ archKernel T * π := by
          rw [le_div_iff₀ (by positivity)] at ha₀K; linarith
  have harch := RH.Thesis.Base.arch_nonneg_of_small hg hx hM hT hkT ha1 hsmall
  unfold weilForm
  rw [hM, RH.Thesis.Base.primeComb_eq_zero_of_lt_two hx hx2]
  have : 0 ≤ (1 / π) * ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ :=
    mul_nonneg (by positivity) harch
  linarith

end RH.Thesis.Base

end
