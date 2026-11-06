/-
Backport for the Mathlib pin 0df444a (Lean v4.33.1): the Mathlib used by Sphere-Packing-Lean has
`EisensteinSeries.E2_periodic` and `EisensteinSeries.tendsto_E2_atImInfty`; this pin has neither.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Summable
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.Analysis.Normed.Group.Tannery

open UpperHalfPlane hiding I σ
open Filter Complex Function
open scoped Real Topology ArithmeticFunction.sigma ModularForm MatrixGroups

namespace EisensteinSeries

@[expose] public section

set_option backward.isDefEq.respectTransparency.types false in
/-- `E₂ (z + 1) = E₂ z`. -/
theorem E2_vadd_one (z : ℍ) : E2 ((1 : ℝ) +ᵥ z) = E2 z := by
  have h := congrFun (EisensteinSeries.E2_slash_action ModularGroup.T) z
  have hD : EisensteinSeries.D2 ModularGroup.T z = 0 := by simp [EisensteinSeries.D2_T]
  rw [ModularForm.SL_slash_apply, Pi.sub_apply, Pi.smul_apply, hD, smul_zero, sub_zero,
    UpperHalfPlane.denom, modular_T_smul, ModularGroup.T] at h
  simpa using h

/-- `E₂ ∘ ofComplex` is `1`-periodic. -/
theorem E2_periodic : Function.Periodic (E2 ∘ ofComplex) 1 := by
  intro w
  by_cases hw : 0 < w.im
  · have hw' : 0 < (w + 1).im := by simpa using hw
    simp only [Function.comp_apply]
    rw [ofComplex_apply_of_im_pos hw, ofComplex_apply_of_im_pos hw']
    have := E2_vadd_one ⟨w, hw⟩
    convert this using 2
    ext
    simp [add_comm]
  · have hw' : (w + 1).im ≤ 0 := by simpa using not_lt.mp hw
    simp only [Function.comp_apply]
    rw [ofComplex_apply_eq_of_im_nonpos hw' (not_lt.mp hw)]

/-- `E₂ → 1` at `i∞`. -/
theorem tendsto_E2_atImInfty : Tendsto E2 atImInfty (𝓝 1) := by
  -- dominated convergence on `E₂ = 1 - 24 ∑ σ₁(n) qⁿ`
  set q : ℍ → ℂ := fun z ↦ Function.Periodic.qParam 1 (z : ℂ) with hq
  have hqn : ∀ z : ℍ, ‖q z‖ = Real.exp (-2 * π * z.im) := fun z ↦ by
    simp [hq, Function.Periodic.norm_qParam]
  -- a fixed point `z₀ = i` gives the dominating series
  set z₀ : ℍ := UpperHalfPlane.I with hz₀
  have hsum : Summable fun n : ℕ ↦ ‖(σ 1 n : ℂ) * q z₀ ^ n‖ := by
    have := (EisensteinSeries.summable_sigma_mul_cexp_pow (k := 2) (by norm_num) z₀).norm
    simpa [hq, Function.Periodic.qParam, mul_assoc, mul_comm, mul_left_comm] using this
  have hsum' : Summable fun n : ℕ+ ↦ ‖(σ 1 n : ℂ) * q z₀ ^ (n : ℕ)‖ :=
    hsum.comp_injective PNat.coe_injective
  have h0 : Tendsto (fun z : ℍ ↦ ∑' n : ℕ+, (σ 1 n : ℂ) * q z ^ (n : ℕ)) atImInfty
      (𝓝 (∑' n : ℕ+, (0 : ℂ))) := by
    refine tendsto_tsum_of_dominated_convergence hsum' (fun n ↦ ?_) ?_
    · have h1 : Tendsto q atImInfty (𝓝 0) := UpperHalfPlane.qParam_tendsto_atImInfty one_pos
      have := (h1.pow (n : ℕ)).const_mul (σ 1 n : ℂ)
      simpa [zero_pow n.ne_zero] using this
    · filter_upwards [(UpperHalfPlane.atImInfty_mem {z | 1 ≤ z.im}).mpr ⟨1, fun z hz ↦ hz⟩]
        with z hz n
      have hle : ‖q z‖ ≤ ‖q z₀‖ := by
        rw [hqn, hqn]
        apply Real.exp_le_exp.mpr
        have : z₀.im = 1 := by simp [hz₀]
        have : (1 : ℝ) ≤ z.im := hz
        nlinarith [Real.pi_pos]
      rw [norm_mul, norm_mul, norm_pow, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hle _) (norm_nonneg _)
  simp only [tsum_zero] at h0
  have := (h0.const_mul 24).const_sub 1
  simp only [mul_zero, sub_zero] at this
  refine this.congr (fun z ↦ ?_)
  rw [E2_eq_tsum_cexp]
  simp [hq, Function.Periodic.qParam]

end

end EisensteinSeries
