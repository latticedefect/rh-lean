import RHClose.LegendreCosTransform
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Brick 4d: every derivative of `τ ↦ ⟪v, cos(τ·)⟫`, bounded without losing cancellation

For `v ∈ L²(I)`, `ψₖ(τ) = ∫_I v(w) w^k cos(τw + kπ/2) dw` satisfies `ψ'ₖ = ψₖ₊₁` (differentiation under the integral,
dominated by `|v|·a^{k+1}`, `hasDerivAt_integral_of_dominated_loc_of_deriv_le`), `ψ₀(τ) = ⟪v, cos(τ·)⟫`, so
`iteratedDeriv k (τ ↦ ⟪v, cos(τ·)⟫) = ψₖ` (`iteratedDeriv_inner_cosLp`), and by Cauchy–Schwarz
**`|ψₖ(τ)| ≤ ‖v‖·√(2a^{2k+1}/(2k+1))`** (`abs_ψ_le`). For `v = legLp i`: `|gᵢ^{(k)}(τ)| ≤ √(2a/(4i+1))·√(2a^{2k+1}/(2k+1))`
(`abs_iteratedDeriv_g_le`) — uniform in `τ`, and small, unlike a bound through the Taylor coefficients.

Reuse: `WindowL2.inner_eq_integral`, `inner_cosLp_eq_integral`, `memLp_of_continuous`, `norm_toLp_sq`,
`abs_le_of_mem_box`; `LegendreBlock.inner_monoLp`, `inner_legLp_diag`; Mathlib `ParametricIntegral`.
-/

namespace RHClose.CosTransformDeriv

open MeasureTheory Real RiemannHypothesis.WindowL2 RiemannHypothesis.FiniteCertificate RHClose.LegendreBlock
open scoped RealInnerProductSpace

noncomputable section

variable {a : ℝ}

/-- The phase-shifted moment kernel `w^k cos(τw + kπ/2)`. -/
def kern (k : ℕ) (τ w : ℝ) : ℝ := w ^ k * Real.cos (τ * w + k * (π / 2))

theorem hasDerivAt_kern (k : ℕ) (w τ : ℝ) :
    HasDerivAt (fun τ => kern k τ w) (kern (k + 1) τ w) τ := by
  unfold kern
  have h := (((hasDerivAt_id' τ).mul_const w).add_const ((k : ℝ) * (π / 2))).cos
  have := h.const_mul (w ^ k)
  convert this using 1
  push_cast
  rw [show τ * w + ((k : ℝ) + 1) * (π / 2) = (τ * w + k * (π / 2)) + π / 2 by ring,
    Real.cos_add_pi_div_two]
  ring

theorem abs_kern_le {k : ℕ} {τ w : ℝ} (hw : w ∈ box a) : |kern k τ w| ≤ a ^ k := by
  unfold kern
  rw [abs_mul, abs_pow]
  have h1 := Real.abs_cos_le_one (τ * w + k * (π / 2))
  have h2 : |w| ^ k ≤ a ^ k := pow_le_pow_left₀ (abs_nonneg _) (abs_le_of_mem_box hw) _
  nlinarith [pow_nonneg (abs_nonneg w) k, abs_nonneg (Real.cos (τ * w + k * (π / 2)))]

/-- `ψₖ(τ) = ∫_I v(w) w^k cos(τw + kπ/2) dw`. -/
def ψ (v : L2Box a) (k : ℕ) (τ : ℝ) : ℝ := ∫ w in box a, v w * kern k τ w

theorem integrable_v (v : L2Box a) : Integrable (fun w => v w) (boxMeasure a) :=
  (Lp.memLp v).integrable (by norm_num)

theorem hasDerivAt_ψ (v : L2Box a) (k : ℕ) (τ : ℝ) :
    HasDerivAt (ψ v k) (ψ v (k + 1) τ) τ := by
  have hv := integrable_v v
  have hmeas : ∀ (j : ℕ) (x : ℝ), AEStronglyMeasurable (fun w => v w * kern j x w) (boxMeasure a) :=
    fun j x => (Lp.aestronglyMeasurable v).mul
      ((continuous_pow j).mul (Real.continuous_cos.comp
        ((continuous_const.mul continuous_id).add continuous_const))).aestronglyMeasurable
  have hbdd : ∀ (j : ℕ) (x : ℝ), ∀ᵐ w ∂(boxMeasure a), ‖v w * kern j x w‖ ≤ ‖v w‖ * a ^ j := by
    intro j x
    filter_upwards [ae_restrict_mem (measurableSet_box a)] with w hw
    rw [norm_mul, Real.norm_eq_abs (kern j x w)]
    exact mul_le_mul_of_nonneg_left (abs_kern_le hw) (norm_nonneg _)
  have hint : ∀ (j : ℕ) (x : ℝ), Integrable (fun w => v w * kern j x w) (boxMeasure a) := by
    intro j x
    refine Integrable.mono' (hv.norm.mul_const (a ^ j)) (hmeas j x) (hbdd j x)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := boxMeasure a)
    (F := fun x w => v w * kern k x w) (F' := fun x w => v w * kern (k + 1) x w) (x₀ := τ)
    (s := Set.univ) (bound := fun w => ‖v w‖ * a ^ (k + 1)) Filter.univ_mem
    (Filter.Eventually.of_forall fun x => hmeas k x) (hint k τ) (hmeas (k + 1) τ)
    (by
      filter_upwards [ae_restrict_mem (measurableSet_box a)] with w hw
      intro x _
      rw [norm_mul, Real.norm_eq_abs (kern (k + 1) x w)]
      exact mul_le_mul_of_nonneg_left (abs_kern_le hw) (norm_nonneg _))
    (hv.norm.mul_const _)
    (Filter.Eventually.of_forall fun w x _ => (hasDerivAt_kern k w x).const_mul (v w))
  exact key.2

theorem ψ_zero (v : L2Box a) (τ : ℝ) : ψ v 0 τ = ⟪v, cosLp a τ⟫ := by
  rw [inner_cosLp_eq_integral]
  unfold ψ kern
  simp

theorem iteratedDeriv_inner_cosLp (v : L2Box a) (k : ℕ) :
    iteratedDeriv k (fun τ => ⟪v, cosLp a τ⟫) = ψ v k := by
  have h0 : (fun τ => ⟪v, cosLp a τ⟫) = ψ v 0 := funext fun τ => (ψ_zero v τ).symm
  rw [h0]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext τ
    exact (hasDerivAt_ψ v k τ).deriv

theorem integral_box_pow (ha : 0 ≤ a) (k : ℕ) :
    ∫ w in box a, w ^ (2 * k) = 2 * a ^ (2 * k + 1) / (2 * (k : ℝ) + 1) := by
  have h := inner_monoLp ha k 0
  rw [inner_eq_integral] at h
  have hc : ∫ w in box a, (monoLp a k) w * (monoLp a 0) w = ∫ w in box a, w ^ (2 * k) := by
    refine integral_congr_ae ?_
    unfold monoLp
    filter_upwards [(memLp_of_continuous' (continuous_pow (2 * k))).coeFn_toLp,
      (memLp_of_continuous' (continuous_pow (2 * 0))).coeFn_toLp] with w h1 h2
    rw [h1, h2]; simp
  rw [← hc, h]; push_cast; ring_nf

/-- **Every derivative of `⟪v, cos(τ·)⟫` is bounded by `‖v‖·√(2a^{2k+1}/(2k+1))`.** -/
theorem abs_ψ_le (ha : 0 ≤ a) (v : L2Box a) (k : ℕ) (τ : ℝ) :
    |ψ v k τ| ≤ ‖v‖ * Real.sqrt (2 * a ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) := by
  have hm : MemLp (fun w => kern k τ w) 2 (boxMeasure a) :=
    memLp_of_continuous ((continuous_pow k).mul (Real.continuous_cos.comp
      ((continuous_const.mul continuous_id).add continuous_const))) (C := a ^ k)
      fun w hw => abs_kern_le hw
  have hψ : ψ v k τ = ⟪v, hm.toLp _⟫ := by
    rw [inner_eq_integral]; unfold ψ
    refine integral_congr_ae ?_
    filter_upwards [hm.coeFn_toLp] with w hw
    rw [hw]
  rw [hψ]
  refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [← Real.sqrt_sq (norm_nonneg (hm.toLp _)), norm_toLp_sq]
  apply Real.sqrt_le_sqrt
  rw [← integral_box_pow ha k]
  refine setIntegral_mono_on ?_ ?_ (measurableSet_box a) fun w hw => ?_
  · exact (hm.integrable_sq)
  · exact (continuous_pow (2 * k)).integrableOn_Icc
  · unfold kern
    rw [mul_pow, ← pow_mul, mul_comm k 2]
    have := Real.cos_sq_le_one (τ * w + k * (π / 2))
    have hp : 0 ≤ w ^ (2 * k) := by rw [pow_mul]; positivity
    nlinarith

/-- **The Legendre–cosine transform: every derivative, uniformly bounded.** -/
theorem abs_iteratedDeriv_g_le (ha : 0 < a) (i k : ℕ) (τ : ℝ) :
    |iteratedDeriv k (fun τ => ⟪legLp a i, cosLp a τ⟫) τ| ≤
      Real.sqrt (2 * a / (4 * (i : ℝ) + 1)) * Real.sqrt (2 * a ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) := by
  rw [iteratedDeriv_inner_cosLp]
  have hnorm : ‖legLp a i‖ = Real.sqrt (2 * a / (4 * (i : ℝ) + 1)) := by
    rw [norm_eq_sqrt_real_inner, inner_legLp_diag ha, if_pos rfl]
  rw [← hnorm]
  exact abs_ψ_le ha.le _ k τ

end
end RHClose.CosTransformDeriv

#print axioms RHClose.CosTransformDeriv.hasDerivAt_ψ
#print axioms RHClose.CosTransformDeriv.iteratedDeriv_inner_cosLp
#print axioms RHClose.CosTransformDeriv.abs_ψ_le
#print axioms RHClose.CosTransformDeriv.abs_iteratedDeriv_g_le
