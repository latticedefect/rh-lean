import RHClose.LegendreCosTransform
import RHClose.CosTransformDeriv
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Brick 4d: `gᵢ` at half-width `a` is `a·Gᵢ(aτ)`, and `Gᵢ` is Lipschitz

`Gᵢ(u) = ⟪legLp 1 i, cos(u·)⟫` is the transform on the unit box. Both `⟪legLp a i, cos(τ·)⟫` and `a·Gᵢ(aτ)` lie within
the certified truncation (`LegendreCosTransform.abs_inner_legLp_cosLp_sub_le`) of the same power series
`2a ∑ₘ (−1)^m (aτ)^{2m}/(2m)! sᵢₘ`, and the tails `tailCos` tend to `0`, so **`⟪legLp a i, cos(τ·)⟫ = a·Gᵢ(aτ)`** for
`τ ≥ 0` (`inner_legLp_cosLp_scale`). With `|G'ᵢ| ≤ √(2/(4i+1))·√(2/3)` (`CosTransformDeriv.abs_ψ_le`, `a = 1`, `k = 1`):
**`|Gᵢ(u) − Gᵢ(v)| ≤ √(2/(4i+1))·√(2/3)·|u − v|`** (`abs_G_sub_le`). So a node value `gᵢ(τₙ)` at transcendental
`a = log(2.99)/2` reduces to `Gᵢ` at the rational `a₀τₙ`, at cost `a·√(2/(4i+1))·√(2/3)·τₙ|a − a₀|`.

Reuse: `LegendreCosTransform.abs_inner_legLp_cosLp_sub_le`, `CosTransformDeriv.hasDerivAt_ψ`, `ψ_zero`, `abs_ψ_le`,
`inner_legLp_diag`; Mathlib `FloorSemiring.tendsto_pow_div_factorial_atTop`, `norm_image_sub_le_of_norm_deriv_le`.
-/

namespace RHClose.LegendreCosScaling

open Filter Topology Finset RiemannHypothesis RiemannHypothesis.WindowL2 RiemannHypothesis.FiniteCertificate
open RHClose.LegendreBlock RHClose.LegendreCosTransform RHClose.CosTransformDeriv
open scoped RealInnerProductSpace Nat

noncomputable section

theorem tendsto_pow_two_mul_div_factorial (x : ℝ) :
    Tendsto (fun J : ℕ => x ^ (2 * J) / ((2 * J)! : ℝ)) atTop (𝓝 0) :=
  (FloorSemiring.tendsto_pow_div_factorial_atTop x).comp
    (tendsto_atTop_mono (fun J => show J ≤ 2 * J by omega) tendsto_id)

theorem tendsto_tailCos (a T : ℝ) : Tendsto (fun J => tailCos a T J) atTop (𝓝 0) := by
  unfold tailCos
  have h := ((tendsto_pow_two_mul_div_factorial (T * a)).const_mul 2).const_mul (Real.sqrt (2 * a))
  simp only [mul_zero] at h
  refine h.congr fun J => ?_
  ring

theorem eventually_hJ (x : ℝ) : ∀ᶠ J : ℕ in atTop, x ^ 2 ≤ ((2 * J + 1) * (2 * J + 2) : ℝ) / 2 := by
  filter_upwards [eventually_ge_atTop ⌈x ^ 2⌉₊] with J hJ
  have h1 : x ^ 2 ≤ (J : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hJ)
  have h2 : (0 : ℝ) ≤ J := J.cast_nonneg
  nlinarith

/-- **`gᵢ` at half-width `a` is `a·Gᵢ(aτ)`.** -/
theorem inner_legLp_cosLp_scale {a : ℝ} (ha : 0 < a) (i : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) :
    ⟪legLp a i, cosLp a τ⟫ = a * ⟪legLp 1 i, cosLp 1 (a * τ)⟫ := by
  set L := ⟪legLp a i, cosLp a τ⟫
  set R := ⟪legLp 1 i, cosLp 1 (a * τ)⟫
  set c1 := Real.sqrt (2 * a / (4 * (i : ℝ) + 1))
  set c2 := Real.sqrt (2 / (4 * (i : ℝ) + 1))
  have hε : Tendsto (fun J => c1 * tailCos a τ J + a * (c2 * tailCos 1 (a * τ) J)) atTop (𝓝 0) := by
    have := ((tendsto_tailCos a τ).const_mul c1).add (((tendsto_tailCos 1 (a * τ)).const_mul c2).const_mul a)
    simpa using this
  have hbound : ∀ᶠ J : ℕ in atTop, |L - a * R| ≤ c1 * tailCos a τ J + a * (c2 * tailCos 1 (a * τ) J) := by
    filter_upwards [eventually_hJ (τ * a)] with J hJ
    have hJ' : (a * τ * 1) ^ 2 ≤ ((2 * J + 1) * (2 * J + 2) : ℝ) / 2 := by
      rw [mul_one, mul_comm]; exact hJ
    have h1 := abs_inner_legLp_cosLp_sub_le ha hJ hτ le_rfl i
    have h2 := abs_inner_legLp_cosLp_sub_le one_pos hJ' (mul_nonneg ha.le hτ) le_rfl i
    simp only [one_mul, mul_one] at h2
    set S := ∑ m ∈ range J, (-1 : ℝ) ^ m * (a * τ) ^ (2 * m) / ((2 * m)! : ℝ) * legMoment i m
    have hsplit : L - a * R = (L - 2 * a * S) - a * (R - 2 * S) := by ring
    rw [hsplit]
    refine (abs_sub _ _).trans (add_le_add h1 ?_)
    rw [abs_mul, abs_of_pos ha]
    exact mul_le_mul_of_nonneg_left h2 ha.le
  have h0 : |L - a * R| ≤ 0 := ge_of_tendsto hε hbound
  have : L - a * R = 0 := abs_nonpos_iff.mp h0
  linarith

/-- **`Gᵢ` is Lipschitz with constant `√(2/(4i+1))·√(2/3)`.** -/
theorem abs_G_sub_le (i : ℕ) (u v : ℝ) :
    |⟪legLp 1 i, cosLp 1 u⟫ - ⟪legLp 1 i, cosLp 1 v⟫| ≤
      Real.sqrt (2 / (4 * (i : ℝ) + 1)) * Real.sqrt (2 / 3) * |u - v| := by
  set w := legLp (1 : ℝ) i
  have hfun : (fun τ => ⟪w, cosLp 1 τ⟫) = ψ w 0 := funext fun τ => (ψ_zero w τ).symm
  have hnorm : ‖w‖ = Real.sqrt (2 / (4 * (i : ℝ) + 1)) := by
    rw [norm_eq_sqrt_real_inner, inner_legLp_diag one_pos, if_pos rfl, mul_one]
  have hd : ∀ x ∈ (Set.univ : Set ℝ), DifferentiableAt ℝ (ψ w 0) x :=
    fun x _ => (hasDerivAt_ψ w 0 x).differentiableAt
  have hb : ∀ x ∈ (Set.univ : Set ℝ), ‖deriv (ψ w 0) x‖ ≤
      Real.sqrt (2 / (4 * (i : ℝ) + 1)) * Real.sqrt (2 / 3) := by
    intro x _
    rw [(hasDerivAt_ψ w 0 x).deriv, Real.norm_eq_abs, ← hnorm]
    have := abs_ψ_le zero_le_one w 1 x
    norm_num at this ⊢
    exact this
  have := Convex.norm_image_sub_le_of_norm_deriv_le hd hb convex_univ (Set.mem_univ v) (Set.mem_univ u)
  rw [← hfun] at this
  simpa [Real.norm_eq_abs] using this

end
end RHClose.LegendreCosScaling

#print axioms RHClose.LegendreCosScaling.tendsto_tailCos
#print axioms RHClose.LegendreCosScaling.inner_legLp_cosLp_scale
#print axioms RHClose.LegendreCosScaling.abs_G_sub_le
