import RHClose.LegendreBlock
import RiemannHypothesis.FiniteCertificate

/-!
# Brick 4b: the Legendre–cosine transforms `gᵢ(τ) = ⟪legLp i, cos(τ·)⟫` with a certified truncation

`⟪legLp i, monoLp m⟫ = 2a^{2m+1} sᵢₘ` with the rational `sᵢₘ = ∑ⱼ cᵢⱼ/(2j+2m+1)` (`inner_legLp_monoLp`; the powers of `a`
cancel), so the Taylor polynomial of `cos(τ·)` gives `⟪legLp i, taylorCosLp J τ⟫ = 2a ∑_{m<J} (−1)^m (aτ)^{2m}/(2m)! · sᵢₘ`
(`inner_legLp_taylorCosLp`), and Cauchy–Schwarz with `‖legLp i‖² = 2a/(4i+1)` (`LegendreBlock.inner_legLp_diag`) and
`FiniteCertificate.norm_cosLp_sub_taylor_le` bounds the rest (`abs_inner_legLp_cosLp_sub_le`). The only transcendental
input left is `aτ`.

Reuse: `LegendreBlock.legLp`, `legEvenCoeff`, `inner_monoLp`, `inner_legLp_diag`; `FiniteCertificate.monoLp`,
`taylorCosLp`, `cosPartial_eq_sum`, `tailCos`, `norm_cosLp_sub_taylor_le`.
-/

namespace RHClose.LegendreCosTransform

open Finset RiemannHypothesis RiemannHypothesis.WindowL2 RiemannHypothesis.FiniteCertificate
open RHClose.LegendreBlock Nat
open scoped RealInnerProductSpace

noncomputable section

variable {a : ℝ}

/-- The rational moment `sᵢₘ = ∑ⱼ cᵢⱼ/(2j+2m+1)`. -/
def legMoment (i m : ℕ) : ℝ :=
  ∑ j ∈ range (i + 1), legEvenCoeff i j / (2 * ((j : ℝ) + m) + 1)

theorem inner_legLp_monoLp (ha : 0 < a) (i m : ℕ) :
    ⟪legLp a i, monoLp a m⟫ = 2 * a ^ (2 * m + 1) * legMoment i m := by
  unfold legLp legMoment
  rw [sum_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left, inner_monoLp ha.le]
  have hane : a ≠ 0 := ha.ne'
  field_simp
  ring

/-- `taylorCosLp` as a combination of the even monomials (the expansion inside
`FiniteCertificate.taylorCosLp_mem`, stated on its own). -/
theorem taylorCosLp_eq_sum (a : ℝ) (J : ℕ) (τ : ℝ) :
    taylorCosLp a J τ = ∑ k ∈ range J, ((-1 : ℝ) ^ k * τ ^ (2 * k) / ((2 * k)! : ℝ)) • monoLp a k := by
  rw [← toLp_evenPoly_eq_sum]
  unfold taylorCosLp
  exact (MeasureTheory.MemLp.toLp_eq_toLp_iff _ _).mpr
    (Filter.Eventually.of_forall fun w => cosPartial_eq_sum J τ w)

/-- The Taylor part of `gᵢ(τ)`: a power series in `aτ` with rational coefficients. -/
theorem inner_legLp_taylorCosLp (ha : 0 < a) (i J : ℕ) (τ : ℝ) :
    ⟪legLp a i, taylorCosLp a J τ⟫ =
      2 * a * ∑ m ∈ range J, (-1 : ℝ) ^ m * (a * τ) ^ (2 * m) / ((2 * m)! : ℝ) * legMoment i m := by
  rw [taylorCosLp_eq_sum, inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [real_inner_smul_right, inner_legLp_monoLp ha, mul_pow]
  ring

/-- **`gᵢ(τ)` with a certified truncation error.** -/
theorem abs_inner_legLp_cosLp_sub_le (ha : 0 < a) {T : ℝ} {J : ℕ}
    (hJ : (T * a) ^ 2 ≤ ((2 * J + 1) * (2 * J + 2) : ℝ) / 2) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτT : τ ≤ T)
    (i : ℕ) :
    |⟪legLp a i, cosLp a τ⟫ -
        2 * a * ∑ m ∈ range J, (-1 : ℝ) ^ m * (a * τ) ^ (2 * m) / ((2 * m)! : ℝ) * legMoment i m| ≤
      Real.sqrt (2 * a / (4 * (i : ℝ) + 1)) * tailCos a T J := by
  rw [← inner_legLp_taylorCosLp ha, ← inner_sub_right]
  refine (abs_real_inner_le_norm _ _).trans ?_
  have hnorm : ‖legLp a i‖ = Real.sqrt (2 * a / (4 * (i : ℝ) + 1)) := by
    rw [norm_eq_sqrt_real_inner, inner_legLp_diag ha, if_pos rfl]
  rw [hnorm]
  exact mul_le_mul_of_nonneg_left (norm_cosLp_sub_taylor_le ha.le hJ hτ0 hτT) (Real.sqrt_nonneg _)

/-- `taylorCoshLp` as a combination of the even monomials. -/
theorem taylorCoshLp_eq_sum (a : ℝ) (J : ℕ) :
    taylorCoshLp a J = ∑ k ∈ range J, ((1 / 2 : ℝ) ^ (2 * k) / ((2 * k)! : ℝ)) • monoLp a k := by
  rw [← toLp_evenPoly_eq_sum]
  unfold taylorCoshLp
  exact (MeasureTheory.MemLp.toLp_eq_toLp_iff _ _).mpr
    (Filter.Eventually.of_forall fun w => coshPartial_eq_sum J w)

theorem inner_legLp_taylorCoshLp (ha : 0 < a) (i J : ℕ) :
    ⟪legLp a i, taylorCoshLp a J⟫ =
      2 * a * ∑ m ∈ range J, (a / 2) ^ (2 * m) / ((2 * m)! : ℝ) * legMoment i m := by
  rw [taylorCoshLp_eq_sum, inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [real_inner_smul_right, inner_legLp_monoLp ha]
  simp only [div_pow, one_pow]
  ring

/-- **`hᵢ = ⟪legLp i, cosh(·/2)⟫` with a certified truncation error.** -/
theorem abs_inner_legLp_coshLp_sub_le (ha : 0 < a) {J : ℕ}
    (hJh : (a / 2) ^ 2 ≤ ((2 * J + 1) * (2 * J + 2) : ℝ) / 2) (i : ℕ) :
    |⟪legLp a i, coshLp a⟫ -
        2 * a * ∑ m ∈ range J, (a / 2) ^ (2 * m) / ((2 * m)! : ℝ) * legMoment i m| ≤
      Real.sqrt (2 * a / (4 * (i : ℝ) + 1)) * tailCosh a J := by
  rw [← inner_legLp_taylorCoshLp ha, ← inner_sub_right]
  refine (abs_real_inner_le_norm _ _).trans ?_
  have hnorm : ‖legLp a i‖ = Real.sqrt (2 * a / (4 * (i : ℝ) + 1)) := by
    rw [norm_eq_sqrt_real_inner, inner_legLp_diag ha, if_pos rfl]
  rw [hnorm]
  exact mul_le_mul_of_nonneg_left (norm_coshLp_sub_taylor_le ha.le hJh) (Real.sqrt_nonneg _)

end
end RHClose.LegendreCosTransform

#print axioms RHClose.LegendreCosTransform.inner_legLp_monoLp
#print axioms RHClose.LegendreCosTransform.inner_legLp_taylorCosLp
#print axioms RHClose.LegendreCosTransform.abs_inner_legLp_cosLp_sub_le
#print axioms RHClose.LegendreCosTransform.abs_inner_legLp_coshLp_sub_le
