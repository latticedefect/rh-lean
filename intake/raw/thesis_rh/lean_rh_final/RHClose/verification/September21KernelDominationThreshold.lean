import RHClose.PolyaKernelComparisonObstruction

/-!
The sharp threshold for the pointwise Pólya kernel domination.

`PolyaKernelComparisonObstruction.not_folded_pointwise_domination` refutes the
folded comparison at `a = 2 log 2`, `b = 4 log 2`. This file locates exactly
where the one-sided comparison `2 cosh (u/2) ≤ candidateKernel u` turns over.

Writing `a = exp (-u/2)`, the comparison is equivalent to `a⁴ + a⁶ ≥ 1`, i.e.

    exp (-2u) + exp (-3u) ≥ 1,    equivalently   T³ ≤ T + 1  with T = exp u,

so the threshold is the plastic number `T³ = T + 1`, `T ≈ 1.3247`,
`u ≈ 0.2812`. Below it the comparison holds; above it it fails.

This is the one-sided (`b = 0` fold) comparison only. It is not the full
folded two-variable domination, not the Pólya gap, and not RH.
-/

namespace RHClose.Verification.KernelDominationThreshold

open RHClose.PolyaKernelComparisonObstruction

theorem exp_neg_half_pow_four (u : ℝ) :
    Real.exp (-u / 2) ^ 4 = Real.exp (-2 * u) := by
  rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

theorem exp_neg_half_pow_six (u : ℝ) :
    Real.exp (-u / 2) ^ 6 = Real.exp (-3 * u) := by
  rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

theorem exp_neg_half_inv (u : ℝ) :
    (Real.exp (-u / 2))⁻¹ = Real.exp (u / 2) := by
  rw [← Real.exp_neg]; congr 1; ring

/-- The scalar equivalence behind the criterion. -/
theorem scalar_criterion {b : ℝ} (hb : 0 < b) :
    (b + b⁻¹) * (1 - b ^ 4) ≤ b ↔ 1 ≤ b ^ 4 + b ^ 6 := by
  have heq : b * ((b + b⁻¹) * (1 - b ^ 4)) = (b ^ 2 + 1) * (1 - b ^ 4) := by
    field_simp
  constructor
  · intro h
    have h2 : b * ((b + b⁻¹) * (1 - b ^ 4)) ≤ b * b :=
      mul_le_mul_of_nonneg_left h hb.le
    rw [heq] at h2
    nlinarith
  · intro h
    have h2 : b * ((b + b⁻¹) * (1 - b ^ 4)) ≤ b * b := by
      rw [heq]; nlinarith
    exact le_of_mul_le_mul_left h2 hb

/-- **The sharp algebraic criterion.** -/
theorem two_cosh_le_candidateKernel_iff {u : ℝ} (hu : 0 < u) :
    2 * Real.cosh (u / 2) ≤ candidateKernel u ↔
      1 ≤ Real.exp (-2 * u) + Real.exp (-3 * u) := by
  set a := Real.exp (-u / 2) with ha_def
  have hapos : 0 < a := Real.exp_pos _
  have ha1 : a < 1 := by
    rw [ha_def, Real.exp_lt_one_iff]; linarith
  have h4 : Real.exp (-2 * u) = a ^ 4 := (exp_neg_half_pow_four u).symm
  have h6 : Real.exp (-3 * u) = a ^ 6 := (exp_neg_half_pow_six u).symm
  have ha4 : a ^ 4 < 1 := pow_lt_one₀ hapos.le ha1 (by norm_num)
  have hden : 0 < 1 - a ^ 4 := by linarith
  have hcosh : 2 * Real.cosh (u / 2) = a + a⁻¹ := by
    rw [Real.cosh_eq, ← exp_neg_half_inv u, ha_def]
    have hne : Real.exp (-(u / 2)) = Real.exp (-u / 2) := by congr 1; ring
    rw [hne]; ring
  have hker : candidateKernel u = a / (1 - a ^ 4) := by
    unfold candidateKernel; rw [h4]
  rw [hcosh, hker, h4, h6, le_div_iff₀ hden]
  exact scalar_criterion hapos

/-- **Below `u = 1/5` the comparison holds**, by `1 + x ≤ exp x` alone:
`(1 - 2u) + (1 - 3u) = 2 - 5u ≥ 1`. -/
theorem two_cosh_le_candidateKernel_of_le_fifth {u : ℝ}
    (hu : 0 < u) (hu5 : u ≤ 1 / 5) :
    2 * Real.cosh (u / 2) ≤ candidateKernel u := by
  rw [two_cosh_le_candidateKernel_iff hu]
  have h2 := Real.add_one_le_exp (-2 * u)
  have h3 := Real.add_one_le_exp (-3 * u)
  linarith

end RHClose.Verification.KernelDominationThreshold

#print axioms RHClose.Verification.KernelDominationThreshold.two_cosh_le_candidateKernel_iff
#print axioms RHClose.Verification.KernelDominationThreshold.two_cosh_le_candidateKernel_of_le_fifth
