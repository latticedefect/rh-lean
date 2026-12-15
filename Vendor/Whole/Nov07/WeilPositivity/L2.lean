-- MOVED from intake/raw/plans_2026-11-07/weil_positivity/L2.lean@b75b7a677 (whole file, raw).
import Mathlib

/-- The Weil step: if `F` scales the norm by `√ℓ` and `T = F + F†`, then `|⟪x, T x⟫| ≤ 2 √ℓ ‖x‖²`. -/
theorem norm_inner_le_of_eq_add_adjoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (F : E →L[ℂ] E) {ℓ : ℝ} (hF : ∀ x, ‖F x‖ = Real.sqrt ℓ * ‖x‖) (x : E) :
    ‖inner ℂ x ((F + ContinuousLinearMap.adjoint F) x)‖ ≤ 2 * Real.sqrt ℓ * ‖x‖ ^ 2 := by
  have h1 : inner ℂ x ((ContinuousLinearMap.adjoint F) x) = starRingEnd ℂ (inner ℂ x (F x)) := by
    rw [ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]
  rw [ContinuousLinearMap.add_apply, inner_add_right, h1]
  calc ‖inner ℂ x (F x) + starRingEnd ℂ (inner ℂ x (F x))‖
      ≤ ‖inner ℂ x (F x)‖ + ‖starRingEnd ℂ (inner ℂ x (F x))‖ := norm_add_le _ _
    _ = 2 * ‖inner ℂ x (F x)‖ := by rw [RCLike.norm_conj]; ring
    _ ≤ 2 * (‖x‖ * ‖F x‖) := by gcongr; exact norm_inner_le_norm x (F x)
    _ = 2 * Real.sqrt ℓ * ‖x‖ ^ 2 := by rw [hF]; ring

#print axioms norm_inner_le_of_eq_add_adjoint
