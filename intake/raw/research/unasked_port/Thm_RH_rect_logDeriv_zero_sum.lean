-- theorem_name: RH.rect_logDeriv_zero_sum   (module slug Thm_RH_rect_logDeriv_zero_sum)
-- Tier: Theorem (not in Mathlib). The argument principle for an entire function on a rectangle:
-- (2πi)⁻¹ ∮_{∂R} h · f'/f = Σ_{ρ ∈ R, f ρ = 0} ord_ρ(f) · h(ρ), for f ≢ 0 zero-free on ∂R and h differentiable on R.
import Definitions.Def_RH_Rect

open Complex in
theorem RH.rect_logDeriv_zero_sum {f h : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hf0 : ∃ s, f s ≠ 0) {z w : ℂ} (hre : z.re ≤ w.re)
    (him : z.im ≤ w.im) (hbd : ∀ s ∈ RH.bdry z w, f s ≠ 0)
    (hh : ∀ x ∈ RH.rect z w, DifferentiableAt ℂ h x) :
    (2 * Real.pi * I)⁻¹ * RH.rectIntegral (fun s => h s * logDeriv f s) z w =
      ∑ ρ ∈ (RH.finite_zeros_rect hf hf0 z w).toFinset, (analyticOrderNatAt f ρ : ℂ) * h ρ := by sorry
