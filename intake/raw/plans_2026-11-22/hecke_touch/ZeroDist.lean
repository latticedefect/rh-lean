import RH_ZeroSq

/-!
# Two tools for the Euler product at `½ + it`: the zeros seen from the height `t`, and one oscillating integral

Under GRH a zero is `ρ = ½ + iγ`. At the point `s = ½ + it`, `u^ρ · u^{−s−1} = u^{i(γ − t) − 1}`, so each zero enters the
Euler product's integral through `∫ u^{iα − 1} (s/log u + 1/log² u) du` with `α = γ − t`. That integral is at most
`(4|s| + 4)/(|α| log A)` from `A` on (`dirichlet_integral_bound`). With `L(s, χ) ≠ 0` no zero has `γ = t`, and
`Σ 1/(|ρ| |γ − t|)` is bounded at every height (`zsumR_recip_dist_le`, from `RH.ZeroSq.zsumR_recip_sq_le` and the window count).
-/

set_option autoImplicit false

namespace RH.ZeroDist

open GlobalTheory.Mem.An

/-- The point `s = ½ + it` of the critical line. -/
noncomputable def sPt (t : ℝ) : ℂ := 1 / 2 + (t : ℂ) * Complex.I

/-- **The zeros seen from the height `t`**: for a primitive `χ` with GRH and `L(½ + it, χ) ≠ 0`, the sum
`Σ_{|γ| ≤ T} 1/(|ρ| |γ − t|)` is bounded uniformly in `T`. On the deep RH route: what makes the Euler product's zero sum
converge. -/
theorem zsumR_recip_dist_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hG : RH.ExplicitPull.GRHChi χ) (t : ℝ) (hz : DirichletCharacter.LFunction χ (sPt t) ≠ 0) :
    ∃ Z : ℝ, 0 ≤ Z ∧ ∀ T : ℝ, 0 ≤ T → zsumR χ 0 T (fun ρ => 1 / (‖ρ‖ * |ρ.im - t|)) ≤ Z := by
  sorry

/-- **One oscillating integral**: for real `α ≠ 0` and `3 ≤ A ≤ B`,
`|∫_A^B u^{iα − 1} (s/log u + 1/log² u) du| ≤ (4|s| + 4)/(|α| log A)`. -/
theorem dirichlet_integral_bound (α : ℝ) (hα : α ≠ 0) (s : ℂ) {A B : ℝ} (hA : 3 ≤ A) (hAB : A ≤ B) :
    ‖∫ u in A..B, (u : ℂ) ^ ((α : ℂ) * Complex.I - 1) * (s / (Real.log u : ℂ) + 1 / (Real.log u : ℂ) ^ 2)‖ ≤
      (4 * ‖s‖ + 4) / (|α| * Real.log A) := by
  sorry

end RH.ZeroDist
