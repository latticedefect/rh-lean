import Vendor.P2M.Definitions.Def_Kawahira_dynamics

/-!
# The nu functions of the Riemann zeta and xi functions

Following T. Kawahira, *The Riemann Hypothesis and Holomorphic Index in Complex Dynamics*,
Experimental Mathematics (2016), Sections 1, 4 and 4.4.
-/

namespace Kawahira

/-- A **non-trivial zero** of the Riemann zeta function: a zero of `ζ` which is not one of
the trivial zeros `-2, -4, -6, …`. -/
def IsNontrivialZero (s : ℂ) : Prop :=
  riemannZeta s = 0 ∧ ∀ n : ℕ, s ≠ -2 * (n + 1)

/-- The nu function of the Riemann zeta function, `ν_ζ (z) = z - ζ z / (z ζ' z)`. -/
noncomputable def nuZeta : ℂ → ℂ := nu riemannZeta

/-- The Riemann xi function in Kawahira's normalisation,
`ξ(z) = (1/2) z (1 - z) π^{-z/2} Γ(z/2) ζ(z)`, written here through the entire function
`Λ₀` so that the Lean definition is entire and has no removable singularities at `z = 0, 1`. -/
noncomputable def xi (z : ℂ) : ℂ := (z * (1 - z) * completedRiemannZeta₀ z - 1) / 2

/-- The nu function of the Riemann xi function, `ν_ξ (z) = z - ξ z / (z ξ' z)`. -/
noncomputable def nuXi : ℂ → ℂ := nu xi

/-- `ξ` agrees with `(1/2) z (1 - z) Λ(z)`, where `Λ(z) = π^{-z/2} Γ(z/2) ζ(z)` is the
completed zeta function, away from the two poles `z = 0` and `z = 1` of `Λ`. -/
theorem xi_eq_completed (z : ℂ) (h0 : z ≠ 0) (h1 : z ≠ 1) :
    xi z = z * (1 - z) / 2 * completedRiemannZeta z := by
  have h1' : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  rw [xi, completedRiemannZeta_eq]
  field_simp
  ring

/-- `ξ` is entire. -/
theorem differentiable_xi : Differentiable ℂ xi := by
  have h : Differentiable ℂ fun z : ℂ => z * (1 - z) * completedRiemannZeta₀ z - 1 :=
    ((differentiable_id.mul ((differentiable_const 1).sub differentiable_id)).mul
      differentiable_completedZeta₀).sub (differentiable_const 1)
  exact h.div_const 2

end Kawahira
