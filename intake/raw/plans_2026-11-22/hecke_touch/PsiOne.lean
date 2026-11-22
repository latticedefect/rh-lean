import RH_SmoothedPsi

/-!
# The prime sum's first primitive under GRH

`Ψ₁(χ, u) = ∫₁^u ψ₀(χ, w) dw`. Summing the front-averaged bound `RH.SmoothedPsi.avgPsi_grh_bound` over the dyadic windows
`[u/2^{k+1}, u/2^k]` gives `Ψ₁(χ, u) = O(u^{3/2})` under GRH. The twisted prime sums at every height reduce to this bound by
integrating by parts (`RH.TwistedPsi`).
-/

set_option autoImplicit false

namespace RH.PsiOne

/-- The first primitive of the prime sum, `Ψ₁(χ, u) = ∫₁^u ψ₀(χ, w) dw`. -/
noncomputable def psiOne {q : ℕ} (χ : DirichletCharacter ℂ q) (u : ℝ) : ℂ :=
  ∫ w in (1 : ℝ)..u, Formalism.MainNotions.GlobalTheoryTheory.psi0 χ w

/-- **Under GRH `Ψ₁(χ, u) = O(u^{3/2})`**: for a primitive `χ` with GRH there is `K` with `|Ψ₁(χ, u)| ≤ K u^{3/2}` for all
`u ≥ 1`. On the deep RH route: the one bound the twisted sums at every height need. -/
theorem psiOne_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hG : RH.ExplicitPull.GRHChi χ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : ℝ, 1 ≤ u → ‖psiOne χ u‖ ≤ K * u ^ ((3 : ℝ) / 2) := by
  sorry

end RH.PsiOne
