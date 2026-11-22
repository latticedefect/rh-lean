import RH_ExplicitPull
import Development.AbelianVarietyTheory.Proofs.GlobalInterpolation.ZeroCountHolds
import Development.AbelianVarietyTheory.Proofs.IwasawaDecomposition.SumIndicatorLeZsumR

/-!
# Under GRH the zeros' `Σ 1/(|ρ| |ρ + 1|)` is bounded at every height

The outside tree counts the zeros of `L(s, χ)` in unit windows (`GlobalTheory.Mem.An.zeroCount_holds`: at most
`C log(q(|t| + 2))` with multiplicity in `|Im ρ − t| ≤ 1`). Splitting the zeros by the windows at heights `±k` as its
`zsumR_recip_le` does, but with weight `1/k²` instead of `1/k`, makes the sum converge. Under GRH every zero has `|ρ| ≥ ½`
and `|ρ + 1| ≥ 3/2`, which handles the zeros of height at most 1.
-/

set_option autoImplicit false

namespace RH.ZeroSq

open GlobalTheory.Mem.An

/-- **The zeros' `Σ 1/(|ρ| |ρ + 1|)` is bounded uniformly in the height under GRH**: for every primitive `χ` mod `q` with
GRH and every height `T ≥ 0`, `Σ_{|γ| ≤ T} 1/(|ρ| |ρ + 1|) ≤ C (log(3q) + 1)`. On the deep RH route: what makes the
front-averaged prime sum's zero sum converge. -/
theorem zsumR_recip_sq_le : ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    RH.ExplicitPull.GRHChi χ → ∀ T : ℝ, 0 ≤ T →
      zsumR χ 0 T (fun ρ => 1 / (‖ρ‖ * ‖ρ + 1‖)) ≤ C * (Real.log (3 * q) + 1) := by
  sorry

end RH.ZeroSq
