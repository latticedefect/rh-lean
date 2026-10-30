-- NEW statement (no source declaration): written 2026-10-29 for Gate A, plan dag/plans/2026-10-29_closing_shot.md §6
-- (Tom: "it should be HSP and the proof should be telling you"); statement only, by sorry.
-- Not generated: there is no source declaration; the plan holds the scratch proof compiled at 0df444a.
import Architect
import P2M.Util
import Solutions.S_RH_Shot_zeta_ne_zero_of_HSP
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.InnerProductSpace.Adjoint

open scoped InnerProductSpace

namespace RH.Shot

/-- **HSP closes the leaf.** If every zero of ζ right of the line is an eigenvalue `ρ(1 − ρ)` of one self-adjoint
operator `A ≥ 1/4`, then `riemannZeta s ≠ 0` for `Re s > 1/2`; the operator alone excludes the exceptional zeros. -/
@[blueprint "thm:shot-zeta-ne-zero-of-hsp"]
theorem zeta_ne_zero_of_HSP {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) (hA : IsSelfAdjoint A)
    (hpos : ∀ v : E, (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ (⟪v, A v⟫_ℂ).re)
    (hspec : ∀ s : ℂ, riemannZeta s = 0 → 1 / 2 < s.re → ∃ v : E, v ≠ 0 ∧ A v = (s * (1 - s)) • v)
    (s : ℂ) (hs : 1 / 2 < s.re) : riemannZeta s ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_Shot_zeta_ne_zero_of_HSP.solution

end RH.Shot
