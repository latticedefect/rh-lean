-- NEW statement (no source declaration): written 2026-10-29 for Gate A, plan dag/plans/2026-10-29_closing_shot.md §6
-- (Tom: "it should be HSP and the proof should be telling you"); statement only, by sorry.
-- Not generated: there is no source declaration; the plan holds the scratch proof compiled at 0df444a.
import Architect
import P2M.Util
import Solutions.S_RH_Shot_re_eq_half_of_eigen_of_ge_quarter
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.InnerProductSpace.Adjoint

open scoped InnerProductSpace

namespace RH.Shot

/-- **The mechanism.** If `A` is self-adjoint and `A ≥ 1/4` (`⟪v, A v⟫ ≥ ‖v‖²/4`), and `ρ(1 − ρ)` is an eigenvalue of `A`,
then `Re ρ = 1/2`: self-adjointness makes `ρ(1 − ρ)` real (line or real axis), and `A ≥ 1/4` removes the real axis,
where `ρ(1 − ρ) = σ(1 − σ) < 1/4`. -/
@[blueprint "thm:shot-re-eq-half-of-eigen-of-ge-quarter"]
theorem re_eq_half_of_eigen_of_ge_quarter {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) (hA : IsSelfAdjoint A)
    (hpos : ∀ v : E, (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ (⟪v, A v⟫_ℂ).re)
    (ρ : ℂ) {v : E} (hv : v ≠ 0) (hAv : A v = (ρ * (1 - ρ)) • v) : ρ.re = 1 / 2 := by p2m_exact_reverting @P2MW.S_RH_Shot_re_eq_half_of_eigen_of_ge_quarter.solution

end RH.Shot
