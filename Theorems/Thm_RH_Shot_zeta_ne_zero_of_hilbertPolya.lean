-- NEW statement (no source declaration): written 2026-10-29 for Gate A, plan dag/plans/2026-10-29_closing_shot.md §3
-- (Tom: "we have so much for HSA", "put it in lean it will work"); statement only, by sorry.
-- Not generated: there is no source declaration; the plan holds the scratch proof compiled at 0df444a.
import Architect
import P2M.Util
import Solutions.S_RH_Shot_zeta_ne_zero_of_hilbertPolya
import Definitions.Def_RH_HilbertPolya_Tower
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace RH.Shot

/-- **Hilbert–Pólya, with an operator.** If a self-adjoint operator `A` has, for every zero `ρ` of ζ right of the line,
an eigenvector with eigenvalue `ρ(1 − ρ)`, then `riemannZeta s ≠ 0` for `Re s > 1/2`. -/
@[blueprint "thm:shot-zeta-ne-zero-of-hilbertpolya"]
theorem zeta_ne_zero_of_hilbertPolya {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) (hA : IsSelfAdjoint A)
    (hspec : ∀ s : ℂ, riemannZeta s = 0 → 1 / 2 < s.re → ∃ v : E, v ≠ 0 ∧ A v = (s * (1 - s)) • v)
    (s : ℂ) (hs : 1 / 2 < s.re) : riemannZeta s ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_Shot_zeta_ne_zero_of_hilbertPolya.solution

end RH.Shot
