-- NEW statement (no source declaration): written 2026-10-29 for Gate A, plan dag/plans/2026-10-29_closing_shot.md §3
-- (Tom: "we have so much for HSA", "put it in lean it will work"); statement only, by sorry.
-- Not generated: there is no source declaration; the plan holds the scratch proof compiled at 0df444a.
import Architect
import P2M.Util
import Solutions.S_RH_Shot_zeta_ne_zero_of_tower
import Definitions.Def_RH_HilbertPolya_Tower
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace RH.Shot

/-- **Hilbert–Pólya on the repository's tower.** If every zero `ρ` of ζ right of the line is an eigenvalue `ρ(1 − ρ)` of
some level's self-adjoint operator `Tw.A k` (`RH.HilbertPolya.Tower`), then `riemannZeta s ≠ 0` for `Re s > 1/2`. -/
@[blueprint "thm:shot-zeta-ne-zero-of-tower"]
theorem zeta_ne_zero_of_tower {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (Tw : RH.HilbertPolya.Tower E)
    (hspec : ∀ s : ℂ, riemannZeta s = 0 → 1 / 2 < s.re →
      ∃ k : ℕ, ∃ v : E, v ≠ 0 ∧ Tw.A k v = (s * (1 - s)) • v)
    (s : ℂ) (hs : 1 / 2 < s.re) : riemannZeta s ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_Shot_zeta_ne_zero_of_tower.solution

end RH.Shot
