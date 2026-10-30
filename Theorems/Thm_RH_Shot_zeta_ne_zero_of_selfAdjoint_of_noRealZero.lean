-- NEW statement (no source declaration): written 2026-10-29 for Gate A, plan dag/plans/2026-10-29_closing_shot.md
-- (Tom: "take a shot in lean ... just try it", "see if it compiles vs. these pencils"); statement only, by sorry.
-- Not generated: there is no source declaration; the plan holds the scratch proof compiled at 0df444a.
import Architect
import P2M.Util
import Solutions.S_RH_Shot_zeta_ne_zero_of_selfAdjoint_of_noRealZero
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Nonvanishing

namespace RH.Shot

/-- **The closing argument, two inputs.** Self-adjointness (`hsa`: every zero of ζ right of the line has a real `ρ(1 − ρ)`)
and no real zero in `(1/2, 1)` give `riemannZeta s ≠ 0` for `Re s > 1/2`. -/
@[blueprint "thm:shot-zeta-ne-zero-of-selfadjoint-of-norealzero"]
theorem zeta_ne_zero_of_selfAdjoint_of_noRealZero
    (hsa : ∀ s : ℂ, riemannZeta s = 0 → 1 / 2 < s.re → (s * (1 - s)).im = 0)
    (hreal : ∀ σ : ℝ, 1 / 2 < σ → σ < 1 → riemannZeta (σ : ℂ) ≠ 0)
    (s : ℂ) (hs : 1 / 2 < s.re) : riemannZeta s ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_Shot_zeta_ne_zero_of_selfAdjoint_of_noRealZero.solution

end RH.Shot
