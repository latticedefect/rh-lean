-- NEW statement (no source declaration): written 2026-10-29 for Gate A, plan dag/plans/2026-10-29_closing_shot.md
-- (Tom: "take a shot in lean ... just try it", "see if it compiles vs. these pencils"); statement only, by sorry.
-- Not generated: there is no source declaration; the plan holds the scratch proof compiled at 0df444a.
import Architect
import P2M.Util
import Solutions.S_RH_Shot_zeta_ne_zero_of_selfAdjoint
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Nonvanishing

namespace RH.Shot

/-- **The shot: the root's leaf from self-adjointness alone.** If every zero of ζ right of the line has a real
self-adjoint eigenvalue `ρ(1 − ρ)`, then `riemannZeta s ≠ 0` for `Re s > 1/2` (the statement of
`RH.zeta_ne_zero_of_half_lt_re`). The exceptional real zeros are excluded unconditionally. -/
@[blueprint "thm:shot-zeta-ne-zero-of-selfadjoint"]
theorem zeta_ne_zero_of_selfAdjoint
    (hsa : ∀ s : ℂ, riemannZeta s = 0 → 1 / 2 < s.re → (s * (1 - s)).im = 0)
    (s : ℂ) (hs : 1 / 2 < s.re) : riemannZeta s ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_Shot_zeta_ne_zero_of_selfAdjoint.solution

end RH.Shot
