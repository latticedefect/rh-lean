-- NEW statement (no source declaration): written 2026-10-29 for Gate A, plan dag/plans/2026-10-29_closing_shot.md
-- (Tom: "take a shot in lean ... just try it", "see if it compiles vs. these pencils"); statement only, by sorry.
-- Not generated: there is no source declaration; the plan holds the scratch proof compiled at 0df444a.
import Architect
import P2M.Util
import Solutions.S_RH_Shot_riemannZeta_ne_zero_of_real
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Nonvanishing

namespace RH.Shot

/-- **No exceptional (real) zero of ζ in (0, 1).** -/
@[blueprint "thm:shot-riemannzeta-ne-zero-of-real"]
theorem riemannZeta_ne_zero_of_real (σ : ℝ) (h0 : 0 < σ) (h1 : σ < 1) : riemannZeta (σ : ℂ) ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_Shot_riemannZeta_ne_zero_of_real.solution

end RH.Shot
