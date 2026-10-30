-- NEW statement (no source declaration): written 2026-10-29 for Gate A, plan dag/plans/2026-10-29_closing_shot.md
-- (Tom: "take a shot in lean ... just try it", "see if it compiles vs. these pencils"); statement only, by sorry.
-- Not generated: there is no source declaration; the plan holds the scratch proof compiled at 0df444a.
import Architect
import P2M.Util
import Solutions.S_RH_Shot_mul_one_sub_im_eq_zero_iff
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Nonvanishing

namespace RH.Shot

/-- **The self-adjoint eigenvalue `ρ(1 − ρ)` is real iff `ρ` is on the line or on the real axis.** -/
@[blueprint "thm:shot-mul-one-sub-im-eq-zero-iff"]
theorem mul_one_sub_im_eq_zero_iff (s : ℂ) : (s * (1 - s)).im = 0 ↔ s.re = 1 / 2 ∨ s.im = 0 := by p2m_exact_reverting @P2MW.S_RH_Shot_mul_one_sub_im_eq_zero_iff.solution

end RH.Shot
