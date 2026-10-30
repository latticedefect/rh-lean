-- NEW statement (no source declaration): written 2026-10-29 for Gate A, plan dag/plans/2026-10-29_closing_shot.md
-- (Tom: "take a shot in lean ... just try it", "see if it compiles vs. these pencils"); statement only, by sorry.
-- Not generated: there is no source declaration; the plan holds the scratch proof compiled at 0df444a.
import Architect
import P2M.Util
import Solutions.S_RH_Shot_heckePoly_zero_re_eq_half
import Definitions.Def_RH_PhotonRenorm_HeckePoly
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

namespace RH.Shot

/-- **Local RH from the mechanism.** For `p > 1` and `a² < 4p`, every zero of the local Hecke factor lies on `Re s = 1/2`. -/
@[blueprint "thm:shot-heckepoly-zero-re-eq-half"]
theorem heckePoly_zero_re_eq_half (a : ℝ) (p : ℕ) (hp : 1 < p) (ha : a ^ 2 < 4 * p) (s : ℂ)
    (h : RH.PhotonRenorm.heckePoly a p s = 0) : s.re = 1 / 2 := by p2m_exact_reverting @P2MW.S_RH_Shot_heckePoly_zero_re_eq_half.solution

end RH.Shot
