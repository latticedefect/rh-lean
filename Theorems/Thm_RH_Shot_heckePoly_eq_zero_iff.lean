-- NEW statement (no source declaration): written 2026-10-29 for Gate A, plan dag/plans/2026-10-29_closing_shot.md
-- (Tom: "take a shot in lean ... just try it", "see if it compiles vs. these pencils"); statement only, by sorry.
-- Not generated: there is no source declaration; the plan holds the scratch proof compiled at 0df444a.
import Architect
import P2M.Util
import Solutions.S_RH_Shot_heckePoly_eq_zero_iff
import Definitions.Def_RH_PhotonRenorm_HeckePoly
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

namespace RH.Shot

/-- **The pencil is the walk.** For `p > 0`: the local Hecke factor `1 − a p^{−s} + p p^{−2s}` vanishes iff
`p^s + p^{1−s} = a`. -/
@[blueprint "thm:shot-heckepoly-eq-zero-iff"]
theorem heckePoly_eq_zero_iff (a : ℝ) (p : ℕ) (hp : 0 < p) (s : ℂ) :
    RH.PhotonRenorm.heckePoly a p s = 0 ↔ (p : ℂ) ^ s + (p : ℂ) ^ (1 - s) = a := by p2m_exact_reverting @P2MW.S_RH_Shot_heckePoly_eq_zero_iff.solution

end RH.Shot
