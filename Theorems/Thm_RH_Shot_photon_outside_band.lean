-- NEW statement (no source declaration): written 2026-10-29 for Gate A, plan dag/plans/2026-10-29_closing_shot.md
-- (Tom: "take a shot in lean ... just try it", "see if it compiles vs. these pencils"); statement only, by sorry.
-- Not generated: there is no source declaration; the plan holds the scratch proof compiled at 0df444a.
import Architect
import Definitions.Def_RH_PhotonRenorm_HeckePoly
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

namespace RH.Shot

/-- **The photon is the exceptional case:** the Eisenstein eigenvalue `p + 1` is never strictly inside the band. -/
@[blueprint "thm:shot-photon-outside-band"]
theorem photon_outside_band (p : ℕ) : 4 * (p : ℝ) ≤ ((p : ℝ) + 1) ^ 2 := by sorry

end RH.Shot
