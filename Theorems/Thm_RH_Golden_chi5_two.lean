-- NEW statement (no source declaration): written 2026-10-29 for Gate A, plan dag/plans/2026-10-29_golden_closure.md
-- (Tom: "you know what you want to try in lean so do it"); the mathematics is H91/H92 of the hints register.
-- statement only, by sorry. Not generated: there is no source declaration; the plan holds the scratch proof compiled at 0df444a.
import Architect
import P2M.Util
import Solutions.S_RH_Golden_chi5_two
import Definitions.Def_RH_Golden_Chi5

namespace RH.Golden

/-- `χ₅(2) = −1`: 2 is not a square mod 5 (so 2 is inert in `ℚ(√5)`). -/
@[blueprint "thm:golden-chi5-two"]
theorem chi5_two : chi5 (2 : ZMod 5) = -1 := by p2m_exact_reverting @P2MW.S_RH_Golden_chi5_two.solution

end RH.Golden
