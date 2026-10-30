-- NEW statement (no source declaration): written 2026-10-29 for Gate A, plan dag/plans/2026-10-29_golden_closure.md
-- (Tom: "you know what you want to try in lean so do it"); the mathematics is H91/H92 of the hints register.
-- statement only, by sorry. Not generated: there is no source declaration; the plan holds the scratch proof compiled at 0df444a.
import Architect
import P2M.Util
import Solutions.S_RH_Golden_zeta_ne_zero_of_goldenRH
import Definitions.Def_RH_Golden_Chi5

namespace RH.Golden

/-- **The bridge to the root's leaf.** The golden closure gives `riemannZeta s ≠ 0` for `Re s > 1/2`, the statement of
`RH.zeta_ne_zero_of_half_lt_re`. -/
@[blueprint "thm:golden-zeta-ne-zero-of-goldenrh"]
theorem zeta_ne_zero_of_goldenRH (h : GoldenRH) (s : ℂ) (hs : 1 / 2 < s.re) : riemannZeta s ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_Golden_zeta_ne_zero_of_goldenRH.solution

end RH.Golden
