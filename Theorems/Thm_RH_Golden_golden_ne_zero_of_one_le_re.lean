-- NEW statement (no source declaration): written 2026-10-29 for Gate A, plan dag/plans/2026-10-29_golden_closure.md
-- (Tom: "you know what you want to try in lean so do it"); the mathematics is H91/H92 of the hints register.
-- statement only, by sorry. Not generated: there is no source declaration; the plan holds the scratch proof compiled at 0df444a.
import Architect
import P2M.Util
import Solutions.S_RH_Golden_golden_ne_zero_of_one_le_re
import Definitions.Def_RH_Golden_Chi5

namespace RH.Golden

/-- **The golden closure on the edge.** `ζ(s) · L(χ₅, s) ≠ 0` for `Re s ≥ 1` (including `s = 1`, where Mathlib's
`riemannZeta 1` is a nonzero constant): the unconditional part of `GoldenRH`. -/
@[blueprint "thm:golden-ne-zero-of-one-le-re"]
theorem golden_ne_zero_of_one_le_re (s : ℂ) (hs : 1 ≤ s.re) :
    riemannZeta s * DirichletCharacter.LFunction chi5 s ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_Golden_golden_ne_zero_of_one_le_re.solution

end RH.Golden
