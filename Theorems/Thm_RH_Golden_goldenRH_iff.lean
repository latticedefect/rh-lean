-- NEW statement (no source declaration): written 2026-10-29 for Gate A, plan dag/plans/2026-10-29_golden_closure.md
-- (Tom: "you know what you want to try in lean so do it"); the mathematics is H91/H92 of the hints register.
-- statement only, by sorry. Not generated: there is no source declaration; the plan holds the scratch proof compiled at 0df444a.
import Architect
import P2M.Util
import Solutions.S_RH_Golden_goldenRH_iff
import Definitions.Def_RH_Golden_Chi5

namespace RH.Golden

/-- `GoldenRH` is exactly RH for `ζ` on the half-plane together with GRH for `χ₅` on the half-plane. -/
@[blueprint "thm:golden-goldenrh-iff"]
theorem goldenRH_iff : GoldenRH ↔ (∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0) ∧
    (∀ s : ℂ, 1 / 2 < s.re → DirichletCharacter.LFunction chi5 s ≠ 0) := by p2m_exact_reverting @P2MW.S_RH_Golden_goldenRH_iff.solution

end RH.Golden
