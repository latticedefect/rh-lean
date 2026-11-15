-- GENERATED statement from intake/raw/plans_2026-11-14/sections/SectionsGrassmann.lean@08e372a9 (whole file; commit 08e372a9, plans 2026-11-14/sections: SectionsGrassmann) :: RH.Sections.grass_periodized_eq
-- (intake copy intake/raw/plans_2026-11-14/sections/SectionsGrassmann.lean; laid out at the pin as module Plans.Nov14.SectionsGrassmann = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Sections_grass_periodized_eq
import Definitions.Def_U63_SectionsGrassmann
import Definitions.Def_RH_BerryKeating_Theta
import Definitions.Def_RH_Thesis_Throat_Dilate
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.Sections

noncomputable section
open MeasureTheory RH.Thesis.Throat RH.BerryKeating RH.BerryKeating.Theta

/-- **The determinant returns the ground state plus the unsieved tail:** `grass S P₀ (u) = ξ(u) + roughTail S u`. -/
@[blueprint "thm:rh-sections-grass-periodized-eq"]
theorem grass_periodized_eq (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) {u : ℝ} (hu : 0 < u) :
    grass S periodized u = xi u + roughTail S u := by p2m_exact_reverting @P2MW.S_RH_Sections_grass_periodized_eq.solution

end

end RH.Sections
