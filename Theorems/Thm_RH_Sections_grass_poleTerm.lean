-- GENERATED statement from intake/raw/plans_2026-11-14/sections/SectionsGrassmann.lean@08e372a9 (whole file; commit 08e372a9, plans 2026-11-14/sections: SectionsGrassmann) :: RH.Sections.grass_poleTerm
-- (intake copy intake/raw/plans_2026-11-14/sections/SectionsGrassmann.lean; laid out at the pin as module Plans.Nov14.SectionsGrassmann = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Sections_grass_poleTerm
import Definitions.Def_U63_SectionsGrassmann
import Definitions.Def_RH_BerryKeating_Theta
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.Sections

noncomputable section
open MeasureTheory RH.Thesis.Throat RH.BerryKeating RH.BerryKeating.Theta

/-- On the pole term the determinant is the scalar `∏_{p ∈ S}(1 − 1/p)`. -/
@[blueprint "thm:rh-sections-grass-poleterm"]
theorem grass_poleTerm (S : Finset ℕ) (u : ℝ) :
    grass S poleTerm u = poleTerm u * ∏ p ∈ S, (1 - ((p : ℝ))⁻¹) := by p2m_exact_reverting @P2MW.S_RH_Sections_grass_poleTerm.solution

end

end RH.Sections
