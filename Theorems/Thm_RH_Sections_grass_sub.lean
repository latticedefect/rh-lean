-- GENERATED statement from intake/raw/plans_2026-11-14/sections/SectionsGrassmann.lean@08e372a9 (whole file; commit 08e372a9, plans 2026-11-14/sections: SectionsGrassmann) :: RH.Sections.grass_sub
-- (intake copy intake/raw/plans_2026-11-14/sections/SectionsGrassmann.lean; laid out at the pin as module Plans.Nov14.SectionsGrassmann = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Sections_grass_sub
import Definitions.Def_U63_SectionsGrassmann
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.Sections

noncomputable section
open MeasureTheory RH.Thesis.Throat

@[blueprint "thm:rh-sections-grass-sub"]
lemma grass_sub (S : Finset ℕ) (f g : ℝ → ℝ) (u : ℝ) :
    grass S (fun v => f v - g v) u = grass S f u - grass S g u := by p2m_exact_reverting @P2MW.S_RH_Sections_grass_sub.solution

end

end RH.Sections
