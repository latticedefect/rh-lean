-- GENERATED statement from intake/raw/plans_2026-11-14/sections/SectionsGrassmann.lean@08e372a9 (whole file; commit 08e372a9, plans 2026-11-14/sections: SectionsGrassmann) :: RH.Sections.xi_nonneg
-- (intake copy intake/raw/plans_2026-11-14/sections/SectionsGrassmann.lean; laid out at the pin as module Plans.Nov14.SectionsGrassmann = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Sections_xi_nonneg
import Definitions.Def_RH_Thesis_Throat_Dilate
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.Sections

noncomputable section
open MeasureTheory RH.Thesis.Throat

@[blueprint "thm:rh-sections-xi-nonneg"]
lemma xi_nonneg (v : ℝ) : 0 ≤ xi v := by p2m_exact_reverting @P2MW.S_RH_Sections_xi_nonneg.solution

end

end RH.Sections
