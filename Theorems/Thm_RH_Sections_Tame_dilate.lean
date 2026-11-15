-- GENERATED statement from intake/raw/plans_2026-11-14/sections/Sections.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-14/sections: Sections) :: RH.Sections.Tame.dilate
-- (intake copy intake/raw/plans_2026-11-14/sections/Sections.lean; laid out at the pin as module Plans.Nov14.Sections = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Sections_Tame_dilate
import Definitions.Def_U63_Sections
import Definitions.Def_RH_Thesis_Throat_Dilate
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Sections

noncomputable section
open MeasureTheory Set Filter Asymptotics Topology RH.Thesis.Throat RH.BerryKeating RH.BerryKeating.Theta
variable {a b σ : ℝ}

@[blueprint "thm:rh-sections-tame-dilate"]
lemma Tame.dilate {f : ℝ → ℝ} (x : ℝ) (hf : Tame f) : Tame (RH.Thesis.Throat.dilate x f) := by p2m_exact_reverting @P2MW.S_RH_Sections_Tame_dilate.solution

end

end RH.Sections
