-- GENERATED statement from intake/raw/plans_2026-11-14/sections/Sections.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-14/sections: Sections) :: RH.Sections.wt_pos
-- (intake copy intake/raw/plans_2026-11-14/sections/Sections.lean; laid out at the pin as module Plans.Nov14.Sections = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Sections_wt_pos
import Definitions.Def_U63_Sections
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Sections

noncomputable section
open MeasureTheory Set Filter Asymptotics Topology RH.Thesis.Throat RH.BerryKeating RH.BerryKeating.Theta

/-- The weight is positive on `(0, ∞)`. Proof path: division by the weight in the Cauchy–Schwarz step. -/
@[blueprint "thm:rh-sections-wt-pos"]
lemma wt_pos (a b : ℝ) {u : ℝ} (hu : 0 < u) : 0 < wt a b u := by p2m_exact_reverting @P2MW.S_RH_Sections_wt_pos.solution

end

end RH.Sections
