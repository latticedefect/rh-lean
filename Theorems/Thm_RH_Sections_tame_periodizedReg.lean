-- GENERATED statement from intake/raw/plans_2026-11-14/sections/Sections.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-14/sections: Sections) :: RH.Sections.tame_periodizedReg
-- (intake copy intake/raw/plans_2026-11-14/sections/Sections.lean; laid out at the pin as module Plans.Nov14.Sections = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Sections_tame_periodizedReg
import Definitions.Def_U63_Sections
import Definitions.Def_RH_BerryKeating_Theta
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Sections

noncomputable section
open MeasureTheory Set Filter Asymptotics Topology RH.Thesis.Throat RH.BerryKeating RH.BerryKeating.Theta
variable {a b σ : ℝ}

/-- The regularised periodized ground state is continuous on `(0, ∞)`, bounded near `0` (the theta functional equation)
and `O(1/u)` at infinity.
Proof path: the generator of the sections lies in the space of every strip inside `(0, 1)`. -/
@[blueprint "thm:rh-sections-tame-periodizedreg"]
lemma tame_periodizedReg : Tame periodizedReg := by p2m_exact_reverting @P2MW.S_RH_Sections_tame_periodizedReg.solution

end

end RH.Sections
