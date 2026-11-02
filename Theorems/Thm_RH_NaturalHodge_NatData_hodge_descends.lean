-- GENERATED statement from intake/raw/plans_2026-11-02/e8_hodge/NaturalHodge.lean@8931fbe1 (whole file except the chunks of the pasted duplicates (config spans); commit 8931fbe1, the natural Hodge realisation and the level-167 finite model) :: RH.Plans.NaturalHodge.NatData.hodge_descends
-- (intake copy intake/raw/plans_2026-11-02/e8_hodge/NaturalHodge.lean; laid out at the pin as module Plans.Nov02.NaturalHodge = config preamble + lines 1-257, 261-907 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit29 (Stage 2 spans; namespaces `RH.Plans.WeilCS` -> `RH.WeilCS`, `RH.Plans.E8Hodge` -> `RH.E8Hodge`, `RH.Plans.HodgeRealisation` -> `RH.HodgeRealisation`, `RH.Plans.NaturalHodge` -> `RH.NaturalHodge`, `RH.Plans.E8Absorption` -> `RH.E8Absorption`, `RH.Plans.DLadder` -> `RH.DLadder`, `RH.Plans.CascadeBridge` -> `RH.CascadeBridge`, `RH.Plans.Hum167` -> `RH.Hum167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_NaturalHodge_NatData_hodge_descends
import Definitions.Def_RH_NaturalHodge
import Definitions.Def_RH_WeilCS
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.NaturalHodge.NatData

section
open RH.WeilCS
open RH.Thesis MeasureTheory
variable {C : HodgeCore} (n : NatData C)
include n

/-- **Scaling lifts the Hodge hypothesis downwards**: if `HodgeHyp` holds at level `y` then it holds at every `x <= y`
(a `B`-isometry fixing `H` carries `H^perp` into `H^perp`). -/
@[blueprint "thm:rh-naturalhodge-natdata-hodge-descends"]
theorem hodge_descends {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) (h : HodgeHyp (C.B y) (C.H y)) :
    HodgeHyp (C.B x) (C.H x) := by p2m_exact_reverting @P2MW.S_RH_NaturalHodge_NatData_hodge_descends.solution

end

end RH.NaturalHodge.NatData
