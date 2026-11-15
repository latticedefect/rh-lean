-- GENERATED statement from intake/raw/plans_2026-11-12/door_h3_level_two/Bounds.lean@18a87634 (whole file; commit 18a87634, plans 2026-11-12/door h3 level two: Bounds) :: RH.DoorH3.levyHead_le
-- (intake copy intake/raw/plans_2026-11-12/door_h3_level_two/Bounds.lean; laid out at the pin as module Plans.Nov12.Bounds = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorH3_levyHead_le
import Definitions.Def_U63_Bounds
import Definitions.Def_U63_ConnesQuadProp41
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.DoorH3

noncomputable section
open MeasureTheory RH.ConnesVS RH.ConnesVSQuad Real

@[blueprint "thm:rh-doorh3-levyhead-le"]
lemma levyHead_le {u : ℝ} (hu : 0 < u) : levyHead u ≤ levyW u := by p2m_exact_reverting @P2MW.S_RH_DoorH3_levyHead_le.solution

end

end RH.DoorH3
