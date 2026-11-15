-- GENERATED statement from intake/raw/plans_2026-11-12/door_h3_level_two/Bounds.lean@18a87634 (whole file; commit 18a87634, plans 2026-11-12/door h3 level two: Bounds) :: RH.DoorH3.levyW_le_head
-- (intake copy intake/raw/plans_2026-11-12/door_h3_level_two/Bounds.lean; laid out at the pin as module Plans.Nov12.Bounds = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorH3_levyW_le_head
import Definitions.Def_U63_Bounds
import Definitions.Def_U63_ConnesQuadProp41
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.DoorH3

noncomputable section
open MeasureTheory RH.ConnesVS RH.ConnesVSQuad Real

/-- `w(u) ≤ Σ_{n<4} 2e^{−(2n+½)u} + (8/3) e^{−(17/2)u}` for `u ≥ log 2` (the tail of the series is at most `4/3` of its
first term since `e^{−2u} ≤ 1/4`). -/
@[blueprint "thm:rh-doorh3-levyw-le-head"]
lemma levyW_le_head {u : ℝ} (hu : Real.log 2 ≤ u) :
    levyW u ≤ levyHead u + (8 / 3) * exp (-(2 * (4:ℝ) + 1 / 2) * u) := by p2m_exact_reverting @P2MW.S_RH_DoorH3_levyW_le_head.solution

end

end RH.DoorH3
