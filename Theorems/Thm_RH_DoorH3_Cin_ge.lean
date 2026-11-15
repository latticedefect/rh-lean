-- GENERATED statement from intake/raw/plans_2026-11-12/door_h3_level_two/Bounds.lean@18a87634 (whole file; commit 18a87634, plans 2026-11-12/door h3 level two: Bounds) :: RH.DoorH3.Cin_ge
-- (intake copy intake/raw/plans_2026-11-12/door_h3_level_two/Bounds.lean; laid out at the pin as module Plans.Nov12.Bounds = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorH3_Cin_ge
import Definitions.Def_U63_Bounds
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.DoorH3

noncomputable section
open MeasureTheory Real

/-- **Taylor lower bound for `Cin`.** For `1 ≤ M` and `0 ≤ z ≤ M`, `cinLow M z ≤ Cin z`. -/
@[blueprint "thm:rh-doorh3-cin-ge"]
lemma Cin_ge {M : ℕ} (hM : 1 ≤ M) {z : ℝ} (hz0 : 0 ≤ z) (hzM : z ≤ M) : cinLow M z ≤ Cin z := by p2m_exact_reverting @P2MW.S_RH_DoorH3_Cin_ge.solution

end

end RH.DoorH3
