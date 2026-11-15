-- GENERATED statement from intake/raw/plans_2026-11-12/door_h3_level_two/Bounds.lean@18a87634 (whole file; commit 18a87634, plans 2026-11-12/door h3 level two: Bounds) :: RH.DoorH3.Cin_mono
-- (intake copy intake/raw/plans_2026-11-12/door_h3_level_two/Bounds.lean; laid out at the pin as module Plans.Nov12.Bounds = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorH3_Cin_mono
import Definitions.Def_U63_Bounds
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.DoorH3

noncomputable section
open MeasureTheory Real

/-- `Cin` is monotone on `[0, ∞)`. -/
@[blueprint "thm:rh-doorh3-cin-mono"]
lemma Cin_mono {z₁ z₂ : ℝ} (h0 : 0 ≤ z₁) (h : z₁ ≤ z₂) : Cin z₁ ≤ Cin z₂ := by p2m_exact_reverting @P2MW.S_RH_DoorH3_Cin_mono.solution

end

end RH.DoorH3
