-- GENERATED statement from intake/raw/plans_2026-11-12/door_h3_level_two/Bounds.lean@18a87634 (whole file; commit 18a87634, plans 2026-11-12/door h3 level two: Bounds) :: RH.DoorH3.exp_mul_log_two
-- (intake copy intake/raw/plans_2026-11-12/door_h3_level_two/Bounds.lean; laid out at the pin as module Plans.Nov12.Bounds = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorH3_exp_mul_log_two
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.DoorH3

noncomputable section
open MeasureTheory Real

@[blueprint "thm:rh-doorh3-exp-mul-log-two"]
lemma exp_mul_log_two (j : ℕ) :
    exp (-(2 * (j : ℝ) + 1 / 2) * Real.log 2) = (Real.sqrt 2)⁻¹ * (1 / 4) ^ j := by p2m_exact_reverting @P2MW.S_RH_DoorH3_exp_mul_log_two.solution

end

end RH.DoorH3
