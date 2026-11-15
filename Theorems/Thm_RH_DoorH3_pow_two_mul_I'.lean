-- GENERATED statement from intake/raw/plans_2026-11-12/door_h3_level_two/Bounds.lean@18a87634 (whole file; commit 18a87634, plans 2026-11-12/door h3 level two: Bounds) :: RH.DoorH3.pow_two_mul_I'
-- (intake copy intake/raw/plans_2026-11-12/door_h3_level_two/Bounds.lean; laid out at the pin as module Plans.Nov12.Bounds = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorH3_pow_two_mul_I'
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.DoorH3

noncomputable section
open MeasureTheory Real

@[blueprint "thm:rh-doorh3-pow-two-mul-i"]
lemma pow_two_mul_I' (M : ℕ) (x : ℝ) :
    ((x : ℂ) * Complex.I) ^ (2 * M) = (((-1 : ℝ) ^ M * x ^ (2 * M) : ℝ) : ℂ) := by p2m_exact_reverting @P2MW.S_RH_DoorH3_pow_two_mul_I'.solution

end

end RH.DoorH3
