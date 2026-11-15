-- GENERATED statement from intake/raw/plans_2026-11-12/door_h3_level_two/Bounds.lean@18a87634 (whole file; commit 18a87634, plans 2026-11-12/door h3 level two: Bounds) :: RH.DoorH3.integral_levyW_Ioi_le
-- (intake copy intake/raw/plans_2026-11-12/door_h3_level_two/Bounds.lean; laid out at the pin as module Plans.Nov12.Bounds = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorH3_integral_levyW_Ioi_le
import Definitions.Def_U63_ConnesQuadProp41
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Order.Interval.Set.Defs

namespace RH.DoorH3

noncomputable section
open MeasureTheory RH.ConnesVS RH.ConnesVSQuad Real

/-- **Upper bound for `∫_L^∞ w`.** `∫_{log 2}^∞ w ≤ 2/√2 · (2 + 1/10 + 1/72 + 1/416) + (8/3)(1/√2)(1/256)/(17/2)`. -/
@[blueprint "thm:rh-doorh3-integral-levyw-ioi-le"]
lemma integral_levyW_Ioi_le :
    ∫ u in Set.Ioi (Real.log 2), levyW u
      ≤ 2 * (Real.sqrt 2)⁻¹ * (2 + 1 / 10 + 1 / 72 + 1 / 416) + (8 / 3) * ((Real.sqrt 2)⁻¹ * (1 / 4) ^ 4) / (17 / 2) := by p2m_exact_reverting @P2MW.S_RH_DoorH3_integral_levyW_Ioi_le.solution

end

end RH.DoorH3
