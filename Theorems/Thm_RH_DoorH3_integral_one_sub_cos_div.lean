-- GENERATED statement from intake/raw/plans_2026-11-12/door_h3_level_two/Bounds.lean@18a87634 (whole file; commit 18a87634, plans 2026-11-12/door h3 level two: Bounds) :: RH.DoorH3.integral_one_sub_cos_div
-- (intake copy intake/raw/plans_2026-11-12/door_h3_level_two/Bounds.lean; laid out at the pin as module Plans.Nov12.Bounds = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorH3_integral_one_sub_cos_div
import Definitions.Def_U63_Bounds
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.DoorH3

noncomputable section
open MeasureTheory Real

/-- `∫₀ᴸ (1 − cos(ωy))/y dy = Cin(ωL)` for `ω > 0`. -/
@[blueprint "thm:rh-doorh3-integral-one-sub-cos-div"]
lemma integral_one_sub_cos_div {L ω : ℝ} (hω : 0 < ω) :
    ∫ y in (0:ℝ)..L, (1 - cos (ω * y)) / y = Cin (ω * L) := by p2m_exact_reverting @P2MW.S_RH_DoorH3_integral_one_sub_cos_div.solution

end

end RH.DoorH3
