-- GENERATED statement from intake/raw/plans_2026-11-12/door_h3_level_two/LevelTwoForm.lean@18a87634 (whole file; commit 18a87634, plans 2026-11-12/door h3 level two: LevelTwoForm) :: RH.DoorH3.one_sub_cos_nonneg
-- (intake copy intake/raw/plans_2026-11-12/door_h3_level_two/LevelTwoForm.lean; laid out at the pin as module Plans.Nov12.LevelTwoForm = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorH3_one_sub_cos_nonneg
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.DoorH3

noncomputable section
open MeasureTheory Matrix
open scoped ArithmeticFunction

@[blueprint "thm:rh-doorh3-one-sub-cos-nonneg"]
lemma one_sub_cos_nonneg (x : ℝ) : 0 ≤ 1 - Real.cos x := by p2m_exact_reverting @P2MW.S_RH_DoorH3_one_sub_cos_nonneg.solution

end

end RH.DoorH3
