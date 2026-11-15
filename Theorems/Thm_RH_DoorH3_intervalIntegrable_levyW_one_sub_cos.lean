-- GENERATED statement from intake/raw/plans_2026-11-12/door_h3_level_two/LevelTwoForm.lean@18a87634 (whole file; commit 18a87634, plans 2026-11-12/door h3 level two: LevelTwoForm) :: RH.DoorH3.intervalIntegrable_levyW_one_sub_cos
-- (intake copy intake/raw/plans_2026-11-12/door_h3_level_two/LevelTwoForm.lean; laid out at the pin as module Plans.Nov12.LevelTwoForm = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorH3_intervalIntegrable_levyW_one_sub_cos
import Definitions.Def_U63_ConnesQuadProp41
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.DoorH3

noncomputable section
open MeasureTheory RH.ConnesVS RH.ConnesVSQuad Matrix
open scoped ArithmeticFunction

/-- `w(y)(1 − cos(ωy))` is integrable on `[0, L]`. -/
@[blueprint "thm:rh-doorh3-intervalintegrable-levyw-one-sub-cos"]
lemma intervalIntegrable_levyW_one_sub_cos {L : ℝ} (hL : 0 < L) (ω : ℝ) :
    IntervalIntegrable (fun y => levyW y * (1 - Real.cos (ω * y))) volume 0 L := by p2m_exact_reverting @P2MW.S_RH_DoorH3_intervalIntegrable_levyW_one_sub_cos.solution

end

end RH.DoorH3
