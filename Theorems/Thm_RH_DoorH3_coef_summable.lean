-- GENERATED statement from intake/raw/plans_2026-11-12/door_h3_level_two/LevelTwoForm.lean@18a87634 (whole file; commit 18a87634, plans 2026-11-12/door h3 level two: LevelTwoForm) :: RH.DoorH3.coef_summable
-- (intake copy intake/raw/plans_2026-11-12/door_h3_level_two/LevelTwoForm.lean; laid out at the pin as module Plans.Nov12.LevelTwoForm = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorH3_coef_summable
import Definitions.Def_U63_Fourier
import Definitions.Def_RH_DoorsMisc_ConnesVSFull
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.DoorH3

noncomputable section
open MeasureTheory RH.ConnesVS Matrix
open scoped ArithmeticFunction

@[blueprint "thm:rh-doorh3-coef-summable"]
lemma coef_summable {L : ℝ} (hL : 0 < L) {N : ℕ} (v : Idx N → ℝ) : Summable (coef L v) := by p2m_exact_reverting @P2MW.S_RH_DoorH3_coef_summable.solution

end

end RH.DoorH3
