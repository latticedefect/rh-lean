-- GENERATED statement from intake/raw/plans_2026-11-12/door_h3_level_two/LevelTwoForm.lean@18a87634 (whole file; commit 18a87634, plans 2026-11-12/door h3 level two: LevelTwoForm) :: RH.DoorH3.summable_coef_mul
-- (intake copy intake/raw/plans_2026-11-12/door_h3_level_two/LevelTwoForm.lean; laid out at the pin as module Plans.Nov12.LevelTwoForm = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorH3_summable_coef_mul
import Definitions.Def_U63_Fourier
import Definitions.Def_RH_DoorsMisc_ConnesVSFull
import Mathlib.Algebra.Order.Group.Unbundled.Abs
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

@[blueprint "thm:rh-doorh3-summable-coef-mul"]
lemma summable_coef_mul {L : ℝ} (hL : 0 < L) {N : ℕ} (v : Idx N → ℝ) {g : ℤ → ℝ} {B : ℝ}
    (hg : ∀ k, |g k| ≤ B) : Summable fun k => coef L v k * g k := by p2m_exact_reverting @P2MW.S_RH_DoorH3_summable_coef_mul.solution

end

end RH.DoorH3
