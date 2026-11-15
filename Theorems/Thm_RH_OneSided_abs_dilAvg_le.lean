-- GENERATED statement from intake/raw/plans_2026-11-15/one_sided_riesz/DilationDoor.lean@24957b1d (lines 6-380; commit 24957b1d, the door for averages of the sharp error over dilations) :: RH.OneSided.abs_dilAvg_le
-- (intake copy intake/raw/plans_2026-11-15/one_sided_riesz/DilationDoor.lean; laid out at the pin as module Plans.Nov15.DilationDoor = config preamble + lines 6-380 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit62 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_OneSided_abs_dilAvg_le
import Definitions.Def_DilationDoor
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Defs.Filter

namespace RH.OneSided

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ArithmeticFunction

@[blueprint "thm:rh-onesided-abs-dilavg-le"]
lemma abs_dilAvg_le (k : ℝ → ℝ) (w : ℝ) (hw1 : 1 < w) (hw2 : w < 2) {Kb : ℝ}
    (hKb : ∀ u ∈ Icc (1 : ℝ) w, |k u| ≤ Kb) (hKb0 : 0 ≤ Kb) {x : ℝ} (hx : 1 ≤ x) :
    |dilAvg k w x| ≤ 4 * Kb * x ^ 2 := by p2m_exact_reverting @P2MW.S_RH_OneSided_abs_dilAvg_le.solution

end

end RH.OneSided
