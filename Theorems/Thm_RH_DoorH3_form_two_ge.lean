-- GENERATED statement from intake/raw/plans_2026-11-12/door_h3_level_two/LevelTwoForm.lean@18a87634 (whole file; commit 18a87634, plans 2026-11-12/door h3 level two: LevelTwoForm) :: RH.DoorH3.form_two_ge
-- (intake copy intake/raw/plans_2026-11-12/door_h3_level_two/LevelTwoForm.lean; laid out at the pin as module Plans.Nov12.LevelTwoForm = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorH3_form_two_ge
import Definitions.Def_U63_ConnesQuadProp41
import Definitions.Def_U63_Fourier
import Definitions.Def_U63_LevelTwoForm
import Definitions.Def_RH_DoorsMisc_ConnesVSFull
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Interval
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.DoorH3

noncomputable section
open MeasureTheory RH.ConnesVS RH.ConnesVSQuad Matrix
open scoped ArithmeticFunction

/-- **The form at level 2 is bounded below by a diagonal form.** For `c₀ ≤ c_L` and bounded `ω_k ≤ W_k`,
`π_k ≤ p_k` (`L = log 2`), `4L Σ_k ‖f̂_k‖² (c₀ + ω_k/2 + π_k) ≤ v·Q_N v`. On the path: a sector bound for the door's
form reduces to weighted sums of the nonnegative `‖f̂_k‖²`. -/
@[blueprint "thm:rh-doorh3-form-two-ge"]
theorem form_two_ge {N : ℕ} (v : Idx N → ℝ) (c₀ : ℝ) (hc : c₀ ≤ cArch (Real.log 2)) (ω π : ℤ → ℝ) {B : ℝ}
    (hωB : ∀ k, |ω k| ≤ B) (hπB : ∀ k, |π k| ≤ B) (hω : ∀ k, ω k ≤ levyCos (Real.log 2) k)
    (hπ : ∀ k, π k ≤ poleCos (Real.log 2) k) :
    4 * Real.log 2 * ∑' k, coef (Real.log 2) v k * (c₀ + ω k / 2 + π k) ≤ v ⬝ᵥ trunc (qWeil 2) N *ᵥ v := by p2m_exact_reverting @P2MW.S_RH_DoorH3_form_two_ge.solution

end

end RH.DoorH3
