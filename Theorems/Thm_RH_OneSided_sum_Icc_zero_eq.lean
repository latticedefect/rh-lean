-- GENERATED statement from intake/raw/plans_2026-11-15/one_sided_riesz/AbelBridge.lean@ed6b75ee (lines 5-149; commit ed6b75ee, the Abel bridge from prime sums to the pole-compensated error) :: RH.OneSided.sum_Icc_zero_eq
-- (intake copy intake/raw/plans_2026-11-15/one_sided_riesz/AbelBridge.lean; laid out at the pin as module Plans.Nov15.AbelBridge = config preamble + lines 5-149 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit62 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_OneSided_sum_Icc_zero_eq
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Defs.Filter

namespace RH.OneSided

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ArithmeticFunction

/-- Sums over `Icc 0 n` of a function vanishing at `0`. -/
@[blueprint "thm:rh-onesided-sum-icc-zero-eq"]
lemma sum_Icc_zero_eq (g : ℕ → ℝ) (hg : g 0 = 0) (n : ℕ) :
    ∑ k ∈ Finset.Icc 0 n, g k = ∑ k ∈ Finset.Icc 1 n, g k := by p2m_exact_reverting @P2MW.S_RH_OneSided_sum_Icc_zero_eq.solution

end

end RH.OneSided
