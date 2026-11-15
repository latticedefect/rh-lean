-- GENERATED statement from intake/raw/plans_2026-11-15/wilson_cycles/NewtonBridge.lean@8959c17e (whole file; commit 8959c17e, plans 2026-11-15/wilson cycles: NewtonBridge) :: RH.WalkCounts.list_sum_range
-- (intake copy intake/raw/plans_2026-11-15/wilson_cycles/NewtonBridge.lean; laid out at the pin as module Plans.Nov15.NewtonBridge = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_WalkCounts_list_sum_range
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Range
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.WalkCounts

noncomputable section
open Matrix Finset Polynomial
variable {n : ℕ}

/-- A sum over a mapped range, as a finite sum. -/
@[blueprint "thm:rh-walkcounts-list-sum-range"]
theorem list_sum_range (f : ℕ → ℚ) (m : ℕ) : ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by p2m_exact_reverting @P2MW.S_RH_WalkCounts_list_sum_range.solution

end

end RH.WalkCounts
