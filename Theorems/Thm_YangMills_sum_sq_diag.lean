-- GENERATED statement from intake/raw/plans_2026-11-17/ym_gap_newer/LatticeClasses.lean@ead650685 (whole file; commit ead650685, plans 2026-11-17/ym gap newer: LatticeClasses) :: YangMills.sum_sq_diag
-- (intake copy intake/raw/plans_2026-11-17/ym_gap_newer/LatticeClasses.lean; laid out at the pin as module Plans.Nov17.LatticeClasses = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_sum_sq_diag
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic

namespace YangMills

noncomputable section
open Finset
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A weighted sum of squares of the coordinates, as a quadratic form. -/
@[blueprint "thm:yangmills-sum-sq-diag"]
lemma sum_sq_diag [DecidableEq ι] (m : ι → ℝ) (u : ι → ℝ) :
    ∑ i, m i * u i ^ 2 = ∑ i, ∑ j, (if i = j then m i else 0) * (u i * u j) := by p2m_exact_reverting @P2MW.S_YangMills_sum_sq_diag.solution

end

end YangMills
