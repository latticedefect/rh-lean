-- GENERATED statement from intake/raw/plans_2026-11-17/ym_gap_newer/LatticeClasses.lean@ead650685 (whole file; commit ead650685, plans 2026-11-17/ym gap newer: LatticeClasses) :: YangMills.Walk.gap_form_of_sq
-- (intake copy intake/raw/plans_2026-11-17/ym_gap_newer/LatticeClasses.lean; laid out at the pin as module Plans.Nov17.LatticeClasses = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_Walk_gap_form_of_sq
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Real.Basic

namespace YangMills.Walk

noncomputable section
open Finset
variable {ι : Type*} [Fintype ι] (w : Walk ι)

/-- With `x`, `y`, `z` the square norms of `v`, `Pv`, `P²v`: contraction `y ≤ κx` and the perfect square
`y² ≤ xz` give `y − z ≤ κ (x − y)`. -/
@[blueprint "thm:yangmills-walk-gap-form-of-sq"]
lemma gap_form_of_sq {κ x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hκ1 : κ ≤ 1)
    (h1 : y ≤ κ * x) (hcs : y ^ 2 ≤ x * z) : y - z ≤ κ * (x - y) := by p2m_exact_reverting @P2MW.S_YangMills_Walk_gap_form_of_sq.solution

end

end YangMills.Walk
