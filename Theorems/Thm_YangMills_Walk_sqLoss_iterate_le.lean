-- GENERATED statement from intake/raw/plans_2026-11-17/ym_gap_newer/LatticeClasses.lean@ead650685 (whole file; commit ead650685, plans 2026-11-17/ym gap newer: LatticeClasses) :: YangMills.Walk.sqLoss_iterate_le
-- (intake copy intake/raw/plans_2026-11-17/ym_gap_newer/LatticeClasses.lean; laid out at the pin as module Plans.Nov17.LatticeClasses = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_Walk_sqLoss_iterate_le
import Definitions.Def_U64_LatticeClasses
import Definitions.Def_U64_WalkEntropy
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Function.Iterate

namespace YangMills.Walk

noncomputable section
open Finset
variable {ι : Type*} [Fintype ι] (w : Walk ι)

/-- After `k` steps the loss is at most `κ^k` times the first loss. -/
@[blueprint "thm:yangmills-walk-sqloss-iterate-le"]
theorem sqLoss_iterate_le [Nonempty ι] {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hc : w.Contracts κ)
    (u : ι → ℝ) (k : ℕ) : w.sqLoss (w.step^[k] u) ≤ κ ^ k * w.sqLoss u := by p2m_exact_reverting @P2MW.S_YangMills_Walk_sqLoss_iterate_le.solution

end

end YangMills.Walk
