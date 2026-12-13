-- GENERATED statement from intake/raw/plans_2026-11-17/ym_gap_newer/WalkEntropy.lean@ead650685 (whole file; commit ead650685, plans 2026-11-17/ym gap newer: WalkEntropy) :: YangMills.Walk.log_sub_log_sq_le
-- (intake copy intake/raw/plans_2026-11-17/ym_gap_newer/WalkEntropy.lean; laid out at the pin as module Plans.Nov17.WalkEntropy = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_Walk_log_sub_log_sq_le
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Real.Basic

namespace YangMills.Walk

noncomputable section
open Finset
variable {ι : Type*} [Fintype ι] (w : Walk ι)

/-- `(log x − log y)² ≤ (x − y)²/(xy)`: with `v = ½ log(x/y)` it is `v² ≤ sinh² v`. -/
@[blueprint "thm:yangmills-walk-log-sub-log-sq-le"]
lemma log_sub_log_sq_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (Real.log x - Real.log y) ^ 2 ≤ (x - y) ^ 2 / (x * y) := by p2m_exact_reverting @P2MW.S_YangMills_Walk_log_sub_log_sq_le.solution

end

end YangMills.Walk
