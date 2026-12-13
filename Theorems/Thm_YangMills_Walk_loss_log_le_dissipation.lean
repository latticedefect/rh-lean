-- GENERATED statement from intake/raw/plans_2026-11-17/ym_gap_newer/WalkEntropy.lean@ead650685 (whole file; commit ead650685, plans 2026-11-17/ym gap newer: WalkEntropy) :: YangMills.Walk.loss_log_le_dissipation
-- (intake copy intake/raw/plans_2026-11-17/ym_gap_newer/WalkEntropy.lean; laid out at the pin as module Plans.Nov17.WalkEntropy = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_Walk_loss_log_le_dissipation
import Definitions.Def_U64_WalkEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic

namespace YangMills.Walk

noncomputable section
open Finset
variable {ι : Type*} [Fintype ι] (w : Walk ι)

/-- **The entropy's rate is at least the loss of `log f`.** Each term `(f_i − f_j)²/(f_i f_j)` is at least
`(log f_i − log f_j)²`, over the same conductances. So a bound from below on the loss (a gap) is a bound from
below on the dissipation of entropy. -/
@[blueprint "thm:yangmills-walk-loss-log-le-dissipation"]
theorem loss_log_le_dissipation (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    w.loss (fun i => Real.log (f i)) ≤ w.dissipation f := by p2m_exact_reverting @P2MW.S_YangMills_Walk_loss_log_le_dissipation.solution

end

end YangMills.Walk
