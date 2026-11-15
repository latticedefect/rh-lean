-- GENERATED statement from intake/raw/plans_2026-11-15/level_joins/LevelJoins.lean@88041e87 (whole file; commit 88041e87, plans 2026-11-15/level joins: LevelJoins) :: RH.LevinsonStep.log_succ_sub_log_lt
-- (intake copy intake/raw/plans_2026-11-15/level_joins/LevelJoins.lean; laid out at the pin as module Plans.Nov15.LevelJoins = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LevinsonStep_log_succ_sub_log_lt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Basic

namespace RH.LevinsonStep

section

/-- For `n ≥ 2`, `log (n + 1) − log n < log n`. Proof path: the two copies in Levinson's step from `n` to `n + 1` overlap. -/
@[blueprint "thm:rh-levinsonstep-log-succ-sub-log-lt"]
theorem log_succ_sub_log_lt {n : ℕ} (hn : 2 ≤ n) :
    Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) < Real.log (n : ℝ) := by p2m_exact_reverting @P2MW.S_RH_LevinsonStep_log_succ_sub_log_lt.solution

end

end RH.LevinsonStep
