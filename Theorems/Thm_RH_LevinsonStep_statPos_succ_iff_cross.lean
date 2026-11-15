-- GENERATED statement from intake/raw/plans_2026-11-15/level_joins/LevelJoins.lean@88041e87 (whole file; commit 88041e87, plans 2026-11-15/level joins: LevelJoins) :: RH.LevinsonStep.statPos_succ_iff_cross
-- (intake copy intake/raw/plans_2026-11-15/level_joins/LevelJoins.lean; laid out at the pin as module Plans.Nov15.LevelJoins = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LevinsonStep_statPos_succ_iff_cross
import Definitions.Def_U63_LevinsonStep
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Basic

namespace RH.LevinsonStep

section
open RH.Thesis

/-- For `n ≥ 2` with stationary positivity at `log n`: stationary positivity at `log (n + 1)` iff
`Cross (log n) (log (n + 1))`. Proof path: Levinson's step at the integer levels. -/
@[blueprint "thm:rh-levinsonstep-statpos-succ-iff-cross"]
theorem statPos_succ_iff_cross {n : ℕ} (hn : 2 ≤ n) (hL : StatPos (Real.log (n : ℝ))) :
    StatPos (Real.log ((n : ℝ) + 1)) ↔ Cross (Real.log (n : ℝ)) (Real.log ((n : ℝ) + 1)) := by p2m_exact_reverting @P2MW.S_RH_LevinsonStep_statPos_succ_iff_cross.solution

end

end RH.LevinsonStep
