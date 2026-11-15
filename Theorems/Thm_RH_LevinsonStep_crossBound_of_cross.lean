-- GENERATED statement from intake/raw/plans_2026-11-15/level_joins/LevelJoins.lean@88041e87 (whole file; commit 88041e87, plans 2026-11-15/level joins: LevelJoins) :: RH.LevinsonStep.crossBound_of_cross
-- (intake copy intake/raw/plans_2026-11-15/level_joins/LevelJoins.lean; laid out at the pin as module Plans.Nov15.LevelJoins = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LevinsonStep_crossBound_of_cross
import Definitions.Def_U63_LevinsonStep
import Definitions.Def_RH_Connections_WidenShell
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Basic

namespace RH.LevinsonStep

section
open RH.Thesis RH.Connections.WidenShell

/-- For `n ≥ 2`: stationary positivity at `log n` and Levinson's `Cross (log n) (log (n + 1))` give the shell's
`CrossBound n`. Proof path: the Levinson route's inequality at step `n` implies the shell route's. -/
@[blueprint "thm:rh-levinsonstep-crossbound-of-cross"]
theorem crossBound_of_cross {n : ℕ} (hn : 2 ≤ n) (hL : StatPos (Real.log (n : ℝ)))
    (hc : Cross (Real.log (n : ℝ)) (Real.log ((n : ℝ) + 1))) : CrossBound n := by p2m_exact_reverting @P2MW.S_RH_LevinsonStep_crossBound_of_cross.solution

end

end RH.LevinsonStep
