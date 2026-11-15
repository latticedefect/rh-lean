-- GENERATED statement from intake/raw/plans_2026-11-15/level_joins/LevelJoins.lean@88041e87 (whole file; commit 88041e87, plans 2026-11-15/level joins: LevelJoins) :: RH.Connections.Wire.crossBound_of_pfLevel_succ
-- (intake copy intake/raw/plans_2026-11-15/level_joins/LevelJoins.lean; laid out at the pin as module Plans.Nov15.LevelJoins = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connections_Wire_crossBound_of_pfLevel_succ
import Definitions.Def_RH_Connections_WidenShell
import Definitions.Def_RH_Thesis_Transfer
import Mathlib.Data.Real.Basic

namespace RH.Connections.Wire

section
open RH.Thesis RH.Thesis.Transfer RH.Connections.WidenShell

/-- For `n ≥ 2`: `PFLevel (n + 1)` gives `CrossBound n`.
Proof path: any proof of the next level, in any coordinate, gives the shell route's inequality at step `n`. -/
@[blueprint "thm:rh-connections-wire-crossbound-of-pflevel-succ"]
theorem crossBound_of_pfLevel_succ {n : ℕ} (hn : 2 ≤ n) (h : PFLevel ((n : ℝ) + 1)) : CrossBound n := by p2m_exact_reverting @P2MW.S_RH_Connections_Wire_crossBound_of_pfLevel_succ.solution

end

end RH.Connections.Wire
