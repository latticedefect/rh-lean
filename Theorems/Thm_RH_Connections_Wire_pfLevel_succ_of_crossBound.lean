-- GENERATED statement from intake/raw/plans_2026-11-15/level_joins/LevelJoins.lean@88041e87 (whole file; commit 88041e87, plans 2026-11-15/level joins: LevelJoins) :: RH.Connections.Wire.pfLevel_succ_of_crossBound
-- (intake copy intake/raw/plans_2026-11-15/level_joins/LevelJoins.lean; laid out at the pin as module Plans.Nov15.LevelJoins = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connections_Wire_pfLevel_succ_of_crossBound
import Definitions.Def_RH_Connections_WidenShell
import Definitions.Def_RH_Thesis_Transfer
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Real.Basic

namespace RH.Connections.Wire

section
open RH.Thesis RH.Thesis.Transfer RH.Connections.WidenShell

/-- For `n ≥ 2`: `PFLevel n`, nonnegativity on the shell windows at `n` and `CrossBound n` give `PFLevel (n + 1)`.
Proof path: the shell route's inequality at step `n` as the next level of the live path. -/
@[blueprint "thm:rh-connections-wire-pflevel-succ-of-crossbound"]
theorem pfLevel_succ_of_crossBound {n : ℕ} (hn : 2 ≤ n) (hPF : PFLevel (n : ℝ))
    (hS : ∀ e : ℝ → ℝ, ShellWindow n e → 0 ≤ weilForm (n : ℝ) e) (hC : CrossBound n) : PFLevel ((n : ℝ) + 1) := by p2m_exact_reverting @P2MW.S_RH_Connections_Wire_pfLevel_succ_of_crossBound.solution

end

end RH.Connections.Wire
