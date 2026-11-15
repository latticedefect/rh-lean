-- GENERATED statement from intake/raw/plans_2026-11-15/level_joins/LevelJoins.lean@88041e87 (whole file; commit 88041e87, plans 2026-11-15/level joins: LevelJoins) :: RH.LevinsonStep.oddPos_of_statPos
-- (intake copy intake/raw/plans_2026-11-15/level_joins/LevelJoins.lean; laid out at the pin as module Plans.Nov15.LevelJoins = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LevinsonStep_oddPos_of_statPos
import Definitions.Def_U63_LevinsonStep
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Basic

namespace RH.LevinsonStep

section
open RH.Thesis

/-- Stationary positivity at length `log x` gives odd-sector positivity at level `x`.
Proof path: the part of the Levinson condition that the live path does not ask for. -/
@[blueprint "thm:rh-levinsonstep-oddpos-of-statpos"]
theorem oddPos_of_statPos {x : ℝ} (h : StatPos (Real.log x)) : OddPos x := by p2m_exact_reverting @P2MW.S_RH_LevinsonStep_oddPos_of_statPos.solution

end

end RH.LevinsonStep
