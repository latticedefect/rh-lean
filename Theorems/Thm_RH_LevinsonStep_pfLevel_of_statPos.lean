-- GENERATED statement from intake/raw/plans_2026-11-15/level_joins/LevelJoins.lean@88041e87 (whole file; commit 88041e87, plans 2026-11-15/level joins: LevelJoins) :: RH.LevinsonStep.pfLevel_of_statPos
-- (intake copy intake/raw/plans_2026-11-15/level_joins/LevelJoins.lean; laid out at the pin as module Plans.Nov15.LevelJoins = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LevinsonStep_pfLevel_of_statPos
import Definitions.Def_U63_LevinsonStep
import Definitions.Def_RH_Thesis_Transfer
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Basic

namespace RH.LevinsonStep

section
open RH.Thesis RH.Thesis.Transfer

/-- Stationary positivity at length `log x` gives photon-free positivity at level `x`.
Proof path: the Levinson route's condition at a level implies the live path's. -/
@[blueprint "thm:rh-levinsonstep-pflevel-of-statpos"]
theorem pfLevel_of_statPos {x : ℝ} (hx : 1 < x) (h : StatPos (Real.log x)) : PFLevel x := by p2m_exact_reverting @P2MW.S_RH_LevinsonStep_pfLevel_of_statPos.solution

end

end RH.LevinsonStep
