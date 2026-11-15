-- GENERATED statement from intake/raw/plans_2026-11-15/level_joins/LevelJoins.lean@88041e87 (whole file; commit 88041e87, plans 2026-11-15/level joins: LevelJoins) :: RH.LevinsonStep.statPos_iff_sectors
-- (intake copy intake/raw/plans_2026-11-15/level_joins/LevelJoins.lean; laid out at the pin as module Plans.Nov15.LevelJoins = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LevinsonStep_statPos_iff_sectors
import Definitions.Def_U63_LevinsonStep
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Basic

namespace RH.LevinsonStep

section
open RH.Thesis

/-- Stationary positivity at length `log x` holds iff the Weil form is nonnegative on every window of level `x` and
the odd sector is positive at level `x`.
Proof path: the Levinson condition at one level, split into the two sectors. -/
@[blueprint "thm:rh-levinsonstep-statpos-iff-sectors"]
theorem statPos_iff_sectors {x : ℝ} (hx : 1 < x) :
    StatPos (Real.log x) ↔ (∀ g : ℝ → ℝ, IsWindow x g → 0 ≤ weilForm x g) ∧ OddPos x := by p2m_exact_reverting @P2MW.S_RH_LevinsonStep_statPos_iff_sectors.solution

end

end RH.LevinsonStep
