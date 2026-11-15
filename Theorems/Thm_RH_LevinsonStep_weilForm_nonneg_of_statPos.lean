-- GENERATED statement from intake/raw/plans_2026-11-15/level_joins/LevelJoins.lean@88041e87 (whole file; commit 88041e87, plans 2026-11-15/level joins: LevelJoins) :: RH.LevinsonStep.weilForm_nonneg_of_statPos
-- (intake copy intake/raw/plans_2026-11-15/level_joins/LevelJoins.lean; laid out at the pin as module Plans.Nov15.LevelJoins = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LevinsonStep_weilForm_nonneg_of_statPos
import Definitions.Def_U63_LevinsonStep
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Basic

namespace RH.LevinsonStep

section
open RH.Thesis

/-- Stationary positivity at length `log x` gives `weilForm x g ≥ 0` on every window of level `x`.
Proof path: the Levinson route's condition at one level contains the even sector at that level, pole term included. -/
@[blueprint "thm:rh-levinsonstep-weilform-nonneg-of-statpos"]
theorem weilForm_nonneg_of_statPos {x : ℝ} (hx : 1 < x) (h : StatPos (Real.log x)) {g : ℝ → ℝ}
    (hg : IsWindow x g) : 0 ≤ weilForm x g := by p2m_exact_reverting @P2MW.S_RH_LevinsonStep_weilForm_nonneg_of_statPos.solution

end

end RH.LevinsonStep
