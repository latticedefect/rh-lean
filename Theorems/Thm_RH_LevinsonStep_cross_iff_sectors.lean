-- GENERATED statement from intake/raw/plans_2026-11-15/level_joins/LevelJoins.lean@88041e87 (whole file; commit 88041e87, plans 2026-11-15/level joins: LevelJoins) :: RH.LevinsonStep.cross_iff_sectors
-- (intake copy intake/raw/plans_2026-11-15/level_joins/LevelJoins.lean; laid out at the pin as module Plans.Nov15.LevelJoins = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LevinsonStep_cross_iff_sectors
import Definitions.Def_U63_LevinsonStep
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Basic

namespace RH.LevinsonStep

section
open RH.Thesis

/-- For `n ≥ 2` with stationary positivity at `log n`: `Cross (log n) (log (n + 1))` iff the Weil form is nonnegative
on every window of level `n + 1` and the odd sector is positive at level `n + 1`.
Proof path: what Levinson's cross inequality asks at step `n`, in the sectors of the next level. -/
@[blueprint "thm:rh-levinsonstep-cross-iff-sectors"]
theorem cross_iff_sectors {n : ℕ} (hn : 2 ≤ n) (hL : StatPos (Real.log (n : ℝ))) :
    Cross (Real.log (n : ℝ)) (Real.log ((n : ℝ) + 1)) ↔
      (∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → 0 ≤ weilForm ((n : ℝ) + 1) g) ∧ OddPos ((n : ℝ) + 1) := by p2m_exact_reverting @P2MW.S_RH_LevinsonStep_cross_iff_sectors.solution

end

end RH.LevinsonStep
