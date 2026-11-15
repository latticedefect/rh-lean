-- GENERATED statement from intake/raw/plans_2026-11-12/qi_level_five/Lift5.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-12/qi level five: Lift5) :: RH.QiLift5.log_five_bounds
-- (intake copy intake/raw/plans_2026-11-12/qi_level_five/Lift5.lean; laid out at the pin as module Plans.Nov12.Lift5 = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_QiLift5_log_five_bounds
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.QiLift5

noncomputable section

/-- `1.60943791 < log 5 < 1.609437914`. -/
@[blueprint "thm:rh-qilift5-log-five-bounds"]
theorem log_five_bounds : (160943791 / 10 ^ 8 : ℝ) < Real.log 5 ∧ Real.log 5 < 1609437914 / 10 ^ 9 := by p2m_exact_reverting @P2MW.S_RH_QiLift5_log_five_bounds.solution

end

end RH.QiLift5
