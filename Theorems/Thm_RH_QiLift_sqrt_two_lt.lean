-- GENERATED statement from intake/raw/plans_2026-11-11/qi_level_four/Lift.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-11/qi level four: Lift) :: RH.QiLift.sqrt_two_lt
-- (intake copy intake/raw/plans_2026-11-11/qi_level_four/Lift.lean; laid out at the pin as module Plans.Nov11.Lift = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_QiLift_sqrt_two_lt
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.QiLift

noncomputable section

@[blueprint "thm:rh-qilift-sqrt-two-lt"]
theorem sqrt_two_lt : Real.sqrt 2 < 1.41422 := by p2m_exact_reverting @P2MW.S_RH_QiLift_sqrt_two_lt.solution

end

end RH.QiLift
