-- GENERATED statement from intake/raw/plans_2026-11-11/qi_level_four/Lift.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-11/qi level four: Lift) :: RH.QiLift.certS_far
-- (intake copy intake/raw/plans_2026-11-11/qi_level_four/Lift.lean; laid out at the pin as module Plans.Nov11.Lift = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_QiLift_certS_far
import Definitions.Def_U63_Lift
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.QiLift

noncomputable section

/-- Every frequency lies beyond `log 4`. -/
@[blueprint "thm:rh-qilift-certs-far"]
theorem certS_far : ∀ j, Real.log 4 < certS j := by p2m_exact_reverting @P2MW.S_RH_QiLift_certS_far.solution

end

end RH.QiLift
