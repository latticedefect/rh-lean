-- GENERATED statement from intake/raw/plans_2026-11-11/qi_level_four/Lift.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-11/qi level four: Lift) :: RH.QiLift.cert_lift_tail
-- (intake copy intake/raw/plans_2026-11-11/qi_level_four/Lift.lean; laid out at the pin as module Plans.Nov11.Lift = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_QiLift_cert_lift_tail
import Definitions.Def_U63_LevelFour
import Definitions.Def_U63_Lift
import Definitions.Def_RH_Lattice_WeilCohnElkies
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.QiLift

noncomputable section
open RH.Thesis RH.QiLevelFour RH.Hammer.WeilCohnElkies

/-- **The certificate's inequality on the tail `τ ≥ 20`.** -/
@[blueprint "thm:rh-qilift-cert-lift-tail"]
theorem cert_lift_tail (τ : ℝ) (hτ : 20 ≤ τ) :
    0 ≤ (τ ^ 2 + 1 / 4) ^ 2 * (KQ τ + certC * photonK (Real.log 4) τ) + ∑ j, certD j * Real.cos (τ * certS j) := by p2m_exact_reverting @P2MW.S_RH_QiLift_cert_lift_tail.solution

end

end RH.QiLift
