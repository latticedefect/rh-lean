-- GENERATED statement from intake/raw/plans_2026-11-12/qi_level_five/Lift5.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-12/qi level five: Lift5) :: RH.QiLift5.cert_lift_tail5
-- (intake copy intake/raw/plans_2026-11-12/qi_level_five/Lift5.lean; laid out at the pin as module Plans.Nov12.Lift5 = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_QiLift5_cert_lift_tail5
import Definitions.Def_U63_LevelFive
import Definitions.Def_U63_Lift5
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

namespace RH.QiLift5

noncomputable section
open RH.Thesis RH.QiLevelFive RH.Hammer.WeilCohnElkies

/-- **The certificate's inequality on the tail `τ ≥ 25`.** -/
@[blueprint "thm:rh-qilift5-cert-lift-tail5"]
theorem cert_lift_tail5 (τ : ℝ) (hτ : 25 ≤ τ) :
    0 ≤ (τ ^ 2 + 1 / 4) ^ 2 * (KQ5 τ + certC * photonK (Real.log 5) τ) + ∑ j, certD j * Real.cos (τ * certS j) := by p2m_exact_reverting @P2MW.S_RH_QiLift5_cert_lift_tail5.solution

end

end RH.QiLift5
