-- GENERATED statement from intake/raw/plans_2026-11-11/qi_level_four/Lift.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-11/qi level four: Lift) :: RH.QiLift.photonK_four
-- (intake copy intake/raw/plans_2026-11-11/qi_level_four/Lift.lean; laid out at the pin as module Plans.Nov11.Lift = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_QiLift_photonK_four
import Definitions.Def_RH_Lattice_WeilCohnElkies
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.QiLift

noncomputable section
open RH.Hammer.WeilCohnElkies

/-- **The photon kernel at level 4**: `Π(τ) = ((3/4) cos(τ log 4) + (5/2) τ sin(τ log 4))/(τ² + ¼)`. -/
@[blueprint "thm:rh-qilift-photonk-four"]
theorem photonK_four (τ : ℝ) :
    photonK (Real.log 4) τ = ((3 / 4) * Real.cos (τ * Real.log 4) + (5 / 2) * τ * Real.sin (τ * Real.log 4))
      / (τ ^ 2 + 1 / 4) := by p2m_exact_reverting @P2MW.S_RH_QiLift_photonK_four.solution

end

end RH.QiLift
