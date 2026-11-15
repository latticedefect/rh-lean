-- GENERATED statement from intake/raw/plans_2026-11-11/qi_level_four/Lift.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-11/qi level four: Lift) :: RH.QiLift.photonK_closed
-- (intake copy intake/raw/plans_2026-11-11/qi_level_four/Lift.lean; laid out at the pin as module Plans.Nov11.Lift = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_QiLift_photonK_closed
import Definitions.Def_RH_Lattice_WeilCohnElkies
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.QiLift

noncomputable section
open RH.Hammer.WeilCohnElkies

/-- `Π_L(τ) = ∫_{−L}^{L} cosh(t/2) cos(τt) dt = 2((1/2) sinh(L/2) cos(τL) + τ cosh(L/2) sin(τL))/(τ² + ¼)`. -/
@[blueprint "thm:rh-qilift-photonk-closed"]
theorem photonK_closed (L τ : ℝ) (hL : 0 ≤ L) :
    photonK L τ = 2 * ((1 / 2) * Real.sinh (L / 2) * Real.cos (τ * L) + τ * Real.cosh (L / 2) * Real.sin (τ * L))
      / (τ ^ 2 + 1 / 4) := by p2m_exact_reverting @P2MW.S_RH_QiLift_photonK_closed.solution

end

end RH.QiLift
