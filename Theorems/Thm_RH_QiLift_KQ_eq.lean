-- GENERATED statement from intake/raw/plans_2026-11-11/qi_level_four/Lift.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-11/qi level four: Lift) :: RH.QiLift.KQ_eq
-- (intake copy intake/raw/plans_2026-11-11/qi_level_four/Lift.lean; laid out at the pin as module Plans.Nov11.Lift = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_QiLift_KQ_eq
import Definitions.Def_U63_LevelFour
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.QiLift

noncomputable section
open RH.Thesis RH.QiLevelFour RH.Hammer.WeilCohnElkies

/-- **The level-4 kernel, explicitly**: `K(τ) = 2k(τ) + π/cosh(πτ) + log 4 − √2 log 2 cos(τ log 2)`. -/
@[blueprint "thm:rh-qilift-kq-eq"]
theorem KQ_eq (τ : ℝ) :
    KQ τ = 2 * archKernel τ + Real.pi / Real.cosh (Real.pi * τ) + Real.log 4
      - Real.sqrt 2 * Real.log 2 * Real.cos (τ * Real.log 2) := by p2m_exact_reverting @P2MW.S_RH_QiLift_KQ_eq.solution

end

end RH.QiLift
