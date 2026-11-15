-- GENERATED statement from intake/raw/plans_2026-11-12/qi_level_five/Lift5.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-12/qi level five: Lift5) :: RH.QiLift5.KQ5_eq
-- (intake copy intake/raw/plans_2026-11-12/qi_level_five/Lift5.lean; laid out at the pin as module Plans.Nov12.Lift5 = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_QiLift5_KQ5_eq
import Definitions.Def_U63_LevelFive
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.QiLift5

noncomputable section
open RH.Thesis RH.QiLevelFive RH.Hammer.WeilCohnElkies

/-- **The level-5 kernel, explicitly.** -/
@[blueprint "thm:rh-qilift5-kq5-eq"]
theorem KQ5_eq (τ : ℝ) :
    KQ5 τ = 2 * archKernel τ + Real.pi / Real.cosh (Real.pi * τ) + Real.log 4
      - Real.sqrt 2 * Real.log 2 * Real.cos (τ * Real.log 2) - Real.log 2 * Real.cos (τ * Real.log 4) := by p2m_exact_reverting @P2MW.S_RH_QiLift5_KQ5_eq.solution

end

end RH.QiLift5
