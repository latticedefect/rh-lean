-- GENERATED statement from intake/raw/plans_2026-11-20/level_join/FirstRung.lean@1d36b0bb8 (whole file; commit 1d36b0bb8, plans 2026-11-20/level join: FirstRung) :: RH.LatchClose.FirstRung.heckeW_two_mul
-- (intake copy intake/raw/plans_2026-11-20/level_join/FirstRung.lean; laid out at the pin as module Plans.Nov20.FirstRung = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LatchClose_FirstRung_heckeW_two_mul
import Definitions.Def_RH_NaturalHodge
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.LatchClose.FirstRung
local notation "L2" => Real.log 2

noncomputable section
open MeasureTheory Set RH.BrandtLatch RH.BoundGivesHeat
open scoped ArithmeticFunction

@[blueprint "thm:rh-latchclose-firstrung-heckew-two-mul"]
lemma heckeW_two_mul (v : ℝ → ℝ) (w t : ℝ) :
    RH.NaturalHodge.heckeW 2 v w * RH.NaturalHodge.heckeW 2 v (w + t)
      = 2 * (v (w + L2) * v (w + t + L2) + v (w + L2) * v (w + t - L2)
          + v (w - L2) * v (w + t + L2) + v (w - L2) * v (w + t - L2)) := by p2m_exact_reverting @P2MW.S_RH_LatchClose_FirstRung_heckeW_two_mul.solution

end

end RH.LatchClose.FirstRung
