-- GENERATED statement from intake/raw/plans_2026-11-20/level_join/FirstRung.lean@1d36b0bb8 (whole file; commit 1d36b0bb8, plans 2026-11-20/level join: FirstRung) :: RH.LatchClose.FirstRung.rung_facts
-- (intake copy intake/raw/plans_2026-11-20/level_join/FirstRung.lean; laid out at the pin as module Plans.Nov20.FirstRung = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LatchClose_FirstRung_rung_facts
import Mathlib.Algebra.Group.Defs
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

/-- The support facts on the rung: `v` vanishes outside `|w| ≤ a`, `a = log y / 2 − log 2`, with `0 ≤ a ≤ 1/8` and
`2a < 2 log 2 − log 3`. -/
@[blueprint "thm:rh-latchclose-firstrung-rung-facts"]
lemma rung_facts {y : ℝ} (hy4 : 4 < y) (hy5 : y < 5) :
    0 ≤ Real.log y / 2 - L2 ∧ Real.log y / 2 - L2 ≤ 1 / 8 ∧
      2 * (Real.log y / 2 - L2) < 2 * L2 - Real.log 3 ∧ L2 < Real.log 3 := by p2m_exact_reverting @P2MW.S_RH_LatchClose_FirstRung_rung_facts.solution

end

end RH.LatchClose.FirstRung
