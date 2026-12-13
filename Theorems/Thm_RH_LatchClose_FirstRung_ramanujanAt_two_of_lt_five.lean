-- GENERATED statement from intake/raw/plans_2026-11-20/level_join/FirstRung.lean@1d36b0bb8 (whole file; commit 1d36b0bb8, plans 2026-11-20/level join: FirstRung) :: RH.LatchClose.FirstRung.ramanujanAt_two_of_lt_five
-- (intake copy intake/raw/plans_2026-11-20/level_join/FirstRung.lean; laid out at the pin as module Plans.Nov20.FirstRung = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LatchClose_FirstRung_ramanujanAt_two_of_lt_five
import Definitions.Def_RH_NaturalHodge
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.LatchClose.FirstRung

noncomputable section
open MeasureTheory Set RH.Thesis RH.BrandtLatch RH.BoundGivesHeat
open scoped ArithmeticFunction

/-- **`RamanujanAt 2` restricted to levels below `5`**, in the shape of `RamanujanAt`: `W(T₂ v) ≤ 8 W(v)` for every
pole-free window `v` of level `1 < y < 5` whose Hecke image is a window of that level. Proof path: the one-prime door's
hypothesis at `q = 2` on its first rung. -/
@[blueprint "thm:rh-latchclose-firstrung-ramanujanat-two-of-lt-five"]
theorem ramanujanAt_two_of_lt_five :
    ∀ y : ℝ, 1 < y → y < 5 → ∀ v : ℝ → ℝ, IsWindow y v → IsWindow y (RH.NaturalHodge.heckeW 2 v) →
      poleMoment v = 0 → weilForm y (RH.NaturalHodge.heckeW 2 v) ≤ 4 * (2 : ℕ) * weilForm y v := by p2m_exact_reverting @P2MW.S_RH_LatchClose_FirstRung_ramanujanAt_two_of_lt_five.solution

end

end RH.LatchClose.FirstRung
