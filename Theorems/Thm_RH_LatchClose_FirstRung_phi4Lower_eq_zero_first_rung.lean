-- GENERATED statement from intake/raw/plans_2026-11-20/level_join/FirstRung.lean@1d36b0bb8 (whole file; commit 1d36b0bb8, plans 2026-11-20/level join: FirstRung) :: RH.LatchClose.FirstRung.phi4Lower_eq_zero_first_rung
-- (intake copy intake/raw/plans_2026-11-20/level_join/FirstRung.lean; laid out at the pin as module Plans.Nov20.FirstRung = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LatchClose_FirstRung_phi4Lower_eq_zero_first_rung
import Definitions.Def_U64_LatchClose
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.LatchClose.FirstRung

noncomputable section
open MeasureTheory Set RH.Thesis RH.BrandtLatch RH.BoundGivesHeat
open scoped ArithmeticFunction

/-- **The φ⁴ lower form vanishes on the first rung.** On the side conditions at `q = 2` at a level `y < 16`, with the witness window `g = v`, at every Brandt level and every cut-off `x`: `phi4Lower bl x v = 0` (the witness matrix and the photon normalisation are `0`). Proof path: the latch's lower-bound form on the rung where the deficit bound holds. -/
@[blueprint "thm:rh-latchclose-firstrung-phi4lower-eq-zero-first-rung"]
theorem phi4Lower_eq_zero_first_rung (bl : BrandtLevel) (x : ℝ) {y : ℝ} (hy16 : y < 16) {v : ℝ → ℝ}
    (h : Side 2 y v) : phi4Lower bl x v = 0 := by p2m_exact_reverting @P2MW.S_RH_LatchClose_FirstRung_phi4Lower_eq_zero_first_rung.solution

end

end RH.LatchClose.FirstRung
