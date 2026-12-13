-- GENERATED statement from intake/raw/plans_2026-11-20/level_join/FirstRung.lean@1d36b0bb8 (whole file; commit 1d36b0bb8, plans 2026-11-20/level join: FirstRung) :: RH.LatchClose.FirstRung.cCoef_eq_zero_first_rung
-- (intake copy intake/raw/plans_2026-11-20/level_join/FirstRung.lean; laid out at the pin as module Plans.Nov20.FirstRung = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LatchClose_FirstRung_cCoef_eq_zero_first_rung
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

/-- On the side conditions at `q = 2` at a level `1 < y < 16`, every window-weighted prime coefficient of `v` is `0`:
`v` vanishes at `log m` for `m ≥ 2`, and `Λ(0) = Λ(1) = 0`. Proof path: the witness matrix of the φ⁴ form is `0` on the
first rung. -/
@[blueprint "thm:rh-latchclose-firstrung-ccoef-eq-zero-first-rung"]
theorem cCoef_eq_zero_first_rung {y : ℝ} (hy16 : y < 16) {v : ℝ → ℝ} (h : Side 2 y v) (m : ℕ) :
    cCoef v m = 0 := by p2m_exact_reverting @P2MW.S_RH_LatchClose_FirstRung_cCoef_eq_zero_first_rung.solution

end

end RH.LatchClose.FirstRung
