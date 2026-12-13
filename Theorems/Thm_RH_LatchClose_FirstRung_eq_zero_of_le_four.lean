-- GENERATED statement from intake/raw/plans_2026-11-20/level_join/FirstRung.lean@1d36b0bb8 (whole file; commit 1d36b0bb8, plans 2026-11-20/level join: FirstRung) :: RH.LatchClose.FirstRung.eq_zero_of_le_four
-- (intake copy intake/raw/plans_2026-11-20/level_join/FirstRung.lean; laid out at the pin as module Plans.Nov20.FirstRung = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LatchClose_FirstRung_eq_zero_of_le_four
import Definitions.Def_RH_NaturalHodge
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.LatchClose.FirstRung

noncomputable section
open MeasureTheory Set RH.Thesis RH.BrandtLatch RH.BoundGivesHeat
open scoped ArithmeticFunction

/-- Up to level `4` the side conditions at `q = 2` leave only `v = 0`. -/
@[blueprint "thm:rh-latchclose-firstrung-eq-zero-of-le-four"]
theorem eq_zero_of_le_four {y : ℝ} (hy : 0 < y) (hy4 : y ≤ 4) {v : ℝ → ℝ} (hv : IsWindow y v)
    (hTv : IsWindow y (RH.NaturalHodge.heckeW 2 v)) : v = 0 := by p2m_exact_reverting @P2MW.S_RH_LatchClose_FirstRung_eq_zero_of_le_four.solution

end

end RH.LatchClose.FirstRung
