-- GENERATED statement from intake/raw/plans_2026-11-20/level_join/FirstRung.lean@1d36b0bb8 (whole file; commit 1d36b0bb8, plans 2026-11-20/level join: FirstRung) :: RH.LatchClose.FirstRung.primeComb_eq_zero
-- (intake copy intake/raw/plans_2026-11-20/level_join/FirstRung.lean; laid out at the pin as module Plans.Nov20.FirstRung = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LatchClose_FirstRung_primeComb_eq_zero
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.LatchClose.FirstRung
local notation "L2" => Real.log 2

noncomputable section
open MeasureTheory Set RH.Thesis RH.BrandtLatch RH.BoundGivesHeat
open scoped ArithmeticFunction

/-- A window supported in `|w| ≤ a` with `2a < log 2` meets no prime power. -/
@[blueprint "thm:rh-latchclose-firstrung-primecomb-eq-zero"]
lemma primeComb_eq_zero {v : ℝ → ℝ} {a : ℝ} (hs : ∀ u, a < |u| → v u = 0) (ha : 2 * a < L2) (x : ℝ) :
    primeComb x v = 0 := by p2m_exact_reverting @P2MW.S_RH_LatchClose_FirstRung_primeComb_eq_zero.solution

end

end RH.LatchClose.FirstRung
