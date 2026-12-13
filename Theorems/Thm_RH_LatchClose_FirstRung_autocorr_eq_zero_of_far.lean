-- GENERATED statement from intake/raw/plans_2026-11-20/level_join/FirstRung.lean@1d36b0bb8 (whole file; commit 1d36b0bb8, plans 2026-11-20/level join: FirstRung) :: RH.LatchClose.FirstRung.autocorr_eq_zero_of_far
-- (intake copy intake/raw/plans_2026-11-20/level_join/FirstRung.lean; laid out at the pin as module Plans.Nov20.FirstRung = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LatchClose_FirstRung_autocorr_eq_zero_of_far
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.LatchClose.FirstRung

noncomputable section
open MeasureTheory Set RH.Thesis RH.BrandtLatch RH.BoundGivesHeat
open scoped ArithmeticFunction

@[blueprint "thm:rh-latchclose-firstrung-autocorr-eq-zero-of-far"]
lemma autocorr_eq_zero_of_far {v : ℝ → ℝ} {a : ℝ} (hs : ∀ u, a < |u| → v u = 0) {t : ℝ} (ht : 2 * a < |t|) :
    autocorr v t = 0 := by p2m_exact_reverting @P2MW.S_RH_LatchClose_FirstRung_autocorr_eq_zero_of_far.solution

end

end RH.LatchClose.FirstRung
