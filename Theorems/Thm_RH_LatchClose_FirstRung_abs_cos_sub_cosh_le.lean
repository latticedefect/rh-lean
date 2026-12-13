-- GENERATED statement from intake/raw/plans_2026-11-20/level_join/FirstRung.lean@1d36b0bb8 (whole file; commit 1d36b0bb8, plans 2026-11-20/level join: FirstRung) :: RH.LatchClose.FirstRung.abs_cos_sub_cosh_le
-- (intake copy intake/raw/plans_2026-11-20/level_join/FirstRung.lean; laid out at the pin as module Plans.Nov20.FirstRung = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LatchClose_FirstRung_abs_cos_sub_cosh_le
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.LatchClose.FirstRung

noncomputable section
open MeasureTheory Set RH.BrandtLatch RH.BoundGivesHeat
open scoped ArithmeticFunction

@[blueprint "thm:rh-latchclose-firstrung-abs-cos-sub-cosh-le"]
lemma abs_cos_sub_cosh_le {τ T w a : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ T) (hw : |w| ≤ a) (ha : a ≤ 1) :
    |Real.cos (τ * w) - Real.cosh (w / 2)| ≤ (T ^ 2 / 2 + 1 / 4) * a ^ 2 := by p2m_exact_reverting @P2MW.S_RH_LatchClose_FirstRung_abs_cos_sub_cosh_le.solution

end

end RH.LatchClose.FirstRung
