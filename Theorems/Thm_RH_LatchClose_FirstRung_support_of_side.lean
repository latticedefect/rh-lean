-- GENERATED statement from intake/raw/plans_2026-11-20/level_join/FirstRung.lean@1d36b0bb8 (whole file; commit 1d36b0bb8, plans 2026-11-20/level join: FirstRung) :: RH.LatchClose.FirstRung.support_of_side
-- (intake copy intake/raw/plans_2026-11-20/level_join/FirstRung.lean; laid out at the pin as module Plans.Nov20.FirstRung = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LatchClose_FirstRung_support_of_side
import Definitions.Def_RH_NaturalHodge
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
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

/-- If `v` and `T₂ v` are windows of level `y`, then `v` vanishes outside `|w| ≤ log y / 2 − log 2`. Proof path: the
support the whole rung is read from. -/
@[blueprint "thm:rh-latchclose-firstrung-support-of-side"]
theorem support_of_side {y : ℝ} {v : ℝ → ℝ} (hv : IsWindow y v) (hTv : IsWindow y (RH.NaturalHodge.heckeW 2 v))
    (u : ℝ) (hu : Real.log y / 2 - L2 < |u|) : v u = 0 := by p2m_exact_reverting @P2MW.S_RH_LatchClose_FirstRung_support_of_side.solution

end

end RH.LatchClose.FirstRung
