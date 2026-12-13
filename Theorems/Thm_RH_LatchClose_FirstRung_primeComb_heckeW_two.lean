-- GENERATED statement from intake/raw/plans_2026-11-20/level_join/FirstRung.lean@1d36b0bb8 (whole file; commit 1d36b0bb8, plans 2026-11-20/level join: FirstRung) :: RH.LatchClose.FirstRung.primeComb_heckeW_two
-- (intake copy intake/raw/plans_2026-11-20/level_join/FirstRung.lean; laid out at the pin as module Plans.Nov20.FirstRung = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LatchClose_FirstRung_primeComb_heckeW_two
import Definitions.Def_RH_NaturalHodge
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.LatchClose.FirstRung
local notation "L2" => Real.log 2

noncomputable section
open MeasureTheory Set RH.Thesis RH.BrandtLatch RH.BoundGivesHeat
open scoped ArithmeticFunction

/-- On the rung `4 < y < 5`, with `v` supported in `|w| ≤ a`, `2a < 2 log 2 − log 3`: the prime comb of `T₂ v` is
`log 2 · ∫ v²`, the prime power `4` alone. Proof path: the positive part of the deficit at `q = 2`. -/
@[blueprint "thm:rh-latchclose-firstrung-primecomb-heckew-two"]
theorem primeComb_heckeW_two {v : ℝ → ℝ} {a y : ℝ} (hs : ∀ u, a < |u| → v u = 0) (ha0 : 0 ≤ a)
    (hkey : 2 * a < 2 * L2 - Real.log 3) (hl3 : L2 < Real.log 3) (hy4 : 4 ≤ y) (hy5 : y < 5) :
    primeComb y (RH.NaturalHodge.heckeW 2 v) = L2 * ∫ w, v w ^ 2 := by p2m_exact_reverting @P2MW.S_RH_LatchClose_FirstRung_primeComb_heckeW_two.solution

end

end RH.LatchClose.FirstRung
