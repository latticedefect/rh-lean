-- GENERATED statement from intake/raw/plans_2026-11-12/door_h3_level_two/Bounds.lean@18a87634 (whole file; commit 18a87634, plans 2026-11-12/door h3 level two: Bounds) :: RH.DoorH3.cosT_bound
-- (intake copy intake/raw/plans_2026-11-12/door_h3_level_two/Bounds.lean; laid out at the pin as module Plans.Nov12.Bounds = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorH3_cosT_bound
import Definitions.Def_U63_Bounds
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.DoorH3

noncomputable section
open MeasureTheory Real

/-- Taylor remainder for cosine: `|cos x − cosT M x| ≤ 2|x|^{2M}/(2M)!` for `|x| ≤ M`. -/
@[blueprint "thm:rh-doorh3-cost-bound"]
lemma cosT_bound (M : ℕ) (x : ℝ) (hx : |x| ≤ M) :
    |cos x - cosT M x| ≤ 2 * (|x| ^ (2 * M) / ((2 * M).factorial : ℝ)) := by p2m_exact_reverting @P2MW.S_RH_DoorH3_cosT_bound.solution

end

end RH.DoorH3
