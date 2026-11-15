-- GENERATED statement from intake/raw/plans_2026-11-12/door_h3_level_two/Bounds.lean@18a87634 (whole file; commit 18a87634, plans 2026-11-12/door h3 level two: Bounds) :: RH.DoorH3.sinh_le_poly
-- (intake copy intake/raw/plans_2026-11-12/door_h3_level_two/Bounds.lean; laid out at the pin as module Plans.Nov12.Bounds = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorH3_sinh_le_poly
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.DoorH3

noncomputable section
open MeasureTheory Real

/-- `sinh u ≤ u + u³/6 + u⁵/100` for `0 ≤ u ≤ 1`, from the exponential series with remainder. -/
@[blueprint "thm:rh-doorh3-sinh-le-poly"]
lemma sinh_le_poly {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : sinh u ≤ u + u ^ 3 / 6 + u ^ 5 / 100 := by p2m_exact_reverting @P2MW.S_RH_DoorH3_sinh_le_poly.solution

end

end RH.DoorH3
