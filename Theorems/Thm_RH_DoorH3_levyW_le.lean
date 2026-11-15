-- GENERATED statement from intake/raw/plans_2026-11-12/door_h3_level_two/Bounds.lean@18a87634 (whole file; commit 18a87634, plans 2026-11-12/door h3 level two: Bounds) :: RH.DoorH3.levyW_le
-- (intake copy intake/raw/plans_2026-11-12/door_h3_level_two/Bounds.lean; laid out at the pin as module Plans.Nov12.Bounds = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorH3_levyW_le
import Definitions.Def_U63_ConnesQuadProp41
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.DoorH3

noncomputable section
open MeasureTheory RH.ConnesVS RH.ConnesVSQuad Real

/-- **Upper bound for the Lévy weight.** `w(y) ≤ 1/y + 1/2 − y/26` for `0 < y ≤ 1`. On the path: an upper bound for the
energy of an explicit even trial vector. -/
@[blueprint "thm:rh-doorh3-levyw-le"]
lemma levyW_le {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) : levyW y ≤ 1 / y + (1 / 2 - y / 26) := by p2m_exact_reverting @P2MW.S_RH_DoorH3_levyW_le.solution

end

end RH.DoorH3
