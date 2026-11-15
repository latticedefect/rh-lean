-- GENERATED statement from intake/raw/plans_2026-11-12/door_h3_level_two/Bounds.lean@18a87634 (whole file; commit 18a87634, plans 2026-11-12/door h3 level two: Bounds) :: RH.DoorH3.cosT_succ_split
-- (intake copy intake/raw/plans_2026-11-12/door_h3_level_two/Bounds.lean; laid out at the pin as module Plans.Nov12.Bounds = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorH3_cosT_succ_split
import Definitions.Def_U63_Bounds
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.DoorH3

noncomputable section
open MeasureTheory Real

@[blueprint "thm:rh-doorh3-cost-succ-split"]
lemma cosT_succ_split (M : ℕ) (s : ℝ) (hM : 1 ≤ M) :
    1 - cosT M s = -∑ m ∈ Finset.range (M - 1), (-1 : ℝ) ^ (m + 1) * s ^ (2 * (m + 1)) /
      ((2 * (m + 1)).factorial : ℝ) := by p2m_exact_reverting @P2MW.S_RH_DoorH3_cosT_succ_split.solution

end

end RH.DoorH3
