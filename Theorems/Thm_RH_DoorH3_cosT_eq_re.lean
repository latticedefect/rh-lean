-- GENERATED statement from intake/raw/plans_2026-11-12/door_h3_level_two/Bounds.lean@18a87634 (whole file; commit 18a87634, plans 2026-11-12/door h3 level two: Bounds) :: RH.DoorH3.cosT_eq_re
-- (intake copy intake/raw/plans_2026-11-12/door_h3_level_two/Bounds.lean; laid out at the pin as module Plans.Nov12.Bounds = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorH3_cosT_eq_re
import Definitions.Def_U63_Bounds
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.DoorH3

noncomputable section
open MeasureTheory Real

@[blueprint "thm:rh-doorh3-cost-eq-re"]
lemma cosT_eq_re (M : ℕ) (x : ℝ) :
    cosT M x = (∑ m ∈ Finset.range (2 * M), ((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)).re := by p2m_exact_reverting @P2MW.S_RH_DoorH3_cosT_eq_re.solution

end

end RH.DoorH3
