-- GENERATED statement from intake/raw/plans_2026-11-12/door_h3_level_two/Bounds.lean@18a87634 (whole file; commit 18a87634, plans 2026-11-12/door h3 level two: Bounds) :: RH.DoorH3.poleCos_eq
-- (intake copy intake/raw/plans_2026-11-12/door_h3_level_two/Bounds.lean; laid out at the pin as module Plans.Nov12.Bounds = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorH3_poleCos_eq
import Definitions.Def_U63_LevelTwoForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.DoorH3

noncomputable section
open MeasureTheory Real

/-- **The pole entries in closed form.** `p_k = 4 sinh(L/2) (−1)^k / (1 + 4(πk/L)²)` for `L > 0`. -/
@[blueprint "thm:rh-doorh3-polecos-eq"]
lemma poleCos_eq {L : ℝ} (hL : 0 < L) (k : ℤ) :
    poleCos L k = 4 * sinh (L / 2) * (-1 : ℝ) ^ k / (1 + 4 * (π * k / L) ^ 2) := by p2m_exact_reverting @P2MW.S_RH_DoorH3_poleCos_eq.solution

end

end RH.DoorH3
