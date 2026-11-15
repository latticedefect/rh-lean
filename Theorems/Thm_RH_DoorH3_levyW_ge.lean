-- GENERATED statement from intake/raw/plans_2026-11-12/door_h3_level_two/Bounds.lean@18a87634 (whole file; commit 18a87634, plans 2026-11-12/door h3 level two: Bounds) :: RH.DoorH3.levyW_ge
-- (intake copy intake/raw/plans_2026-11-12/door_h3_level_two/Bounds.lean; laid out at the pin as module Plans.Nov12.Bounds = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorH3_levyW_ge
import Definitions.Def_U63_ConnesQuadProp41
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.DoorH3

noncomputable section
open MeasureTheory RH.ConnesVS RH.ConnesVSQuad Real

/-- **Lower bound for the Lévy weight.** `1/y + 1/2 − y/24 − y²/16 ≤ w(y)` for `0 < y ≤ 2`. On the path: `W_k ≥ Cin(πk)
+ ∫(1/2 − y/24 − y²/16)(1 − cos)`. -/
@[blueprint "thm:rh-doorh3-levyw-ge"]
lemma levyW_ge {y : ℝ} (hy : 0 < y) (hy2 : y ≤ 2) : 1 / y + (1 / 2 - y / 24 - y ^ 2 / 16) ≤ levyW y := by p2m_exact_reverting @P2MW.S_RH_DoorH3_levyW_ge.solution

end

end RH.DoorH3
