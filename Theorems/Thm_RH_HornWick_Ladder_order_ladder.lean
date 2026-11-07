-- GENERATED statement from intake/raw/plans_2026-11-03/horn_v2/HornWick.lean@348a7cff (whole file; commit 348a7cff, the jitterbug / photon-shedding / Brandt-level route: rh_of_shedIsWeil, rh_of_door (kept whole; Part A, a copy of ArchSplit, stays as unnoded helpers)) :: RH.Plans.HornWick.Ladder.order_ladder
-- (intake copy intake/raw/plans_2026-11-03/horn_v2/HornWick.lean; laid out at the pin as module Plans.Nov03.HornWick = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_HornWick_Ladder_order_ladder
import Definitions.Def_RH_Triangle_HornWick
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.HornWick.Ladder

section
open scoped Real
open Real

/-- For d > 0, t² < 4d, n ≥ 1 and chebA t d n = 0, there is an integer 0 < k < n with t²/d = 4 cos²(kπ/n). -/
@[blueprint "thm:rh-hornwick-ladder-order-ladder"]
theorem order_ladder {t d : ℝ} (hd : 0 < d) (ht : t ^ 2 < 4 * d) {n : ℕ} (hn : 1 ≤ n) (h : chebA t d n = 0) :
    ∃ k : ℤ, 0 < k ∧ k < n ∧ t ^ 2 / d = 4 * Real.cos ((k : ℝ) * π / n) ^ 2 := by p2m_exact_reverting @P2MW.S_RH_HornWick_Ladder_order_ladder.solution

end

end RH.HornWick.Ladder
