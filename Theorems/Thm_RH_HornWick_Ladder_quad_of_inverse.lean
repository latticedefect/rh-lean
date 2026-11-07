-- GENERATED statement from intake/raw/plans_2026-11-03/horn_v2/HornWick.lean@348a7cff (whole file; commit 348a7cff, the jitterbug / photon-shedding / Brandt-level route: rh_of_shedIsWeil, rh_of_door (kept whole; Part A, a copy of ArchSplit, stays as unnoded helpers)) :: RH.Plans.HornWick.Ladder.quad_of_inverse
-- (intake copy intake/raw/plans_2026-11-03/horn_v2/HornWick.lean; laid out at the pin as module Plans.Nov03.HornWick = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_HornWick_Ladder_quad_of_inverse
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Real.Basic

namespace RH.HornWick.Ladder

section
open scoped Real

/-- If `z·y = 1` and `y + z = t` (an integer) in a ring, then `y·y = t•y - 1•1`. -/
@[blueprint "thm:rh-hornwick-ladder-quad-of-inverse"]
theorem quad_of_inverse {A : Type*} [Ring A] {y z : A} (hzy : z * y = 1) {t : ℤ}
    (hs : y + z = (t : A)) : y * y = (t : ℤ) • y - (1 : ℤ) • (1 : A) := by p2m_exact_reverting @P2MW.S_RH_HornWick_Ladder_quad_of_inverse.solution

end

end RH.HornWick.Ladder
