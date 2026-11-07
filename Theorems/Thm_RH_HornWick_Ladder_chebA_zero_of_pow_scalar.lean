-- GENERATED statement from intake/raw/plans_2026-11-03/horn_v2/HornWick.lean@348a7cff (whole file; commit 348a7cff, the jitterbug / photon-shedding / Brandt-level route: rh_of_shedIsWeil, rh_of_door (kept whole; Part A, a copy of ArchSplit, stays as unnoded helpers)) :: RH.Plans.HornWick.Ladder.chebA_zero_of_pow_scalar
-- (intake copy intake/raw/plans_2026-11-03/horn_v2/HornWick.lean; laid out at the pin as module Plans.Nov03.HornWick = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_HornWick_Ladder_chebA_zero_of_pow_scalar
import Definitions.Def_RH_Triangle_HornWick
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Real.Basic

namespace RH.HornWick.Ladder

section
open scoped Real
variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- If x·x = t·x - d·1, x is not a scalar and x^(n+1) = c·1, then chebA t d (n+1) = 0. -/
@[blueprint "thm:rh-hornwick-ladder-cheba-zero-of-pow-scalar"]
theorem chebA_zero_of_pow_scalar {x : A} {t d : K} (h : x * x = t • x - d • (1 : A)) (hx : NonScalar (K := K) x)
    {n : ℕ} {c : K} (hc : x ^ (n + 1) = c • (1 : A)) : chebA t d (n + 1) = 0 := by p2m_exact_reverting @P2MW.S_RH_HornWick_Ladder_chebA_zero_of_pow_scalar.solution

end

end RH.HornWick.Ladder
