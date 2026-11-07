-- GENERATED statement from intake/raw/plans_2026-11-03/horn_v2/HornWick.lean@348a7cff (whole file; commit 348a7cff, the jitterbug / photon-shedding / Brandt-level route: rh_of_shedIsWeil, rh_of_door (kept whole; Part A, a copy of ArchSplit, stays as unnoded helpers)) :: RH.Plans.HornWick.Ladder.pow_succ_eq
-- (intake copy intake/raw/plans_2026-11-03/horn_v2/HornWick.lean; laid out at the pin as module Plans.Nov03.HornWick = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_HornWick_Ladder_pow_succ_eq
import Definitions.Def_RH_Triangle_HornWick
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Real.Basic

namespace RH.HornWick.Ladder

section
open scoped Real
variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- If x·x = t·x - d·1 in a K-algebra, then x^(n+1) = a_{n+1}·x - (d·a_n)·1 where a = chebA t d. -/
@[blueprint "thm:rh-hornwick-ladder-pow-succ-eq"]
theorem pow_succ_eq {x : A} {t d : K} (h : x * x = t • x - d • (1 : A)) (n : ℕ) :
    x ^ (n + 1) = chebA t d (n + 1) • x - (d * chebA t d n) • (1 : A) := by p2m_exact_reverting @P2MW.S_RH_HornWick_Ladder_pow_succ_eq.solution

end

end RH.HornWick.Ladder
