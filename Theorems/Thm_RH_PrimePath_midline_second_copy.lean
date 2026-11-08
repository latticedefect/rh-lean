-- GENERATED statement from intake/raw/plans_2026-11-07/fold_rungs/PrimePath.lean@a6d663e4 (whole file; commit a6d663e4, the path the primes take down the rungs: two copies of the primes per rung, their mirror and merge at rung 2, the summability edge sigma > 1, the photon eigenvalue and the Ramanujan edge) :: RH.PrimePath.midline_second_copy
-- (intake copy intake/raw/plans_2026-11-07/fold_rungs/PrimePath.lean; laid out at the pin as module Plans.Nov07.PrimePath = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit49 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_PrimePath_midline_second_copy
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

namespace RH.PrimePath

section
open Complex
open scoped ArithmeticFunction.vonMangoldt

/-- On the midline `w = D/4 + iτ`, `w − D/2 + 1 = (1 − D/4) + iτ`. Proof path: the rung route; the second copy of the primes sits at real part `1 − D/4`. -/
@[blueprint "thm:rh-primepath-midline-second-copy"]
theorem midline_second_copy (D τ : ℝ) :
    ((D : ℂ) / 4 + τ * I) - (D : ℂ) / 2 + 1 = ((1 - D / 4 : ℝ) : ℂ) + τ * I := by p2m_exact_reverting @P2MW.S_RH_PrimePath_midline_second_copy.solution

end

end RH.PrimePath
