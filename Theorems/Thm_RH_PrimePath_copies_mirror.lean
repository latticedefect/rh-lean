-- GENERATED statement from intake/raw/plans_2026-11-07/fold_rungs/PrimePath.lean@a6d663e4 (whole file; commit a6d663e4, the path the primes take down the rungs: two copies of the primes per rung, their mirror and merge at rung 2, the summability edge sigma > 1, the photon eigenvalue and the Ramanujan edge) :: RH.PrimePath.copies_mirror
-- (intake copy intake/raw/plans_2026-11-07/fold_rungs/PrimePath.lean; laid out at the pin as module Plans.Nov07.PrimePath = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit49 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_PrimePath_copies_mirror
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

/-- `D/4` and `1 − D/4` average to `½`. Proof path: the rung route; the two copies of the primes are mirror images about the critical line. -/
@[blueprint "thm:rh-primepath-copies-mirror"]
theorem copies_mirror (D : ℝ) : (D / 4 + (1 - D / 4)) / 2 = 1 / 2 := by p2m_exact_reverting @P2MW.S_RH_PrimePath_copies_mirror.solution

end

end RH.PrimePath
