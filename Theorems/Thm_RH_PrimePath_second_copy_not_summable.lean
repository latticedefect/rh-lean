-- GENERATED statement from intake/raw/plans_2026-11-07/fold_rungs/PrimePath.lean@a6d663e4 (whole file; commit a6d663e4, the path the primes take down the rungs: two copies of the primes per rung, their mirror and merge at rung 2, the summability edge sigma > 1, the photon eigenvalue and the Ramanujan edge) :: RH.PrimePath.second_copy_not_summable
-- (intake copy intake/raw/plans_2026-11-07/fold_rungs/PrimePath.lean; laid out at the pin as module Plans.Nov07.PrimePath = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit49 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_PrimePath_second_copy_not_summable
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.PrimePath

section
open Complex
open scoped ArithmeticFunction.vonMangoldt

/-- For `D ≥ 0`, `Σ Λ(n) n^{−(1 − D/4)}` diverges. Proof path: the rung route; the second copy of the primes never converges on the midline. -/
@[blueprint "thm:rh-primepath-second-copy-not-summable"]
theorem second_copy_not_summable {D : ℝ} (hD : 0 ≤ D) :
    ¬ Summable (fun n : ℕ => Λ n * (n : ℝ) ^ (-(1 - D / 4))) := by p2m_exact_reverting @P2MW.S_RH_PrimePath_second_copy_not_summable.solution

end

end RH.PrimePath
