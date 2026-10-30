-- GENERATED statement from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/FrobeniusTrace.lean@677706748 :: RHClose.FrobeniusTrace.pencil_mul_localSeries
-- (intake copy intake/raw/thesis_rh/lean_rh_final/RHClose/FrobeniusTrace.lean; laid out at the pin as module RHClose.FrobeniusTrace = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit10 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_FrobeniusTrace_pencil_mul_localSeries
import Definitions.Def_RH_Thesis_HeckeTower
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Basic

namespace RH.Thesis.FrobeniusTrace

open Matrix Polynomial RH.Thesis.HeckeLOperator
variable {H N : ℕ}

/-- The pencil is a two-sided inverse of the local series: `(1 − T_p X + p X²)·(Σ_k T_{p^k} X^k) = 1`
(the recursion has `T_p` on the left, so this is the direct order; `localSeries_mul_pencil` is the other). -/
@[blueprint "thm:thesis-frobeniustrace-pencil-mul-localseries"]
theorem pencil_mul_localSeries (S : HeckeTower H N) (p : ℕ) (hp : Nat.Prime p) (hN : ¬ p ∣ N) :
    pencil S p * localSeries S p = 1 := by p2m_exact_reverting @P2MW.S_RH_Thesis_FrobeniusTrace_pencil_mul_localSeries.solution

end RH.Thesis.FrobeniusTrace
