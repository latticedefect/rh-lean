-- GENERATED statement from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/FrobeniusTrace.lean@677706748 :: RHClose.FrobeniusTrace.T_prime_pow_eq_dickson
-- (intake copy intake/raw/thesis_rh/lean_rh_final/RHClose/FrobeniusTrace.lean; laid out at the pin as module RHClose.FrobeniusTrace = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit10 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_FrobeniusTrace_T_prime_pow_eq_dickson
import Definitions.Def_RH_Thesis_HeckeTower
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.RingTheory.Polynomial.Dickson

namespace RH.Thesis.FrobeniusTrace

open Matrix Polynomial RH.Thesis.HeckeLOperator
variable {H N : ℕ}

/-- **The tower is the second-kind Dickson polynomial in `T_p`**: `T_{p^k} = dickson 2 p k (T_p)` at good `p`. -/
@[blueprint "thm:thesis-frobeniustrace-t-prime-pow-eq-dickson"]
theorem T_prime_pow_eq_dickson (S : HeckeTower H N) (p : ℕ) (hp : Nat.Prime p) (hN : ¬ p ∣ N) :
    ∀ k, S.T (p ^ k) = aeval (S.T p) (dickson 2 (p : ℤ) k) := by p2m_exact_reverting @P2MW.S_RH_Thesis_FrobeniusTrace_T_prime_pow_eq_dickson.solution

end RH.Thesis.FrobeniusTrace
