-- GENERATED statement from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/FrobeniusTrace.lean@677706748 :: RHClose.FrobeniusTrace.frobTrace_eq_T_sub
-- (intake copy intake/raw/thesis_rh/lean_rh_final/RHClose/FrobeniusTrace.lean; laid out at the pin as module RHClose.FrobeniusTrace = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit10 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_FrobeniusTrace_frobTrace_eq_T_sub
import Definitions.Def_RH_Thesis_Frobenius
import Definitions.Def_RH_Thesis_HeckeTower
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Thesis.FrobeniusTrace

open Matrix Polynomial RH.Thesis.HeckeLOperator
variable {H N : ℕ}

/-- **Closed form**: `α^{k+2} + ᾱ^{k+2} = T_{p^{k+2}} − p·T_{p^k}` (first kind = second kind minus `p` times the
second kind two steps down). -/
@[blueprint "thm:thesis-frobeniustrace-frobtrace-eq-t-sub"]
theorem frobTrace_eq_T_sub (S : HeckeTower H N) (p : ℕ) (hp : Nat.Prime p) (hN : ¬ p ∣ N) (k : ℕ) :
    frobTrace S p (k + 2) = S.T (p ^ (k + 2)) - (p : ℤ) • S.T (p ^ k) := by p2m_exact_reverting @P2MW.S_RH_Thesis_FrobeniusTrace_frobTrace_eq_T_sub.solution

end RH.Thesis.FrobeniusTrace
