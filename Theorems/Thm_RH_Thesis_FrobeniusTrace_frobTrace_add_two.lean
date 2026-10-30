-- GENERATED statement from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/FrobeniusTrace.lean@677706748 :: RHClose.FrobeniusTrace.frobTrace_add_two
-- (intake copy intake/raw/thesis_rh/lean_rh_final/RHClose/FrobeniusTrace.lean; laid out at the pin as module RHClose.FrobeniusTrace = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit10 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_FrobeniusTrace_frobTrace_add_two
import Definitions.Def_RH_Thesis_Frobenius
import Definitions.Def_RH_Thesis_HeckeTower
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Thesis.FrobeniusTrace

open Matrix Polynomial RH.Thesis.HeckeLOperator
variable {H N : ℕ}

/-- The Frobenius power sums obey the Ihara recursion with initial data `(2, T_p)` (Newton). -/
@[blueprint "thm:thesis-frobeniustrace-frobtrace-add-two"]
theorem frobTrace_add_two (S : HeckeTower H N) (p k : ℕ) :
    frobTrace S p (k + 2) = S.T p * frobTrace S p (k + 1) - (p : ℤ) • frobTrace S p k := by p2m_exact_reverting @P2MW.S_RH_Thesis_FrobeniusTrace_frobTrace_add_two.solution

end RH.Thesis.FrobeniusTrace
