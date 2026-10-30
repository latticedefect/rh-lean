-- GENERATED statement from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/FrobeniusTrace.lean@677706748 :: RHClose.FrobeniusTrace.trace_frobenius_pow
-- (intake copy intake/raw/thesis_rh/lean_rh_final/RHClose/FrobeniusTrace.lean; laid out at the pin as module RHClose.FrobeniusTrace = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit10 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_FrobeniusTrace_trace_frobenius_pow
import Definitions.Def_RH_Thesis_Frobenius
import Definitions.Def_RH_Thesis_HeckeTower
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Trace

namespace RH.Thesis.FrobeniusTrace

open Matrix Polynomial RH.Thesis.HeckeLOperator
variable {H N : ℕ}

/-- **The trace of Frobenius**: `Tr(F_p^k) = α^k + ᾱ^k` — the block trace of the `k`-th power of the companion,
valued in the Hecke ring, is the `k`-th Frobenius power sum. -/
@[blueprint "thm:thesis-frobeniustrace-trace-frobenius-pow"]
theorem trace_frobenius_pow (S : HeckeTower H N) (p : ℕ) (k : ℕ) :
    (frobenius S p ^ k).trace = frobTrace S p k := by p2m_exact_reverting @P2MW.S_RH_Thesis_FrobeniusTrace_trace_frobenius_pow.solution

end RH.Thesis.FrobeniusTrace
