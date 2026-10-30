-- GENERATED statement from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/FrobeniusTrace.lean@677706748 :: RHClose.FrobeniusTrace.frobenius_sq
-- (intake copy intake/raw/thesis_rh/lean_rh_final/RHClose/FrobeniusTrace.lean; laid out at the pin as module RHClose.FrobeniusTrace = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit10 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_FrobeniusTrace_frobenius_sq
import Definitions.Def_RH_Thesis_Frobenius
import Definitions.Def_RH_Thesis_HeckeTower
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Thesis.FrobeniusTrace

open Matrix Polynomial RH.Thesis.HeckeLOperator
variable {H N : ℕ}

/-- The companion satisfies its own pencil: `F_p² = T_p·F_p − p·1` (with `T_p` acting as the scalar block). -/
@[blueprint "thm:thesis-frobeniustrace-frobenius-sq"]
theorem frobenius_sq (S : HeckeTower H N) (p : ℕ) :
    frobenius S p ^ 2 = Matrix.scalar (Fin 2) (S.T p) * frobenius S p
      - (p : ℤ) • (1 : Matrix (Fin 2) (Fin 2) (Matrix (Fin H) (Fin H) ℤ)) := by p2m_exact_reverting @P2MW.S_RH_Thesis_FrobeniusTrace_frobenius_sq.solution

end RH.Thesis.FrobeniusTrace
