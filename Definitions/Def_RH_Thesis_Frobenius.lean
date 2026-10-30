-- GENERATED definitions from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/FrobeniusTrace.lean@677706748 :: RHClose.FrobeniusTrace.frobenius, RHClose.FrobeniusTrace.frobTrace, RHClose.FrobeniusTrace.frobSeries
-- (intake copy intake/raw/thesis_rh/lean_rh_final/RHClose/FrobeniusTrace.lean; laid out at the pin as module RHClose.FrobeniusTrace = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit10 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_Thesis_HeckeTower
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Logic.Equiv.Defs
import Mathlib.RingTheory.Polynomial.Dickson
import Mathlib.RingTheory.PowerSeries.Basic

namespace RH.Thesis.FrobeniusTrace

open Matrix Polynomial RH.Thesis.HeckeLOperator
variable {H N : ℕ}

/-- **The Frobenius companion at `p`**: `F_p = [[T_p, −p·1],[1, 0]]`, a `2×2` block matrix over the Hecke ring. -/
noncomputable def frobenius (S : HeckeTower H N) (p : ℕ) :
    Matrix (Fin 2) (Fin 2) (Matrix (Fin H) (Fin H) ℤ) :=
  !![S.T p, -((p : ℤ) • (1 : Matrix (Fin H) (Fin H) ℤ)); (1 : Matrix (Fin H) (Fin H) ℤ), 0]

/-- **The `k`-th Frobenius power sum** `α^k + ᾱ^k`, as a matrix: the first-kind Dickson polynomial
`dickson 1 p k` evaluated at `T_p`. -/
noncomputable def frobTrace (S : HeckeTower H N) (p : ℕ) (k : ℕ) : Matrix (Fin H) (Fin H) ℤ :=
  aeval (S.T p) (dickson 1 (p : ℤ) k)

/-- The generating function of Frobenius traces, `Σ_{k≥1} Tr(F_p^k) X^k`. -/
noncomputable def frobSeries (S : HeckeTower H N) (p : ℕ) : PowerSeries (Matrix (Fin H) (Fin H) ℤ) :=
  PowerSeries.mk fun k => if k = 0 then 0 else frobTrace S p k

end RH.Thesis.FrobeniusTrace
