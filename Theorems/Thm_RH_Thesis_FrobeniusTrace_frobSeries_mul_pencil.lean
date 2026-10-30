-- GENERATED statement from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/FrobeniusTrace.lean@677706748 :: RHClose.FrobeniusTrace.frobSeries_mul_pencil
-- (intake copy intake/raw/thesis_rh/lean_rh_final/RHClose/FrobeniusTrace.lean; laid out at the pin as module RHClose.FrobeniusTrace = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit10 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_FrobeniusTrace_frobSeries_mul_pencil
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
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Basic

namespace RH.Thesis.FrobeniusTrace

open Matrix Polynomial RH.Thesis.HeckeLOperator
variable {H N : ℕ}

/-- **Newton's identity**: `(Σ_{k≥1} Tr(F_p^k) X^k)·(1 − T_p X + p X²) = T_p X − 2p X²` — i.e. the Frobenius
trace series is `−X·pencil'/pencil`, the logarithmic derivative of the local Euler factor, as a finite algebraic
identity. No tower law is used: this is the Dickson recursion alone. -/
@[blueprint "thm:thesis-frobeniustrace-frobseries-mul-pencil"]
theorem frobSeries_mul_pencil (S : HeckeTower H N) (p : ℕ) :
    frobSeries S p * pencil S p
      = PowerSeries.C (S.T p) * PowerSeries.X
        - PowerSeries.C (((2 : ℤ) * p) • (1 : Matrix (Fin H) (Fin H) ℤ)) * PowerSeries.X ^ 2 := by p2m_exact_reverting @P2MW.S_RH_Thesis_FrobeniusTrace_frobSeries_mul_pencil.solution

end RH.Thesis.FrobeniusTrace
