-- GENERATED statement from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/HeckeLOperator.lean@677706748 :: RHClose.HeckeLOperator.ward_all
-- (intake copy intake/raw/thesis_rh/lean_rh_final/RHClose/HeckeLOperator.lean; laid out at the pin as module RHClose.HeckeLOperator = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit10 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_HeckeLOperator_ward_all
import Definitions.Def_RH_Thesis_HeckeTower
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Misc

namespace RH.Thesis.HeckeLOperator

open Matrix ArithmeticFunction
variable {H N : ℕ}

/-- **Ward at every good index**: `T_n 𝟙 = σ₁(n)·𝟙` for `(n, N) = 1`, by multiplicativity of `T` and of
`σ₁` (`isMultiplicative_sigma`) over the prime factorisation (`Nat.recOnPosPrimePosCoprime`). -/
@[blueprint "thm:thesis-heckeloperator-ward-all"]
theorem ward_all (S : HeckeTower H N) (n : ℕ) (hn : 0 < n) (hcop : Nat.Coprime n N) :
    S.T n *ᵥ photon H = (sigma 1 n : ℤ) • photon H := by p2m_exact_reverting @P2MW.S_RH_Thesis_HeckeLOperator_ward_all.solution

end RH.Thesis.HeckeLOperator
