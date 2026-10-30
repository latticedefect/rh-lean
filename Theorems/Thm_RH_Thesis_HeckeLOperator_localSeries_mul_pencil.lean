-- GENERATED statement from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/HeckeLOperator.lean@677706748 :: RHClose.HeckeLOperator.localSeries_mul_pencil
-- (intake copy intake/raw/thesis_rh/lean_rh_final/RHClose/HeckeLOperator.lean; laid out at the pin as module RHClose.HeckeLOperator = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit10 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_HeckeLOperator_localSeries_mul_pencil
import Definitions.Def_RH_Thesis_HeckeTower
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Basic

namespace RH.Thesis.HeckeLOperator

open Matrix ArithmeticFunction
variable {H N : ℕ}

/-- **The local Euler factor**: `(Σ_k T_{p^k} X^k)·(1 − T_p X + p X²) = 1` — the recursion, coefficient by
coefficient; no convergence, no analysis. -/
@[blueprint "thm:thesis-heckeloperator-localseries-mul-pencil"]
theorem localSeries_mul_pencil (S : HeckeTower H N) (p : ℕ) (hp : Nat.Prime p) (hN : ¬ p ∣ N) :
    localSeries S p * pencil S p = 1 := by p2m_exact_reverting @P2MW.S_RH_Thesis_HeckeLOperator_localSeries_mul_pencil.solution

end RH.Thesis.HeckeLOperator
