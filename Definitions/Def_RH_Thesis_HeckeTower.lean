-- GENERATED definitions from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/HeckeLOperator.lean@677706748 :: RHClose.HeckeLOperator.HeckeTower, RHClose.HeckeLOperator.photon, RHClose.HeckeLOperator.localSeries, RHClose.HeckeLOperator.pencil, RHClose.HeckeLOperator.heckeL, RHClose.HeckeLOperator.sigmaRestricted
-- (intake copy intake/raw/thesis_rh/lean_rh_final/RHClose/HeckeLOperator.lean; laid out at the pin as module RHClose.HeckeLOperator = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit10 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Thesis.HeckeLOperator

open Matrix ArithmeticFunction

/-- **A Hecke tower at level `N` of rank `H`**: the laws of a Brandt tower, level-generic. -/
structure HeckeTower (H N : ℕ) where
  /-- the Hecke operators `T_n`, one integer matrix per index -/
  T : ℕ → Matrix (Fin H) (Fin H) ℤ
  T_one : T 1 = 1
  commute : ∀ m n, T m * T n = T n * T m
  /-- Hecke multiplicativity on coprime indices -/
  multiplicative : ∀ m n, Nat.Coprime m n → T m * T n = T (m * n)
  /-- the prime-power recursion (the Ihara pencil), at good primes -/
  recursion : ∀ p k, Nat.Prime p → ¬ p ∣ N →
    T (p ^ (k + 2)) = T p * T (p ^ (k + 1)) - (p : ℤ) • T (p ^ k)
  /-- entries are counts -/
  nonneg : ∀ n i j, 0 ≤ T n i j
  /-- the Ward identity at good primes: the all-ones vector is a `(p+1)`-eigenvector -/
  ward_prime : ∀ p, Nat.Prime p → ¬ p ∣ N →
    T p *ᵥ (fun _ => (1 : ℤ)) = ((p : ℤ) + 1) • (fun _ => (1 : ℤ))

variable {H N : ℕ}

/-- the photon: the all-ones vector -/
def photon (H : ℕ) : Fin H → ℤ := fun _ => 1

/-- The local Hecke series at `p`, `Σ_k T_{p^k} X^k`, in the power-series ring over the matrix ring. -/
noncomputable def localSeries (S : HeckeTower H N) (p : ℕ) :
    PowerSeries (Matrix (Fin H) (Fin H) ℤ) :=
  PowerSeries.mk fun k => S.T (p ^ k)

/-- The Ihara pencil at `p`, `1 − T_p X + p X²`. -/
noncomputable def pencil (S : HeckeTower H N) (p : ℕ) : PowerSeries (Matrix (Fin H) (Fin H) ℤ) :=
  1 - PowerSeries.C (S.T p) * PowerSeries.X + PowerSeries.C ((p : ℤ) • (1 : Matrix (Fin H) (Fin H) ℤ)) * PowerSeries.X ^ 2

/-- **The Hecke `L`-operator** at level `N`: the matrix-valued Dirichlet series over the good indices,
`L(s) = Σ_{(n,N)=1} n^{−s}·T_n` (entries cast to `ℂ`); a `tsum`, as Mathlib's `LSeries` is. -/
noncomputable def heckeL (S : HeckeTower H N) (s : ℂ) : Matrix (Fin H) (Fin H) ℂ :=
  ∑' n : ℕ, if Nat.Coprime n N ∧ 0 < n then ((n : ℂ) ^ (-s)) • (S.T n).map (Int.cast : ℤ → ℂ) else 0

/-- The restricted `σ₁` series: the photon eigenvalue's Dirichlet coefficients. -/
noncomputable def sigmaRestricted (N : ℕ) : ℕ → ℂ :=
  fun n => if Nat.Coprime n N ∧ 0 < n then (sigma 1 n : ℂ) else 0

end RH.Thesis.HeckeLOperator
