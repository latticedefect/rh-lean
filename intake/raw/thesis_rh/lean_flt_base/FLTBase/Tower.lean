import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Defs

/-!
# The carrier structures, verbatim from `lean_rh_final`

`HeckeTower` and `photon` are copied from `RHClose/HeckeLOperator.lean` §1; `InvolutedHeckeTower` and
`HeckeEichlerMetric` from `RHClose/InvoluteQToP.lean`. Same namespaces, same fields, so the tip's cone
(`ClippedGlobalClose`) reads them unchanged once it runs on this toolchain.
-/

namespace RHClose.HeckeLOperator

open Matrix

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

/-- the photon: the all-ones vector -/
def photon (H : ℕ) : Fin H → ℤ := fun _ => 1

end RHClose.HeckeLOperator

namespace RHClose.InvoluteQToP

open Matrix RHClose.HeckeLOperator

variable {H p : ℕ}

/-- A Hecke tower whose already-indexed level operator `T p` is an involution and fixes the photon. -/
structure InvolutedHeckeTower (H p : ℕ) where
  toHeckeTower : HeckeTower H p
  level_prime : Nat.Prime p
  level_involution : toHeckeTower.T p * toHeckeTower.T p = 1
  level_photon : toHeckeTower.T p *ᵥ photon H = photon H

/-- Eichler weights making every Hecke operator reversible in the reciprocal weighted metric. -/
structure HeckeEichlerMetric (S : InvolutedHeckeTower H p) where
  weight : Fin H → ℝ
  weight_pos : ∀ i, 0 < weight i
  eichler : ∀ n i j,
    (((S.toHeckeTower.T n i j : ℤ) : ℝ)) * weight j =
      (((S.toHeckeTower.T n j i : ℤ) : ℝ)) * weight i

end RHClose.InvoluteQToP
