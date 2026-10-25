-- GENERATED from new-physics/brandt_bridge/BrandtBridge/BrandtTower.lean @ 677706748
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). Def bundle Def_RH_BrandtTower_Tower: eip, photon, BrandtTower.
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace RH

noncomputable section
open scoped BigOperators
open Complex Matrix

namespace BrandtTower

/-- The Eichler inner product with weights `wt`: `Σ conj(u_i) v_i / w_i`. -/
def eip {H : ℕ} (wt : Fin H → ℝ) (u v : Fin H → ℂ) : ℂ :=
  ∑ i, (starRingEnd ℂ) (u i) * v i * (((wt i)⁻¹ : ℝ) : ℂ)

/-- The photon: the all-ones vector. -/
def photon (H : ℕ) : Fin H → ℂ := fun _ => 1

/-- **The Brandt tower at level `p`**, in the thesis's form. -/
structure _root_.RH.BrandtTower (p : ℕ) where
  H : ℕ
  T : ℕ → Matrix (Fin H) (Fin H) ℂ
  T_one : T 1 = 1
  T_star : ∀ n i j, (starRingEnd ℂ) (T n i j) = T n i j
  T_mul : ∀ m n, Nat.Coprime m n → T (m * n) = T m * T n
  T_rec : ∀ ℓ k, ℓ.Prime → Nat.Coprime ℓ p →
    T (ℓ ^ (k + 2)) = T ℓ * T (ℓ ^ (k + 1)) - ((ℓ : ℝ) : ℂ) • T (ℓ ^ k)
  weight : Fin H → ℝ
  weight_pos : ∀ i, 0 < weight i
  /-- Eichler's relation: `T n` is self-adjoint for the weighted inner product. -/
  eichler : ∀ n i j, T n i j * ((weight j : ℝ) : ℂ) = T n j i * ((weight i : ℝ) : ℂ)
  /-- The photon law: row sums `σ₁(n)` away from the level. -/
  photon_eigen : ∀ n, Nat.Coprime n p →
    T n *ᵥ photon H = (((ArithmeticFunction.sigma 1 n : ℕ) : ℝ) : ℂ) • photon H
  /-- **Ramanujan at the primes, on the cusp space (Deligne 1974, input).** -/
  ramanujan : ∀ ℓ, ℓ.Prime → Nat.Coprime ℓ p → ∀ w : Fin H → ℂ, eip weight (photon H) w = 0 →
    ‖eip weight w (T ℓ *ᵥ w)‖ ≤ 2 * Real.sqrt ℓ * (eip weight w w).re
  /-- **The level (Tom, 2026-10-24).** The level is a prime and `T p` is the Atkin–Lehner / Frobenius involution on the
  supersingular cells: an involution, commuting with every `T n`, multiplicative at the level (`T (p m) = T p · T m`), and
  fixing the photon. -/
  level_prime : p.Prime
  T_level_sq : T p * T p = 1
  T_level_comm : ∀ n, T p * T n = T n * T p
  T_level_mul : ∀ m, T (p * m) = T p * T m
  photon_level : T p *ᵥ photon H = photon H

variable {p : ℕ} (B : BrandtTower p)

/-! ### The Eichler inner product -/

/-! ### Self-adjointness and the photon -/

/-! ### The exact photon/cusp split -/

/-! ### The Chebyshev bound for a symmetric operator (real-variable and spectral parts) -/

/-! ### Transport to Mathlib's Euclidean space -/

end BrandtTower

end

end RH
