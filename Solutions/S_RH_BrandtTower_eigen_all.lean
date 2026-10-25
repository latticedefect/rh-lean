-- GENERATED from new-physics/brandt_bridge/BrandtBridge/Spectral.lean @ 677706748 :: BrandtBridge.Bridge.BrandtTower.eigen_all
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers ['Op_mul', 'Op_one', 'Op_rec', 'Op_toE', 'fromE_apply', 'fromE_toE', 'sq_pos', 'toE_apply', 'toE_fromE'] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_BrandtTower_eigen_all.solution`;
-- node dependencies imported as their Theorems/ stubs: [].
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_BrandtTower_Metric
import Definitions.Def_RH_BrandtTower_Euclid
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.GroupTheory.GroupAction.Hom
import Mathlib.GroupTheory.GroupAction.Ring
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- ---- from BrandtTower.lean
namespace RH

noncomputable section
open scoped BigOperators
open Complex Matrix

namespace BrandtTower

variable {p : ℕ} (B : BrandtTower p)

/-! ### The Eichler inner product -/

/-! ### Self-adjointness and the photon -/

/-! ### The exact photon/cusp split -/

/-! ### The Chebyshev bound for a symmetric operator (real-variable and spectral parts) -/

/-! ### Transport to Mathlib's Euclidean space -/

private lemma sq_pos (i : Fin B.H) : 0 < B.sq i := Real.sqrt_pos.2 (B.weight_pos i)

private lemma toE_apply (v : Fin B.H → ℂ) (i : Fin B.H) : B.toE v i = v i / (B.sq i : ℂ) := rfl

private lemma fromE_apply (x : EuclideanSpace ℂ (Fin B.H)) (i : Fin B.H) :
    B.fromE x i = (B.sq i : ℂ) * x i := rfl

private lemma toE_fromE (x : EuclideanSpace ℂ (Fin B.H)) : B.toE (B.fromE x) = x := by
  ext i
  have : (B.sq i : ℂ) ≠ 0 := by exact_mod_cast (B.sq_pos i).ne'
  simp only [toE_apply, fromE_apply]
  field_simp

private lemma fromE_toE (v : Fin B.H → ℂ) : B.fromE (B.toE v) = v := by
  ext i
  have : (B.sq i : ℂ) ≠ 0 := by exact_mod_cast (B.sq_pos i).ne'
  simp only [toE_apply, fromE_apply]
  field_simp

private lemma Op_toE (n : ℕ) (v : Fin B.H → ℂ) : B.Op n (B.toE v) = B.toE (B.T n *ᵥ v) := by
  simp [Op, fromE_toE]

end BrandtTower

end

end RH


-- ---- from Spectral.lean
namespace RH

noncomputable section
open scoped BigOperators
open Complex Matrix

namespace BrandtTower

variable {p : ℕ} (B : BrandtTower p)

private lemma Op_one (x : EuclideanSpace ℂ (Fin B.H)) : B.Op 1 x = x := by
  simp [Op, B.T_one, toE_fromE]

private lemma Op_mul {m n : ℕ} (h : Nat.Coprime m n) (x : EuclideanSpace ℂ (Fin B.H)) :
    B.Op (m * n) x = B.Op m (B.Op n x) := by
  have e : B.Op n x = B.toE (B.T n *ᵥ B.fromE x) := rfl
  have e2 : B.Op (m * n) x = B.toE (B.T (m * n) *ᵥ B.fromE x) := rfl
  rw [e, Op_toE, e2, B.T_mul m n h, Matrix.mulVec_mulVec]

private lemma Op_rec {ℓ : ℕ} (k : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (x : EuclideanSpace ℂ (Fin B.H)) :
    B.Op (ℓ ^ (k + 2)) x = B.Op ℓ (B.Op (ℓ ^ (k + 1)) x) - ((ℓ : ℝ) : ℂ) • B.Op (ℓ ^ k) x := by
  have e : B.Op (ℓ ^ (k + 1)) x = B.toE (B.T (ℓ ^ (k + 1)) *ᵥ B.fromE x) := rfl
  have e2 : B.Op (ℓ ^ (k + 2)) x = B.toE (B.T (ℓ ^ (k + 2)) *ᵥ B.fromE x) := rfl
  have e3 : B.Op (ℓ ^ k) x = B.toE (B.T (ℓ ^ k) *ᵥ B.fromE x) := rfl
  rw [e, Op_toE, e2, e3, B.T_rec ℓ k hℓ hℓp, Matrix.sub_mulVec, Matrix.mulVec_mulVec,
    Matrix.smul_mulVec, map_sub, map_smul]

/-- A joint eigenvector of the `T ℓ` at the primes `ℓ` prime to the level is an eigenvector of every `T n`,
`n ≥ 1` prime to the level (`T_mul` and the recursion `T_rec`). -/
lemma _root_.P2MW.S_RH_BrandtTower_eigen_all.solution (x : EuclideanSpace ℂ (Fin B.H))
    (hx : ∀ ℓ, ℓ.Prime → Nat.Coprime ℓ p → ∃ c : ℂ, B.Op ℓ x = c • x) :
    ∀ n, 0 < n → Nat.Coprime n p → ∃ c : ℂ, B.Op n x = c • x := by
  have hpow : ∀ ℓ, ℓ.Prime → Nat.Coprime ℓ p → ∀ k, (∃ c : ℂ, B.Op (ℓ ^ k) x = c • x) ∧
      (∃ c : ℂ, B.Op (ℓ ^ (k + 1)) x = c • x) := by
    intro ℓ hℓ hℓp k
    induction k with
    | zero =>
      refine ⟨⟨1, by simp [Op_one]⟩, ?_⟩
      simpa using hx ℓ hℓ hℓp
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      obtain ⟨c0, h0⟩ := ih.1
      obtain ⟨c1, h1⟩ := ih.2
      obtain ⟨c, hc⟩ := hx ℓ hℓ hℓp
      refine ⟨c * c1 - ((ℓ : ℝ) : ℂ) * c0, ?_⟩
      rw [Op_rec B k hℓ hℓp, h1, h0, map_smul, hc]
      simp only [smul_smul, sub_smul]
      rw [mul_comm c1 c]
  intro n hn0 hn
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow ℓ k hℓ hk =>
    have hℓp : Nat.Coprime ℓ p := Nat.Coprime.coprime_dvd_left (dvd_pow_self ℓ hk.ne') hn
    exact (hpow ℓ hℓ hℓp k).1
  | zero => exact absurd hn0 (lt_irrefl 0)
  | one => exact ⟨1, by simp [Op_one]⟩
  | coprime a b ha hb hab iha ihb =>
    have hap : Nat.Coprime a p := Nat.Coprime.coprime_mul_right hn
    have hbp : Nat.Coprime b p := Nat.Coprime.coprime_mul_left hn
    obtain ⟨ca, hca⟩ := iha (by omega) hap
    obtain ⟨cb, hcb⟩ := ihb (by omega) hbp
    refine ⟨ca * cb, ?_⟩
    rw [Op_mul B hab, hcb, map_smul, hca, smul_smul, mul_comm]

end BrandtTower

end

end RH
