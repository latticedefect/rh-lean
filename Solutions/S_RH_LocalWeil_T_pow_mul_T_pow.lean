-- GENERATED from new-physics/brandt_bridge/BrandtBridge/LocalWeil.lean @ 406163015 :: BrandtBridge.Bridge.LocalWeil.T_pow_mul_T_pow
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers ['T_mul_T_succ', 'T_pow_mul_antidiag'] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_LocalWeil_T_pow_mul_T_pow.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_LocalWeil_T_rec_nat', 'RH_LocalWeil_commute_T_pow_T_pow'].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 1 (gen.py --units unit2,unit3 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_Target
import Definitions.Def_RH_Theta
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_BrandtTower_Metric
import Definitions.Def_RH_BrandtTower_Euclid
import Definitions.Def_RH_BrandtProbe_RowFamily
import Definitions.Def_RH_BrandtProbe_DualRow
import Definitions.Def_RH_CMStrip_StripTarget
import Definitions.Def_RH_CMStrip_StripLevel
import Definitions.Def_RH_CMStrip_StripTendsto
import Definitions.Def_RH_WeilWindow_VonMangoldt
import Definitions.Def_RH_WeilWindow_EtaCoeff
import Definitions.Def_RH_BrandtTower_Pencil
import Definitions.Def_RH_BrandtTower_NegPlaneG
import Definitions.Def_RH_BrandtTower_NegPlane
import Definitions.Def_RH_BrandtTower_GramForm
import Theorems.Thm_RH_LocalWeil_T_rec_nat
import Theorems.Thm_RH_LocalWeil_commute_T_pow_T_pow
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Commute.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Order.Antidiag.Prod
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- ---- from LocalWeil.lean
namespace RH

noncomputable section
open scoped BigOperators
open Complex Matrix
open scoped ComplexOrder

namespace LocalWeil
open BrandtTower WeilWindow BrandtProbe CMStrip

variable {p : ℕ} (B : BrandtTower p)

/-! ### 0. Small inner-product lemmas -/

/-! ### 1. Pole-paid positivity -/

/-! ### 2. The Fricke-odd sector and photon-free vectors -/

/-! ### 3. The Hecke relation at a prime `ℓ ∤ p` -/

section Hecke
variable {ℓ : ℕ}

/-- `T ℓ · T(ℓ^{m+1}) = T(ℓ^{m+2}) + ℓ T(ℓ^m)`. -/
private lemma T_mul_T_succ (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (m : ℕ) :
    B.T ℓ * B.T (ℓ ^ (m + 1)) = B.T (ℓ ^ (m + 2)) + (ℓ : ℂ) • B.T (ℓ ^ m) := by
  rw [T_rec_nat B hℓ hℓp m]; abel

/-- The Hecke relation in antidiagonal form, for `j ≤ k = j + d`. -/
private lemma T_pow_mul_antidiag (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (j d : ℕ) :
    B.T (ℓ ^ j) * B.T (ℓ ^ (j + d)) =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal j, (ℓ : ℂ) ^ x.1 • B.T (ℓ ^ (d + 2 * x.2)) := by
  have key : ∀ j, (∀ d, B.T (ℓ ^ j) * B.T (ℓ ^ (j + d)) =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal j, (ℓ : ℂ) ^ x.1 • B.T (ℓ ^ (d + 2 * x.2))) ∧
      (∀ d, B.T (ℓ ^ (j + 1)) * B.T (ℓ ^ (j + 1 + d)) =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (j + 1), (ℓ : ℂ) ^ x.1 • B.T (ℓ ^ (d + 2 * x.2))) := by
    intro j
    induction j with
    | zero =>
      refine ⟨fun d => by simp [B.T_one], fun d => ?_⟩
      have := T_mul_T_succ B hℓ hℓp d
      have e : 0 + 1 + d = d + 1 := by omega
      rw [Finset.Nat.sum_antidiagonal_succ', Finset.Nat.antidiagonal_zero, Finset.sum_singleton, e,
        zero_add, pow_one]
      simp only [pow_zero, one_smul, mul_zero, add_zero, pow_one]
      rw [this]
      have e5 : d + 2 * (0 + 1) = d + 2 := rfl
      rw [e5]
      abel
    | succ j ih =>
      refine ⟨ih.2, fun d => ?_⟩
      -- j+2 step
      have e1 : j + 1 + 1 + d = (j + 1) + (d + 1) := by omega
      have e2 : j + 1 + 1 + d = j + (d + 2) := by omega
      have hrec : B.T (ℓ ^ (j + 1 + 1)) = B.T ℓ * B.T (ℓ ^ (j + 1)) - (ℓ : ℂ) • B.T (ℓ ^ j) :=
        T_rec_nat B hℓ hℓp j
      have hstep : B.T (ℓ ^ (j + 1 + 1)) * B.T (ℓ ^ (j + 1 + 1 + d)) =
          B.T ℓ * (B.T (ℓ ^ (j + 1)) * B.T (ℓ ^ ((j + 1) + (d + 1)))) -
            (ℓ : ℂ) • (B.T (ℓ ^ j) * B.T (ℓ ^ (j + (d + 2)))) := by
        rw [hrec, ← e1, ← e2, sub_mul, smul_mul_assoc, mul_assoc]
      rw [hstep, ih.2 (d + 1), ih.1 (d + 2)]
      have hL : B.T ℓ * ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (j + 1), (ℓ : ℂ) ^ x.1 • B.T (ℓ ^ (d + 1 + 2 * x.2)) =
          ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (j + 1), (ℓ : ℂ) ^ x.1 • B.T (ℓ ^ (d + 2 + 2 * x.2)) +
          ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (j + 1), (ℓ : ℂ) ^ (x.1 + 1) • B.T (ℓ ^ (d + 2 * x.2)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [mul_smul_comm]
        have := T_mul_T_succ B hℓ hℓp (d + 2 * x.2)
        have e3 : d + 1 + 2 * x.2 = d + 2 * x.2 + 1 := by omega
        have e4 : d + 2 + 2 * x.2 = d + 2 * x.2 + 2 := by omega
        rw [e3, e4, this, smul_add, smul_smul, ← pow_succ]
      have hR : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (j + 1), (ℓ : ℂ) ^ (x.1 + 1) • B.T (ℓ ^ (d + 2 * x.2)) =
          (ℓ : ℂ) ^ (j + 2) • B.T (ℓ ^ d) +
          ∑ x ∈ Finset.HasAntidiagonal.antidiagonal j, (ℓ : ℂ) ^ (x.1 + 1) • B.T (ℓ ^ (d + 2 + 2 * x.2)) := by
        rw [Finset.Nat.sum_antidiagonal_succ']
        simp only [mul_zero, add_zero]
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        congr 3
        ring
      have hT : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (j + 1 + 1), (ℓ : ℂ) ^ x.1 • B.T (ℓ ^ (d + 2 * x.2)) =
          (ℓ : ℂ) ^ (j + 2) • B.T (ℓ ^ d) +
          ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (j + 1), (ℓ : ℂ) ^ x.1 • B.T (ℓ ^ (d + 2 + 2 * x.2)) := by
        rw [Finset.Nat.sum_antidiagonal_succ']
        simp only [mul_zero, add_zero]
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        congr 3
        ring
      have hS : (ℓ : ℂ) • ∑ x ∈ Finset.HasAntidiagonal.antidiagonal j, (ℓ : ℂ) ^ x.1 • B.T (ℓ ^ (d + 2 + 2 * x.2)) =
          ∑ x ∈ Finset.HasAntidiagonal.antidiagonal j, (ℓ : ℂ) ^ (x.1 + 1) • B.T (ℓ ^ (d + 2 + 2 * x.2)) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [smul_smul, ← pow_succ']
      rw [hL, hR, hT, hS]
      abel
  exact (key j).1 d

/-- **The Hecke relation for `ℓ ∤ p`:** `T(ℓ^j) T(ℓ^k) = Σ_{i=0}^{min(j,k)} ℓ^i T(ℓ^{j+k−2i})`. -/
theorem _root_.P2MW.S_RH_LocalWeil_T_pow_mul_T_pow.solution (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (j k : ℕ) :
    B.T (ℓ ^ j) * B.T (ℓ ^ k) =
      ∑ i ∈ Finset.range (min j k + 1), (ℓ : ℂ) ^ i • B.T (ℓ ^ (j + k - 2 * i)) := by
  have main : ∀ j d : ℕ, B.T (ℓ ^ j) * B.T (ℓ ^ (j + d)) =
      ∑ i ∈ Finset.range (min j (j + d) + 1), (ℓ : ℂ) ^ i • B.T (ℓ ^ (j + (j + d) - 2 * i)) := by
    intro j d
    rw [T_pow_mul_antidiag B hℓ hℓp j d, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      min_eq_left (by omega)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < j + 1 := Finset.mem_range.1 hi
    congr 3
    simp only
    omega
  rcases le_total j k with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    exact main j d
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [(commute_T_pow_T_pow B hℓ hℓp (k + d) k).eq, main k d, min_comm (k + d) k]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 3
    omega

end Hecke

/-! ### 3b. The pencil Gram of a Hecke orbit is a local Weil (Chebyshev) form -/

section Orbit
variable {ℓ : ℕ}

/-! ### 4. Positivity of the orbit Gram matrix -/

/-! ### 5. The named recipe: Fricke-parity Gram (a definition, not a theorem) -/

end Orbit

end LocalWeil

end

end RH
