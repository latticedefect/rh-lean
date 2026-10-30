-- GENERATED from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/HeckeLOperator.lean@677706748 :: RHClose.HeckeLOperator.ward_all
-- (intake copy intake/raw/thesis_rh/lean_rh_final/RHClose/HeckeLOperator.lean, byte-identical to the origin at that commit; compiled at the pin as module RHClose.HeckeLOperator =
-- the config preamble + with source patch(es) ['heckeL_photon_tsum_apply', 'nonneg_167_2_decide', 'nonneg_167_3_decide', 'nonneg_167_5_decide', 'nonneg_167_7_decide'] the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_HeckeLOperator_ward_all.solution`;
-- 2 inline helper(s) kept `private` in their source namespaces: ['sigma_one_prime_pow_recursion', 'ward_prime_pow'];
-- node dependencies imported as their Theorems/ stubs: []; bundles: ['Def_RH_Thesis_HeckeTower'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit10.json (gen.py --units unit10).
-- Renaming: namespace `ClassicalRH` -> `RH.Thesis`, namespace `RHClose` -> `RH.Thesis`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped; module docstrings and `/-! -/` section comments dropped. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_HeckeTower
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.ZeroLEOne
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Init
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.GroupTheory.GroupAction.Ring
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Order.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Lattice
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SimpRw

section

namespace RH.Thesis.HeckeLOperator

open Matrix ArithmeticFunction

variable {H N : ℕ}

/-- `σ₁` at a prime power satisfies the Ihara recursion: `σ₁(p^{k+2}) = (p+1)σ₁(p^{k+1}) − p·σ₁(p^k)`. -/
private theorem sigma_one_prime_pow_recursion (p k : ℕ) (hp : Nat.Prime p) :
    (sigma 1 (p ^ (k + 2)) : ℤ) = ((p : ℤ) + 1) * (sigma 1 (p ^ (k + 1)) : ℤ) - (p : ℤ) * (sigma 1 (p ^ k) : ℤ) := by
  have h1 := sigma_one_apply_prime_pow (p := p) (i := k) hp
  have h2 := sigma_one_apply_prime_pow (p := p) (i := k + 1) hp
  have h3 := sigma_one_apply_prime_pow (p := p) (i := k + 2) hp
  rw [h1, h2, h3]
  push_cast
  rw [Finset.sum_range_succ, Finset.sum_range_succ (n := k + 1)]
  ring

/-- **Ward at prime powers**: `T_{p^k} 𝟙 = σ₁(p^k)·𝟙` for good `p`, by induction on `k` through the
recursion. -/
private theorem ward_prime_pow (S : HeckeTower H N) (p : ℕ) (hp : Nat.Prime p) (hN : ¬ p ∣ N) :
    ∀ k, S.T (p ^ k) *ᵥ photon H = (sigma 1 (p ^ k) : ℤ) • photon H := by
  intro k
  unfold photon
  induction k using Nat.twoStepInduction with
  | zero => simp [pow_zero, S.T_one, Matrix.one_mulVec, ArithmeticFunction.sigma_one]
  | one =>
      have hw := S.ward_prime p hp hN
      simp only [pow_one]
      rw [hw]
      have hσ : (sigma 1 p : ℤ) = (p : ℤ) + 1 := by
        have := sigma_one_apply_prime_pow (i := 1) hp
        rw [pow_one] at this
        rw [this]
        push_cast
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        ring
      rw [hσ]
  | more n ih1 ih2 =>
      rw [S.recursion p n hp hN, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec,
          ih2, ih1, Matrix.mulVec_smul, S.ward_prime p hp hN, smul_smul, smul_smul, ← sub_smul]
      congr 1
      have hrec := sigma_one_prime_pow_recursion p n hp
      linarith [hrec]

/-- **Ward at every good index**: `T_n 𝟙 = σ₁(n)·𝟙` for `(n, N) = 1`, by multiplicativity of `T` and of
`σ₁` (`isMultiplicative_sigma`) over the prime factorisation (`Nat.recOnPosPrimePosCoprime`). -/
theorem _root_.P2MW.S_RH_Thesis_HeckeLOperator_ward_all.solution (S : HeckeTower H N) (n : ℕ) (hn : 0 < n) (hcop : Nat.Coprime n N) :
    S.T n *ᵥ photon H = (sigma 1 n : ℤ) • photon H := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
      have hcp : Nat.Coprime p N := Nat.Coprime.coprime_dvd_left (dvd_pow_self p hk.ne') hcop
      have hpN : ¬ p ∣ N := (Nat.Prime.coprime_iff_not_dvd hp).mp hcp
      exact ward_prime_pow S p hp hpN k
  | zero => exact absurd hn (lt_irrefl 0)
  | one =>
      simp [S.T_one, Matrix.one_mulVec, ArithmeticFunction.sigma_one]
  | coprime a b ha hb hcopab iha ihb =>
      have hcopa : Nat.Coprime a N := Nat.Coprime.coprime_dvd_left (Dvd.intro b rfl) hcop
      have hcopb : Nat.Coprime b N := Nat.Coprime.coprime_dvd_left (Dvd.intro_left a rfl) hcop
      have ha0 : 0 < a := lt_trans one_pos ha
      have hb0 : 0 < b := lt_trans one_pos hb
      have hTa := iha ha0 hcopa
      have hTb := ihb hb0 hcopb
      have hmul := S.multiplicative a b hcopab
      have hsig : (sigma 1 (a * b) : ℤ) = (sigma 1 a : ℤ) * (sigma 1 b : ℤ) := by
        have hnat := (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcopab
        exact_mod_cast hnat
      rw [← hmul, ← Matrix.mulVec_mulVec, hTb, Matrix.mulVec_smul, hTa, smul_smul, hsig,
          mul_comm (sigma 1 b : ℤ) (sigma 1 a : ℤ)]


end RH.Thesis.HeckeLOperator

end
