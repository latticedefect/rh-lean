-- GENERATED from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/FrobeniusTrace.lean@677706748 :: RHClose.FrobeniusTrace.frobTrace_eq_T_sub
-- (intake copy intake/raw/thesis_rh/lean_rh_final/RHClose/FrobeniusTrace.lean, byte-identical to the origin at that commit; compiled at the pin as module RHClose.FrobeniusTrace =
-- the config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_FrobeniusTrace_frobTrace_eq_T_sub.solution`;
-- 1 inline helper(s) kept `private` in their source namespaces: ['dickson_one_eq_two_sub'];
-- node dependencies imported as their Theorems/ stubs: ['RH_Thesis_FrobeniusTrace_T_prime_pow_eq_dickson']; bundles: ['Def_RH_Thesis_Frobenius', 'Def_RH_Thesis_HeckeTower'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit10.json (gen.py --units unit10).
-- Renaming: namespace `ClassicalRH` -> `RH.Thesis`, namespace `RHClose` -> `RH.Thesis`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped; module docstrings and `/-! -/` section comments dropped. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_Frobenius
import Definitions.Def_RH_Thesis_HeckeTower
import Theorems.Thm_RH_Thesis_FrobeniusTrace_T_prime_pow_eq_dickson
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Algebra.NonUnitalHom
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.GroupTheory.GroupAction.Hom
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.RingTheory.Polynomial.Dickson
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

namespace RH.Thesis.FrobeniusTrace

open Matrix Polynomial RH.Thesis.HeckeLOperator

variable {H N : ℕ}

/-- **Dickson identity**: the `n+2`-th first-kind Dickson polynomial is the `n+2`-th second-kind Dickson
polynomial minus `a` times the `n`-th second-kind Dickson polynomial, by two-step induction from
`dickson_add_two`. -/
private theorem dickson_one_eq_two_sub (a : ℤ) :
    ∀ n : ℕ, dickson 1 a (n + 2) = dickson 2 a (n + 2) - C a * dickson 2 a n := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero =>
      simp [dickson_zero]; ring
  | one =>
      simp [dickson_add_two, dickson_one, dickson_zero]; ring
  | more n ih1 ih2 =>
      have e1 : dickson 1 a (n + 2 + 2) = X * dickson 1 a (n + 2 + 1) - C a * dickson 1 a (n + 2) :=
        dickson_add_two 1 a (n + 2)
      have e2 : dickson 2 a (n + 2 + 2) = X * dickson 2 a (n + 2 + 1) - C a * dickson 2 a (n + 2) :=
        dickson_add_two 2 a (n + 2)
      have e3 : dickson 2 a (n + 2) = X * dickson 2 a (n + 1) - C a * dickson 2 a n :=
        dickson_add_two 2 a n
      have hn2 : n + 2 + 1 = n + 1 + 2 := by ring
      rw [hn2] at e1 e2
      rw [e1, e2, ih2, ih1, e3]
      ring

/-- **Closed form**: `α^{k+2} + ᾱ^{k+2} = T_{p^{k+2}} − p·T_{p^k}` (first kind = second kind minus `p` times the
second kind two steps down). -/
theorem _root_.P2MW.S_RH_Thesis_FrobeniusTrace_frobTrace_eq_T_sub.solution (S : HeckeTower H N) (p : ℕ) (hp : Nat.Prime p) (hN : ¬ p ∣ N) (k : ℕ) :
    frobTrace S p (k + 2) = S.T (p ^ (k + 2)) - (p : ℤ) • S.T (p ^ k) := by
  unfold frobTrace
  rw [dickson_one_eq_two_sub, map_sub, map_mul,
      ← RH.Thesis.FrobeniusTrace.T_prime_pow_eq_dickson S p hp hN (k + 2), ← RH.Thesis.FrobeniusTrace.T_prime_pow_eq_dickson S p hp hN k, aeval_C,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]


end RH.Thesis.FrobeniusTrace

end
