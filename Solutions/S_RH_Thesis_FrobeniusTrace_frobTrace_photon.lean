-- GENERATED from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/FrobeniusTrace.lean@677706748 :: RHClose.FrobeniusTrace.frobTrace_photon
-- (intake copy intake/raw/thesis_rh/lean_rh_final/RHClose/FrobeniusTrace.lean, byte-identical to the origin at that commit; compiled at the pin as module RHClose.FrobeniusTrace =
-- the config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_FrobeniusTrace_frobTrace_photon.solution`;
-- 0 inline helper(s) kept `private` in their source namespaces: [];
-- node dependencies imported as their Theorems/ stubs: ['RH_Thesis_FrobeniusTrace_frobTrace_add_two', 'RH_Thesis_FrobeniusTrace_frobTrace_one', 'RH_Thesis_FrobeniusTrace_frobTrace_zero']; bundles: ['Def_RH_Thesis_Frobenius', 'Def_RH_Thesis_HeckeTower'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit10.json (gen.py --units unit10).
-- Renaming: namespace `ClassicalRH` -> `RH.Thesis`, namespace `RHClose` -> `RH.Thesis`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped; module docstrings and `/-! -/` section comments dropped. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_Frobenius
import Definitions.Def_RH_Thesis_HeckeTower
import Theorems.Thm_RH_Thesis_FrobeniusTrace_frobTrace_add_two
import Theorems.Thm_RH_Thesis_FrobeniusTrace_frobTrace_one
import Theorems.Thm_RH_Thesis_FrobeniusTrace_frobTrace_zero
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.GroupTheory.GroupAction.Ring
import Mathlib.LinearAlgebra.Matrix.Defs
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

/-- **The photon's Frobenius traces**: `Tr(F_p^k) 𝟙 = (1 + p^k) 𝟙` — the photon Frobenius is `diag(1, p)`. -/
theorem _root_.P2MW.S_RH_Thesis_FrobeniusTrace_frobTrace_photon.solution (S : HeckeTower H N) (p : ℕ) (hp : Nat.Prime p) (hN : ¬ p ∣ N) (k : ℕ) :
    frobTrace S p k *ᵥ photon H = ((1 : ℤ) + (p : ℤ) ^ k) • photon H := by
  unfold photon
  induction k using Nat.twoStepInduction with
  | zero =>
      rw [RH.Thesis.FrobeniusTrace.frobTrace_zero, pow_zero]
      have h2 : (2 : Matrix (Fin H) (Fin H) ℤ) = 1 + 1 := by norm_num
      rw [h2, Matrix.add_mulVec, Matrix.one_mulVec, add_smul, one_smul]
  | one =>
      rw [RH.Thesis.FrobeniusTrace.frobTrace_one, S.ward_prime p hp hN, pow_one, add_comm]
  | more n ih1 ih2 =>
      rw [RH.Thesis.FrobeniusTrace.frobTrace_add_two, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, ih2,
          ih1, Matrix.mulVec_smul, S.ward_prime p hp hN, smul_smul, smul_smul, ← sub_smul]
      congr 1
      ring


end RH.Thesis.FrobeniusTrace

end
