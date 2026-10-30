-- GENERATED from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/FrobeniusTrace.lean@677706748 :: RHClose.FrobeniusTrace.trace_frobenius_pow
-- (intake copy intake/raw/thesis_rh/lean_rh_final/RHClose/FrobeniusTrace.lean, byte-identical to the origin at that commit; compiled at the pin as module RHClose.FrobeniusTrace =
-- the config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_FrobeniusTrace_trace_frobenius_pow.solution`;
-- 0 inline helper(s) kept `private` in their source namespaces: [];
-- node dependencies imported as their Theorems/ stubs: ['RH_Thesis_FrobeniusTrace_frobTrace_add_two', 'RH_Thesis_FrobeniusTrace_frobTrace_one', 'RH_Thesis_FrobeniusTrace_frobTrace_zero', 'RH_Thesis_FrobeniusTrace_frobenius_sq']; bundles: ['Def_RH_Thesis_Frobenius', 'Def_RH_Thesis_HeckeTower'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit10.json (gen.py --units unit10).
-- Renaming: namespace `ClassicalRH` -> `RH.Thesis`, namespace `RHClose` -> `RH.Thesis`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped; module docstrings and `/-! -/` section comments dropped. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_Frobenius
import Definitions.Def_RH_Thesis_HeckeTower
import Theorems.Thm_RH_Thesis_FrobeniusTrace_frobTrace_add_two
import Theorems.Thm_RH_Thesis_FrobeniusTrace_frobTrace_one
import Theorems.Thm_RH_Thesis_FrobeniusTrace_frobTrace_zero
import Theorems.Thm_RH_Thesis_FrobeniusTrace_frobenius_sq
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Commute.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Notation.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.SetLike.Basic
import Mathlib.GroupTheory.GroupAction.Ring
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Logic.Equiv.Defs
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

/-- **The trace of Frobenius**: `Tr(F_p^k) = α^k + ᾱ^k` — the block trace of the `k`-th power of the companion,
valued in the Hecke ring, is the `k`-th Frobenius power sum. -/
theorem _root_.P2MW.S_RH_Thesis_FrobeniusTrace_trace_frobenius_pow.solution (S : HeckeTower H N) (p : ℕ) (k : ℕ) :
    (frobenius S p ^ k).trace = frobTrace S p k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [Matrix.trace_one, Fintype.card_fin, RH.Thesis.FrobeniusTrace.frobTrace_zero]
  | one => simp [pow_one, Matrix.trace_fin_two, frobenius, RH.Thesis.FrobeniusTrace.frobTrace_one]
  | more n ih1 ih2 =>
      have hbase : Matrix.scalar (Fin 2) (S.T p) * frobenius S p
          = frobenius S p * Matrix.scalar (Fin 2) (S.T p) := by
        unfold frobenius
        ext i j : 2
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
            Matrix.natCast_apply, Matrix.one_apply,
            Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.empty_val'] <;> ring
      have hcomm : Matrix.scalar (Fin 2) (S.T p) * frobenius S p ^ n
          = frobenius S p ^ n * Matrix.scalar (Fin 2) (S.T p) :=
        Commute.pow_right hbase n
      rw [pow_add, RH.Thesis.FrobeniusTrace.frobenius_sq, mul_sub, Matrix.trace_sub]
      have e1 : frobenius S p ^ n * (Matrix.scalar (Fin 2) (S.T p) * frobenius S p)
          = Matrix.scalar (Fin 2) (S.T p) * frobenius S p ^ (n + 1) := by
        rw [← mul_assoc, ← hcomm, mul_assoc, ← pow_succ]
      have e2 : Matrix.scalar (Fin 2) (S.T p) * frobenius S p ^ (n + 1)
          = S.T p • frobenius S p ^ (n + 1) := by
        rw [Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul]
      have e3 : frobenius S p ^ n *
          ((p : ℤ) • (1 : Matrix (Fin 2) (Fin 2) (Matrix (Fin H) (Fin H) ℤ)))
          = (p : ℤ) • frobenius S p ^ n := by
        rw [mul_smul_comm, mul_one]
      have e4 : (S.T p • frobenius S p ^ (n + 1)).trace = S.T p * (frobenius S p ^ (n + 1)).trace := by
        rw [Matrix.trace_smul, smul_eq_mul]
      have e5 : ((p : ℤ) • frobenius S p ^ n).trace = (p : ℤ) • (frobenius S p ^ n).trace := by
        rw [Matrix.trace_smul]
      rw [e1, e2, e3, e4, e5, ih1, ih2]
      exact (RH.Thesis.FrobeniusTrace.frobTrace_add_two S p n).symm


end RH.Thesis.FrobeniusTrace

end
