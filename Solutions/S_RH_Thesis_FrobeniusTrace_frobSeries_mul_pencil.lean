-- GENERATED from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/FrobeniusTrace.lean@677706748 :: RHClose.FrobeniusTrace.frobSeries_mul_pencil
-- (intake copy intake/raw/thesis_rh/lean_rh_final/RHClose/FrobeniusTrace.lean, byte-identical to the origin at that commit; compiled at the pin as module RHClose.FrobeniusTrace =
-- the config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_FrobeniusTrace_frobSeries_mul_pencil.solution`;
-- 1 inline helper(s) kept `private` in their source namespaces: ['frobTrace_comm_T'];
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
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Notation.Defs
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Mathlib.Algebra.Order.IsBotOne
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Sub.Basic
import Mathlib.Algebra.Order.ZeroLEOne
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Data.Nat.Init
import Mathlib.GroupTheory.GroupAction.Hom
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.RelClasses
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Basic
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

/-- `T_p` commutes with every Frobenius power sum `Tr(F_p^j)` (each is a polynomial in `T_p`), by two-step
induction through `frobTrace_add_two`. -/
private theorem frobTrace_comm_T (S : HeckeTower H N) (p j : ℕ) :
    S.T p * frobTrace S p j = frobTrace S p j * S.T p := by
  induction j using Nat.twoStepInduction with
  | zero => rw [RH.Thesis.FrobeniusTrace.frobTrace_zero, mul_two, two_mul]
  | one => rw [RH.Thesis.FrobeniusTrace.frobTrace_one]
  | more n ih1 ih2 =>
      rw [RH.Thesis.FrobeniusTrace.frobTrace_add_two, mul_sub, sub_mul]
      congr 1
      · rw [ih2, ← mul_assoc, ih2]
      · rw [mul_smul_comm, ih1, ← smul_mul_assoc]

/-- **Newton's identity**: `(Σ_{k≥1} Tr(F_p^k) X^k)·(1 − T_p X + p X²) = T_p X − 2p X²` — i.e. the Frobenius
trace series is `−X·pencil'/pencil`, the logarithmic derivative of the local Euler factor, as a finite algebraic
identity. No tower law is used: this is the Dickson recursion alone. -/
theorem _root_.P2MW.S_RH_Thesis_FrobeniusTrace_frobSeries_mul_pencil.solution (S : HeckeTower H N) (p : ℕ) :
    frobSeries S p * pencil S p
      = PowerSeries.C (S.T p) * PowerSeries.X
        - PowerSeries.C (((2 : ℤ) * p) • (1 : Matrix (Fin H) (Fin H) ℤ)) * PowerSeries.X ^ 2 := by
  have key : frobSeries S p * pencil S p
      = frobSeries S p - (frobSeries S p * PowerSeries.C (S.T p)) * PowerSeries.X ^ 1
        + (frobSeries S p * PowerSeries.C ((p : ℤ) • (1 : Matrix (Fin H) (Fin H) ℤ))) *
          PowerSeries.X ^ 2 := by
    unfold pencil
    noncomm_ring
  rw [key]
  apply PowerSeries.ext
  intro n
  rw [map_add, map_sub,
      PowerSeries.coeff_mul_X_pow' (frobSeries S p * PowerSeries.C (S.T p)) 1 n,
      PowerSeries.coeff_mul_X_pow' (frobSeries S p *
        PowerSeries.C ((p : ℤ) • (1 : Matrix (Fin H) (Fin H) ℤ))) 2 n,
      PowerSeries.coeff_mul_C, PowerSeries.coeff_mul_C, map_sub]
  simp only [frobSeries, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
    PowerSeries.coeff_X_pow, mul_ite, mul_one, mul_zero]
  match n with
  | 0 => simp
  | 1 => simp [RH.Thesis.FrobeniusTrace.frobTrace_one]
  | 2 =>
      simp only [show (2 : ℕ) - 1 = 1 from rfl, show (2 : ℕ) - 2 = 0 from rfl]
      rw [if_neg (show ¬ (2 : ℕ) = 0 by omega), if_pos (show (1 : ℕ) ≤ 2 by omega),
          if_neg (show ¬ (1 : ℕ) = 0 by omega), if_pos (show (2 : ℕ) ≤ 2 by omega)]
      simp only [if_true]
      rw [if_neg (show ¬ (2 : ℕ) = 1 by omega), zero_mul, add_zero,
          RH.Thesis.FrobeniusTrace.frobTrace_add_two S p 0, RH.Thesis.FrobeniusTrace.frobTrace_one, RH.Thesis.FrobeniusTrace.frobTrace_zero]
      have h2 : (2 : Matrix (Fin H) (Fin H) ℤ) = 1 + 1 := by norm_num
      rw [h2, smul_add, ← add_smul, ← two_mul]
      abel
  | m + 3 =>
      have e1 : m + 3 - 1 = m + 2 := by omega
      have e2 : m + 3 - 2 = m + 1 := by omega
      rw [e1, e2, if_neg (show ¬ (m + 3 = 0) by omega), if_pos (show (1 : ℕ) ≤ m + 3 by omega),
          if_neg (show ¬ (m + 2 = 0) by omega), if_pos (show (2 : ℕ) ≤ m + 3 by omega),
          if_neg (show ¬ (m + 1 = 0) by omega), if_neg (show ¬ (m + 3 = 1) by omega),
          if_neg (show ¬ (m + 3 = 2) by omega)]
      have hrec : frobTrace S p (m + 3) = S.T p * frobTrace S p (m + 2) - (p : ℤ) • frobTrace S p (m + 1) :=
        RH.Thesis.FrobeniusTrace.frobTrace_add_two S p (m + 1)
      have hsmul : frobTrace S p (m + 1) * ((p : ℤ) • (1 : Matrix (Fin H) (Fin H) ℤ))
          = (p : ℤ) • frobTrace S p (m + 1) := by
        rw [mul_smul_comm, mul_one]
      rw [hrec, hsmul, frobTrace_comm_T S p (m + 2)]
      abel


end RH.Thesis.FrobeniusTrace

end
