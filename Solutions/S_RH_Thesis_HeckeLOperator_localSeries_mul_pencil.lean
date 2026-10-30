-- GENERATED from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/HeckeLOperator.lean@677706748 :: RHClose.HeckeLOperator.localSeries_mul_pencil
-- (intake copy intake/raw/thesis_rh/lean_rh_final/RHClose/HeckeLOperator.lean, byte-identical to the origin at that commit; compiled at the pin as module RHClose.HeckeLOperator =
-- the config preamble + with source patch(es) ['heckeL_photon_tsum_apply', 'nonneg_167_2_decide', 'nonneg_167_3_decide', 'nonneg_167_5_decide', 'nonneg_167_7_decide'] the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_HeckeLOperator_localSeries_mul_pencil.solution`;
-- 0 inline helper(s) kept `private` in their source namespaces: [];
-- node dependencies imported as their Theorems/ stubs: []; bundles: ['Def_RH_Thesis_HeckeTower'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit10.json (gen.py --units unit10).
-- Renaming: namespace `ClassicalRH` -> `RH.Thesis`, namespace `RHClose` -> `RH.Thesis`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped; module docstrings and `/-! -/` section comments dropped. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_HeckeTower
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Mathlib.Algebra.Order.IsBotOne
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Sub.Basic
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
import Mathlib.Data.Nat.Init
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.GroupTheory.GroupAction.Hom
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Order.Defs.PartialOrder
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

namespace RH.Thesis.HeckeLOperator

open Matrix ArithmeticFunction

variable {H N : ℕ}

/-- **The local Euler factor**: `(Σ_k T_{p^k} X^k)·(1 − T_p X + p X²) = 1` — the recursion, coefficient by
coefficient; no convergence, no analysis. -/
theorem _root_.P2MW.S_RH_Thesis_HeckeLOperator_localSeries_mul_pencil.solution (S : HeckeTower H N) (p : ℕ) (hp : Nat.Prime p) (hN : ¬ p ∣ N) :
    localSeries S p * pencil S p = 1 := by
  have key : localSeries S p * pencil S p
      = localSeries S p - (localSeries S p * PowerSeries.C (S.T p)) * PowerSeries.X ^ 1
        + (localSeries S p * PowerSeries.C ((p : ℤ) • (1 : Matrix (Fin H) (Fin H) ℤ))) *
          PowerSeries.X ^ 2 := by
    unfold pencil
    noncomm_ring
  rw [key]
  apply PowerSeries.ext
  intro n
  simp only [map_add, map_sub, PowerSeries.coeff_one]
  rw [PowerSeries.coeff_mul_X_pow' (localSeries S p * PowerSeries.C (S.T p)) 1 n,
      PowerSeries.coeff_mul_X_pow' (localSeries S p *
        PowerSeries.C ((p : ℤ) • (1 : Matrix (Fin H) (Fin H) ℤ))) 2 n,
      PowerSeries.coeff_mul_C, PowerSeries.coeff_mul_C]
  simp only [localSeries, PowerSeries.coeff_mk]
  match n with
  | 0 => simp [S.T_one]
  | 1 =>
      rw [if_pos (le_refl 1), if_neg (by omega : ¬ (2 : ℕ) ≤ 1)]
      simp [S.T_one]
  | m + 2 =>
      have h1 : (1 : ℕ) ≤ m + 2 := by omega
      have h2 : (2 : ℕ) ≤ m + 2 := by omega
      rw [if_pos h1, if_pos h2]
      have hsub1 : m + 2 - 1 = m + 1 := by omega
      have hsub2 : m + 2 - 2 = m := by omega
      rw [hsub1, hsub2, S.recursion p m hp hN, S.commute (p ^ (m + 1)) p, mul_smul_comm, mul_one]
      abel


end RH.Thesis.HeckeLOperator

end
