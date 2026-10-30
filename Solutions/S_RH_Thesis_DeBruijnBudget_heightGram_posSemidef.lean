-- GENERATED from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/DeBruijnBudget.lean@677706748 :: RHClose.DeBruijnBudget.heightGram_posSemidef
-- (intake copy intake/raw/thesis_rh/lean_rh_final/RHClose/DeBruijnBudget.lean, byte-identical to the origin at that commit; compiled at the pin as module RHClose.HeightGram =
-- the config preamble + lines 522-700 of the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_DeBruijnBudget_heightGram_posSemidef.solution`;
-- 4 inline helper(s) kept `private` in their source namespaces: ['sum_ip_left', 'sum_ip_right', 'smul_right', 'ip_self_nonneg'];
-- node dependencies imported as their Theorems/ stubs: []; bundles: ['Def_RH_Thesis_HeckeTower', 'Def_RH_Thesis_HeightGram'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit10.json (gen.py --units unit10).
-- Renaming: namespace `ClassicalRH` -> `RH.Thesis`, namespace `RHClose` -> `RH.Thesis`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped; module docstrings and `/-! -/` section comments dropped. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_HeckeTower
import Definitions.Def_RH_Thesis_HeightGram
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Action.Pi
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Logic.Basic
import Mathlib.Order.Basic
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

namespace RH.Thesis.DeBruijnBudget

open Matrix RH.Thesis.HeckeLOperator

noncomputable section

/-- Bilinearity of `ip` in the left argument, summed over a `Finset` (induction on the sum, using
only `add_left` and the `c = 0` case of `smul_left` for the empty step). -/
private theorem HeckeInnerProduct.sum_ip_left {H N : ℕ} {S : HeckeTower H N} (P : HeckeInnerProduct S)
    {ι : Type*} (t : Finset ι) (f : ι → Fin H → ℝ) (w : Fin H → ℝ) :
    P.ip (∑ i ∈ t, f i) w = ∑ i ∈ t, P.ip (f i) w := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h := P.smul_left 0 w w
    simpa using h
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, P.add_left, ih]

/-- Bilinearity of `ip` in the right argument, summed over a `Finset` (via `symm` and
`sum_ip_left`). -/
private theorem HeckeInnerProduct.sum_ip_right {H N : ℕ} {S : HeckeTower H N} (P : HeckeInnerProduct S)
    {ι : Type*} (t : Finset ι) (f : ι → Fin H → ℝ) (u : Fin H → ℝ) :
    P.ip u (∑ i ∈ t, f i) = ∑ i ∈ t, P.ip u (f i) := by
  rw [P.symm u, P.sum_ip_left t f u]
  exact Finset.sum_congr rfl (fun i _ => P.symm (f i) u)

/-- Scaling in the right argument (via `symm` and `smul_left`). -/
private theorem HeckeInnerProduct.smul_right {H N : ℕ} {S : HeckeTower H N} (P : HeckeInnerProduct S)
    (c : ℝ) (u v : Fin H → ℝ) : P.ip u (c • v) = c * P.ip u v := by
  rw [P.symm u (c • v), P.smul_left c v u, P.symm v u]

/-- `ip w w ≥ 0` for every `w` (the zero vector via `smul_left` at `c = 0`, everything else via
`pos`). -/
private theorem HeckeInnerProduct.ip_self_nonneg {H N : ℕ} {S : HeckeTower H N} (P : HeckeInnerProduct S)
    (w : Fin H → ℝ) : 0 ≤ P.ip w w := by
  rcases eq_or_ne w 0 with h0 | h0
  · subst h0
    have h := P.smul_left 0 0 0
    simp only [zero_smul, zero_mul] at h
    exact h.ge
  · exact (P.pos w h0).le

/-- **The Gram is positive semidefinite** (it is a Gram): `Σ_{m,n ∈ s} g m g n ⟨T_m v, T_n v⟩ = ⟨Σ g m T_m v, Σ g n T_n v⟩ ≥ 0`. -/
theorem _root_.P2MW.S_RH_Thesis_DeBruijnBudget_heightGram_posSemidef.solution {H N : ℕ} {S : HeckeTower H N} (P : HeckeInnerProduct S) (v : Fin H → ℝ)
    (s : Finset ℕ) (g : ℕ → ℝ) :
    0 ≤ ∑ m ∈ s, ∑ n ∈ s, g m * g n * heightGram P v m n := by
  classical
  set w : Fin H → ℝ := ∑ m ∈ s, g m • ((S.T m).map (Int.cast : ℤ → ℝ) *ᵥ v) with hwdef
  have hkey : (∑ m ∈ s, ∑ n ∈ s, g m * g n * heightGram P v m n) = P.ip w w := by
    have h1 : P.ip w w = ∑ m ∈ s, P.ip (g m • (S.T m).map (Int.cast : ℤ → ℝ) *ᵥ v) w := by
      conv_lhs => rw [hwdef]
      exact P.sum_ip_left s _ w
    rw [h1]
    apply Finset.sum_congr rfl
    intro m _
    rw [P.smul_left]
    have h2 : P.ip ((S.T m).map (Int.cast : ℤ → ℝ) *ᵥ v) w
        = ∑ n ∈ s, g n * heightGram P v m n := by
      conv_lhs => rw [hwdef]
      rw [P.sum_ip_right s _ ((S.T m).map (Int.cast : ℤ → ℝ) *ᵥ v)]
      apply Finset.sum_congr rfl
      intro n _
      rw [P.smul_right]
      rfl
    rw [h2, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun n _ => by ring)
  rw [hkey]
  exact P.ip_self_nonneg w

end

end RH.Thesis.DeBruijnBudget

end
