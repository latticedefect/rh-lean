-- GENERATED from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/DeBruijnBudget.lean@677706748 :: RHClose.DeBruijnBudget.heightGram_eigen_sq
-- (intake copy intake/raw/thesis_rh/lean_rh_final/RHClose/DeBruijnBudget.lean, byte-identical to the origin at that commit; compiled at the pin as module RHClose.HeightGram =
-- the config preamble + lines 522-700 of the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_DeBruijnBudget_heightGram_eigen_sq.solution`;
-- 1 inline helper(s) kept `private` in their source namespaces: ['smul_right'];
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
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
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

namespace RH.Thesis.DeBruijnBudget

open Matrix RH.Thesis.HeckeLOperator

noncomputable section

/-- Scaling in the right argument (via `symm` and `smul_left`). -/
private theorem HeckeInnerProduct.smul_right {H N : ℕ} {S : HeckeTower H N} (P : HeckeInnerProduct S)
    (c : ℝ) (u v : Fin H → ℝ) : P.ip u (c • v) = c * P.ip u v := by
  rw [P.symm u (c • v), P.smul_left c v u, P.symm v u]

/-- **On any simultaneous Hecke eigenline the height Gram is one perfect
square.**  This is the cusp-line analogue of `heightGram_photon_sq`: if
`T_n v = lambda(n) v` on the finite support, then the complete double Gram is
the squared Hecke polynomial times the height `⟨v,v⟩`.  In a
Gross--Zagier realization, `⟨v,v⟩` is the Neron--Tate height of the
chosen Heegner component; the existence and normalization of that realization
are not asserted by this algebraic theorem. -/
theorem _root_.P2MW.S_RH_Thesis_DeBruijnBudget_heightGram_eigen_sq.solution {H N : ℕ} {S : HeckeTower H N}
    (P : HeckeInnerProduct S) (v : Fin H → ℝ) (s : Finset ℕ)
    (g lambda : ℕ → ℝ)
    (heigen : ∀ n ∈ s,
      (S.T n).map (Int.cast : ℤ → ℝ) *ᵥ v = lambda n • v) :
    ∑ m ∈ s, ∑ n ∈ s, g m * g n * heightGram P v m n =
      (∑ n ∈ s, g n * lambda n) ^ 2 * P.ip v v := by
  have hgram : ∀ m ∈ s, ∀ n ∈ s,
      heightGram P v m n = lambda m * lambda n * P.ip v v := by
    intro m hm n hn
    unfold heightGram
    rw [heigen m hm, heigen n hn, P.smul_left, P.smul_right]
    ring
  calc
    ∑ m ∈ s, ∑ n ∈ s, g m * g n * heightGram P v m n =
        ∑ m ∈ s, ∑ n ∈ s,
          (g m * lambda m) * (g n * lambda n) * P.ip v v := by
            apply Finset.sum_congr rfl
            intro m hm
            apply Finset.sum_congr rfl
            intro n hn
            rw [hgram m hm n hn]
            ring
    _ = ∑ m ∈ s, (∑ n ∈ s,
          (g m * lambda m) * (g n * lambda n)) * P.ip v v := by
            apply Finset.sum_congr rfl
            intro m _
            rw [← Finset.sum_mul]
    _ = (∑ m ∈ s, ∑ n ∈ s,
          (g m * lambda m) * (g n * lambda n)) * P.ip v v := by
            rw [← Finset.sum_mul]
    _ = (∑ m ∈ s, g m * lambda m) *
          (∑ n ∈ s, g n * lambda n) * P.ip v v := by
            rw [← Finset.sum_mul_sum]
    _ = (∑ n ∈ s, g n * lambda n) ^ 2 * P.ip v v := by ring

end

end RH.Thesis.DeBruijnBudget

end
