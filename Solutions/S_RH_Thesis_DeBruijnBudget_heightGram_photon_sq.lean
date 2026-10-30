-- GENERATED from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/DeBruijnBudget.lean@677706748 :: RHClose.DeBruijnBudget.heightGram_photon_sq
-- (intake copy intake/raw/thesis_rh/lean_rh_final/RHClose/DeBruijnBudget.lean, byte-identical to the origin at that commit; compiled at the pin as module RHClose.HeightGram =
-- the config preamble + lines 522-700 of the copy) with helpers from RHClose/HeckeLOperator.lean.
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_DeBruijnBudget_heightGram_photon_sq.solution`;
-- 2 inline helper(s) kept `private` in their source namespaces: ['row_sum_eq_sigma', 'smul_right'];
-- node dependencies imported as their Theorems/ stubs: ['RH_Thesis_HeckeLOperator_ward_all']; bundles: ['Def_RH_Thesis_HeckeTower', 'Def_RH_Thesis_HeightGram'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit10.json (gen.py --units unit10).
-- Renaming: namespace `ClassicalRH` -> `RH.Thesis`, namespace `RHClose` -> `RH.Thesis`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped; module docstrings and `/-! -/` section comments dropped. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_HeckeTower
import Definitions.Def_RH_Thesis_HeightGram
import Theorems.Thm_RH_Thesis_HeckeLOperator_ward_all
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Misc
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

/-- The row sums of `T_n` equal `σ₁(n)` — the Ward identity read entrywise. -/
private theorem row_sum_eq_sigma (S : HeckeTower H N) (n : ℕ) (hn : 0 < n) (hcop : Nat.Coprime n N) (i : Fin H) :
    ∑ j, S.T n i j = (sigma 1 n : ℤ) := by
  have h := congrFun (RH.Thesis.HeckeLOperator.ward_all S n hn hcop) i
  simpa [Matrix.mulVec, dotProduct, photon] using h


end RH.Thesis.HeckeLOperator

end

section

namespace RH.Thesis.DeBruijnBudget

open Matrix RH.Thesis.HeckeLOperator

noncomputable section

/-- Scaling in the right argument (via `symm` and `smul_left`). -/
private theorem HeckeInnerProduct.smul_right {H N : ℕ} {S : HeckeTower H N} (P : HeckeInnerProduct S)
    (c : ℝ) (u v : Fin H → ℝ) : P.ip u (c • v) = c * P.ip u v := by
  rw [P.symm u (c • v), P.smul_left c v u, P.symm v u]

/-- **On the photon the Gram is a perfect square** (the Rankin–Selberg obstruction as a theorem): with `T_n 𝟙 = σ₁(n) 𝟙` on good
indices, `Σ_{m,n ∈ s} g m g n ⟨T_m 𝟙, T_n 𝟙⟩ = (Σ_{m ∈ s} g m σ₁(m))² · ⟨𝟙, 𝟙⟩` whenever every `m ∈ s` is positive and coprime to `N`. -/
theorem _root_.P2MW.S_RH_Thesis_DeBruijnBudget_heightGram_photon_sq.solution {H N : ℕ} {S : HeckeTower H N} (P : HeckeInnerProduct S) (s : Finset ℕ) (g : ℕ → ℝ)
    (hs : ∀ m ∈ s, 0 < m ∧ Nat.Coprime m N) :
    ∑ m ∈ s, ∑ n ∈ s, g m * g n * heightGram P (fun _ => (1 : ℝ)) m n
      = (∑ m ∈ s, g m * (ArithmeticFunction.sigma 1 m : ℝ)) ^ 2 * P.ip (fun _ => 1) (fun _ => 1) := by
  have hmap : ∀ m ∈ s, (S.T m).map (Int.cast : ℤ → ℝ) *ᵥ (fun _ => (1 : ℝ))
      = (ArithmeticFunction.sigma 1 m : ℝ) • (fun _ => (1 : ℝ)) := by
    intro m hm
    obtain ⟨hm0, hcop⟩ := hs m hm
    funext i
    have hrow := RH.Thesis.HeckeLOperator.row_sum_eq_sigma S m hm0 hcop i
    have hlhs : ((S.T m).map (Int.cast : ℤ → ℝ) *ᵥ (fun _ => (1 : ℝ))) i
        = ∑ j, ((S.T m i j : ℤ) : ℝ) := by
      simp [Matrix.mulVec, dotProduct]
    rw [hlhs]
    have hcast : (∑ j, ((S.T m i j : ℤ) : ℝ)) = ((∑ j, S.T m i j : ℤ) : ℝ) := by push_cast; ring
    rw [hcast, hrow]
    simp
  have hgram : ∀ m ∈ s, ∀ n ∈ s, heightGram P (fun _ => (1 : ℝ)) m n
      = (ArithmeticFunction.sigma 1 m : ℝ) * (ArithmeticFunction.sigma 1 n : ℝ)
        * P.ip (fun _ => 1) (fun _ => 1) := by
    intro m hm n hn
    unfold heightGram
    rw [hmap m hm, hmap n hn, P.smul_left, P.smul_right]
    ring
  calc ∑ m ∈ s, ∑ n ∈ s, g m * g n * heightGram P (fun _ => (1 : ℝ)) m n
      = ∑ m ∈ s, ∑ n ∈ s, (g m * (ArithmeticFunction.sigma 1 m : ℝ))
          * (g n * (ArithmeticFunction.sigma 1 n : ℝ)) * P.ip (fun _ => 1) (fun _ => 1) := by
        apply Finset.sum_congr rfl
        intro m hm
        apply Finset.sum_congr rfl
        intro n hn
        rw [hgram m hm n hn]
        ring
    _ = ∑ m ∈ s, (∑ n ∈ s, (g m * (ArithmeticFunction.sigma 1 m : ℝ))
          * (g n * (ArithmeticFunction.sigma 1 n : ℝ))) * P.ip (fun _ => 1) (fun _ => 1) := by
        apply Finset.sum_congr rfl
        intro m _
        rw [← Finset.sum_mul]
    _ = (∑ m ∈ s, ∑ n ∈ s, (g m * (ArithmeticFunction.sigma 1 m : ℝ))
          * (g n * (ArithmeticFunction.sigma 1 n : ℝ))) * P.ip (fun _ => 1) (fun _ => 1) := by
        rw [← Finset.sum_mul]
    _ = (∑ m ∈ s, g m * (ArithmeticFunction.sigma 1 m : ℝ))
          * (∑ n ∈ s, g n * (ArithmeticFunction.sigma 1 n : ℝ))
          * P.ip (fun _ => 1) (fun _ => 1) := by
        rw [← Finset.sum_mul_sum]
    _ = (∑ m ∈ s, g m * (ArithmeticFunction.sigma 1 m : ℝ)) ^ 2 * P.ip (fun _ => 1) (fun _ => 1) := by
        ring

end

end RH.Thesis.DeBruijnBudget

end
