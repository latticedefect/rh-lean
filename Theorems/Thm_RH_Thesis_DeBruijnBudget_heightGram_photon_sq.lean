-- GENERATED statement from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/DeBruijnBudget.lean@677706748 :: RHClose.DeBruijnBudget.heightGram_photon_sq
-- (intake copy intake/raw/thesis_rh/lean_rh_final/RHClose/DeBruijnBudget.lean; laid out at the pin as module RHClose.HeightGram = config preamble + lines 522-700 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit10 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_DeBruijnBudget_heightGram_photon_sq
import Definitions.Def_RH_Thesis_HeckeTower
import Definitions.Def_RH_Thesis_HeightGram
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Data.Finset.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Misc

namespace RH.Thesis.DeBruijnBudget

open Matrix RH.Thesis.HeckeLOperator

noncomputable section

/-- **On the photon the Gram is a perfect square** (the Rankin–Selberg obstruction as a theorem): with `T_n 𝟙 = σ₁(n) 𝟙` on good
indices, `Σ_{m,n ∈ s} g m g n ⟨T_m 𝟙, T_n 𝟙⟩ = (Σ_{m ∈ s} g m σ₁(m))² · ⟨𝟙, 𝟙⟩` whenever every `m ∈ s` is positive and coprime to `N`. -/
@[blueprint "thm:thesis-debruijnbudget-heightgram-photon-sq"]
theorem heightGram_photon_sq {H N : ℕ} {S : HeckeTower H N} (P : HeckeInnerProduct S) (s : Finset ℕ) (g : ℕ → ℝ)
    (hs : ∀ m ∈ s, 0 < m ∧ Nat.Coprime m N) :
    ∑ m ∈ s, ∑ n ∈ s, g m * g n * heightGram P (fun _ => (1 : ℝ)) m n
      = (∑ m ∈ s, g m * (ArithmeticFunction.sigma 1 m : ℝ)) ^ 2 * P.ip (fun _ => 1) (fun _ => 1) := by p2m_exact_reverting @P2MW.S_RH_Thesis_DeBruijnBudget_heightGram_photon_sq.solution

end

end RH.Thesis.DeBruijnBudget
