-- GENERATED statement from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/DeBruijnBudget.lean@677706748 :: RHClose.DeBruijnBudget.heightGram_posSemidef
-- (intake copy intake/raw/thesis_rh/lean_rh_final/RHClose/DeBruijnBudget.lean; laid out at the pin as module RHClose.HeightGram = config preamble + lines 522-700 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit10 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_DeBruijnBudget_heightGram_posSemidef
import Definitions.Def_RH_Thesis_HeckeTower
import Definitions.Def_RH_Thesis_HeightGram
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Thesis.DeBruijnBudget

open Matrix RH.Thesis.HeckeLOperator

noncomputable section

/-- **The Gram is positive semidefinite** (it is a Gram): `Σ_{m,n ∈ s} g m g n ⟨T_m v, T_n v⟩ = ⟨Σ g m T_m v, Σ g n T_n v⟩ ≥ 0`. -/
@[blueprint "thm:thesis-debruijnbudget-heightgram-possemidef"]
theorem heightGram_posSemidef {H N : ℕ} {S : HeckeTower H N} (P : HeckeInnerProduct S) (v : Fin H → ℝ)
    (s : Finset ℕ) (g : ℕ → ℝ) :
    0 ≤ ∑ m ∈ s, ∑ n ∈ s, g m * g n * heightGram P v m n := by p2m_exact_reverting @P2MW.S_RH_Thesis_DeBruijnBudget_heightGram_posSemidef.solution

end

end RH.Thesis.DeBruijnBudget
