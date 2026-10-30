-- GENERATED statement from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/DeBruijnBudget.lean@677706748 :: RHClose.DeBruijnBudget.heightGram_eigen_sq
-- (intake copy intake/raw/thesis_rh/lean_rh_final/RHClose/DeBruijnBudget.lean; laid out at the pin as module RHClose.HeightGram = config preamble + lines 522-700 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit10 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_DeBruijnBudget_heightGram_eigen_sq
import Definitions.Def_RH_Thesis_HeckeTower
import Definitions.Def_RH_Thesis_HeightGram
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Thesis.DeBruijnBudget

open Matrix RH.Thesis.HeckeLOperator

noncomputable section

/-- **On any simultaneous Hecke eigenline the height Gram is one perfect
square.**  This is the cusp-line analogue of `heightGram_photon_sq`: if
`T_n v = lambda(n) v` on the finite support, then the complete double Gram is
the squared Hecke polynomial times the height `⟨v,v⟩`.  In a
Gross--Zagier realization, `⟨v,v⟩` is the Neron--Tate height of the
chosen Heegner component; the existence and normalization of that realization
are not asserted by this algebraic theorem. -/
@[blueprint "thm:thesis-debruijnbudget-heightgram-eigen-sq"]
theorem heightGram_eigen_sq {H N : ℕ} {S : HeckeTower H N}
    (P : HeckeInnerProduct S) (v : Fin H → ℝ) (s : Finset ℕ)
    (g lambda : ℕ → ℝ)
    (heigen : ∀ n ∈ s,
      (S.T n).map (Int.cast : ℤ → ℝ) *ᵥ v = lambda n • v) :
    ∑ m ∈ s, ∑ n ∈ s, g m * g n * heightGram P v m n =
      (∑ n ∈ s, g n * lambda n) ^ 2 * P.ip v v := by p2m_exact_reverting @P2MW.S_RH_Thesis_DeBruijnBudget_heightGram_eigen_sq.solution

end

end RH.Thesis.DeBruijnBudget
