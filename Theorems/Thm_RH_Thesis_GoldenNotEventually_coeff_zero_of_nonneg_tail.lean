-- GENERATED statement from intake/raw/plans_2026-10-31/golden_kernel/KernelNotEventually.lean@860845a (namespace RH.Thesis.GoldenNotEventually) :: RH.Thesis.GoldenNotEventually.coeff_zero_of_nonneg_tail
-- (intake copy intake/raw/plans_2026-10-31/golden_kernel/KernelNotEventually.lean; laid out at the pin as module Plans.Oct31.KernelNotEventually = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit14 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_GoldenNotEventually_coeff_zero_of_nonneg_tail
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.Thesis.GoldenNotEventually

open MeasureTheory

/-- **(a)** -/
@[blueprint "thm:thesis-goldennoteventually-coeff-zero-of-nonneg-tail"]
theorem coeff_zero_of_nonneg_tail (s : Finset ℕ) (c a : ℕ → ℝ) (ha : ∀ j ∈ s, 0 < a j) {j0 : ℕ} (hj0 : j0 ∈ s)
    (hd : ∀ j ∈ s, j ≠ j0 → a j ≠ a j0) {τ₁ : ℝ}
    (hf : ∀ τ, τ₁ ≤ τ → 0 ≤ ∑ j ∈ s, c j * Real.cos (τ * a j)) : c j0 = 0 := by p2m_exact_reverting @P2MW.S_RH_Thesis_GoldenNotEventually_coeff_zero_of_nonneg_tail.solution

end RH.Thesis.GoldenNotEventually
