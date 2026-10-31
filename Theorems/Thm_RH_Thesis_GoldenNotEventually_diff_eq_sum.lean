-- GENERATED statement from intake/raw/plans_2026-10-31/golden_kernel/KernelNotEventually.lean@860845a (namespace RH.Thesis.GoldenNotEventually) :: RH.Thesis.GoldenNotEventually.diff_eq_sum
-- (intake copy intake/raw/plans_2026-10-31/golden_kernel/KernelNotEventually.lean; laid out at the pin as module Plans.Oct31.KernelNotEventually = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit14 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_GoldenNotEventually_diff_eq_sum
import Definitions.Def_RH_Thesis_GoldenNotEventually
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.Thesis.GoldenNotEventually

open MeasureTheory RH.Thesis

@[blueprint "thm:thesis-goldennoteventually-diff-eq-sum"]
lemma diff_eq_sum (lam x y τ : ℝ) :
    primeCos 1 x τ - primeCos lam y τ = ∑ j ∈ idx ⌊x⌋₊ ⌊y⌋₊, cc j * Real.cos (τ * aa lam j) := by p2m_exact_reverting @P2MW.S_RH_Thesis_GoldenNotEventually_diff_eq_sum.solution

end RH.Thesis.GoldenNotEventually
