-- GENERATED statement from intake/raw/plans_2026-10-31/band/Band.lean@bb583e9 (namespaces RH.Thesis.CC and RH.Thesis.CC.Band) :: RH.Thesis.CC.archKernel_ge_partial
-- (intake copy intake/raw/plans_2026-10-31/band/Band.lean; laid out at the pin as module Plans.Oct31.Band = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit16 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import Definitions.Def_RH_Thesis_CC
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Finset.Range
import Mathlib.Data.Real.Basic

namespace RH.Thesis.CC

open RH.Thesis

/-- **A rigorous lower bound for the archimedean kernel from a finite head of the series.** -/
@[blueprint "thm:thesis-cc-archkernel-ge-partial"]
theorem archKernel_ge_partial (τ : ℝ) (N : ℕ) :
    archKernel 0 + ∑ n ∈ Finset.range N, termK n τ ≤ archKernel τ := by sorry

end RH.Thesis.CC
