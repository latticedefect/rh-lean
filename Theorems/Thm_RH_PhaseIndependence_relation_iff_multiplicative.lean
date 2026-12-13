-- GENERATED statement from intake/raw/plans_2026-12-13/phase_independence/PhaseIndependence.lean@6ce172894 (whole file; commit 6ce172894, plans 2026-12-13/phase independence: PhaseIndependence) :: RH.PhaseIndependence.relation_iff_multiplicative
-- (intake copy intake/raw/plans_2026-12-13/phase_independence/PhaseIndependence.lean; laid out at the pin as module Plans.Dec13.PhaseIndependence = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_PhaseIndependence_relation_iff_multiplicative
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic

namespace RH.PhaseIndependence

noncomputable section
open scoped Real Complex
open Complex Polynomial IntermediateField

/-- **Relations are multiplicative**: for integers `nⱼ`, `Σ nⱼ θⱼ ∈ πℤ` exactly when `Π (e^{iθⱼ})^{nⱼ} = ±1`. On the phase
route: the linear independence the holonomy door assumes fails only through such a relation among the phases. -/
@[blueprint "thm:rh-phaseindependence-relation-iff-multiplicative"]
theorem relation_iff_multiplicative {ι : Type*} [Fintype ι] (θ : ι → ℝ) (n : ι → ℤ) :
    (∃ m : ℤ, ∑ j, (n j : ℝ) * θ j = m * π) ↔
      ∃ m : ℤ, ∏ j, cexp ((θ j : ℂ) * I) ^ n j = (-1) ^ m := by p2m_exact_reverting @P2MW.S_RH_PhaseIndependence_relation_iff_multiplicative.solution

end

end RH.PhaseIndependence
