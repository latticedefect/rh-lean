-- GENERATED statement from intake/raw/plans_2026-12-13/phase_independence/PhaseIndependence.lean@6ce172894 (whole file; commit 6ce172894, plans 2026-12-13/phase independence: PhaseIndependence) :: RH.PhaseIndependence.exp_angle_quadratic
-- (intake copy intake/raw/plans_2026-12-13/phase_independence/PhaseIndependence.lean; laid out at the pin as module Plans.Dec13.PhaseIndependence = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_PhaseIndependence_exp_angle_quadratic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.PhaseIndependence

noncomputable section
open scoped Real Complex
open Complex Polynomial IntermediateField

/-- `e^{iθ}` is a root of `z² − 2 cos θ · z + 1`. -/
@[blueprint "thm:rh-phaseindependence-exp-angle-quadratic"]
theorem exp_angle_quadratic (θ : ℝ) :
    cexp ((θ : ℂ) * I) ^ 2 - ((2 * Real.cos θ : ℝ) : ℂ) * cexp ((θ : ℂ) * I) + 1 = 0 := by p2m_exact_reverting @P2MW.S_RH_PhaseIndependence_exp_angle_quadratic.solution

end

end RH.PhaseIndependence
