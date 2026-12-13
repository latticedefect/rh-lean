-- GENERATED statement from intake/raw/plans_2026-12-13/phase_independence/PhaseIndependence.lean@6ce172894 (whole file; commit 6ce172894, plans 2026-12-13/phase independence: PhaseIndependence) :: RH.PhaseIndependence.real_add_imag_eq_zero
-- (intake copy intake/raw/plans_2026-12-13/phase_independence/PhaseIndependence.lean; laid out at the pin as module Plans.Dec13.PhaseIndependence = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_PhaseIndependence_real_add_imag_eq_zero
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace RH.PhaseIndependence

noncomputable section
open scoped Real Complex
open Complex Polynomial IntermediateField

/-- A rational combination of a real number and an imaginary number vanishes only when both terms do. -/
@[blueprint "thm:rh-phaseindependence-real-add-imag-eq-zero"]
theorem real_add_imag_eq_zero {q r : ℚ} {a b : ℝ} (h : q • (a : ℂ) + r • ((b : ℂ) * I) = 0) :
    (q : ℝ) * a = 0 ∧ (r : ℝ) * b = 0 := by p2m_exact_reverting @P2MW.S_RH_PhaseIndependence_real_add_imag_eq_zero.solution

end

end RH.PhaseIndependence
