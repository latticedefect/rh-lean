-- GENERATED statement from intake/raw/plans_2026-12-13/phase_independence/PhaseIndependence.lean@6ce172894 (whole file; commit 6ce172894, plans 2026-12-13/phase independence: PhaseIndependence) :: RH.PhaseIndependence.isAlgebraic_of_quadratic
-- (intake copy intake/raw/plans_2026-12-13/phase_independence/PhaseIndependence.lean; laid out at the pin as module Plans.Dec13.PhaseIndependence = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_PhaseIndependence_isAlgebraic_of_quadratic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.RingTheory.Algebraic.Defs

namespace RH.PhaseIndependence
local notation "ℚ̄" => algebraicClosure ℚ ℂ

noncomputable section
open scoped Real Complex
open Complex Polynomial IntermediateField

/-- A complex number killed by a monic quadratic with algebraic coefficients is algebraic over `ℚ`. -/
@[blueprint "thm:rh-phaseindependence-isalgebraic-of-quadratic"]
theorem isAlgebraic_of_quadratic (b c : ℚ̄) (y : ℂ) (h : y ^ 2 + (b : ℂ) * y + c = 0) :
    IsAlgebraic ℚ y := by p2m_exact_reverting @P2MW.S_RH_PhaseIndependence_isAlgebraic_of_quadratic.solution

end

end RH.PhaseIndependence
