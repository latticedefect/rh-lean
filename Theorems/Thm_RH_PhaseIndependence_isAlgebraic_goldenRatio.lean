-- GENERATED statement from intake/raw/plans_2026-12-13/phase_independence/PhaseIndependence.lean@6ce172894 (whole file; commit 6ce172894, plans 2026-12-13/phase independence: PhaseIndependence) :: RH.PhaseIndependence.isAlgebraic_goldenRatio
-- (intake copy intake/raw/plans_2026-12-13/phase_independence/PhaseIndependence.lean; laid out at the pin as module Plans.Dec13.PhaseIndependence = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_PhaseIndependence_isAlgebraic_goldenRatio
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.RingTheory.Algebraic.Defs

namespace RH.PhaseIndependence

noncomputable section
open scoped Real Complex
open Complex Polynomial IntermediateField

/-- The golden ratio is algebraic: `φ² − φ − 1 = 0`. -/
@[blueprint "thm:rh-phaseindependence-isalgebraic-goldenratio"]
theorem isAlgebraic_goldenRatio : IsAlgebraic ℚ (Real.goldenRatio : ℂ) := by p2m_exact_reverting @P2MW.S_RH_PhaseIndependence_isAlgebraic_goldenRatio.solution

end

end RH.PhaseIndependence
