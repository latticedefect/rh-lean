-- GENERATED statement from intake/raw/plans_2026-12-13/phase_independence/PhaseIndependence.lean@6ce172894 (whole file; commit 6ce172894, plans 2026-12-13/phase independence: PhaseIndependence) :: RH.PhaseIndependence.goldenRatio_eq_two_cos
-- (intake copy intake/raw/plans_2026-12-13/phase_independence/PhaseIndependence.lean; laid out at the pin as module Plans.Dec13.PhaseIndependence = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_PhaseIndependence_goldenRatio_eq_two_cos
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.Real.GoldenRatio

namespace RH.PhaseIndependence

noncomputable section
open scoped Real Complex
open Complex Polynomial IntermediateField

@[blueprint "thm:rh-phaseindependence-goldenratio-eq-two-cos"]
theorem goldenRatio_eq_two_cos : Real.goldenRatio = 2 * Real.cos (π / 5) := by p2m_exact_reverting @P2MW.S_RH_PhaseIndependence_goldenRatio_eq_two_cos.solution

end

end RH.PhaseIndependence
