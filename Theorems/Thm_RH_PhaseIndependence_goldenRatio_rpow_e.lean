-- GENERATED statement from intake/raw/plans_2026-12-13/phase_independence/PhaseIndependence.lean@6ce172894 (whole file; commit 6ce172894, plans 2026-12-13/phase independence: PhaseIndependence) :: RH.PhaseIndependence.goldenRatio_rpow_e
-- (intake copy intake/raw/plans_2026-12-13/phase_independence/PhaseIndependence.lean; laid out at the pin as module Plans.Dec13.PhaseIndependence = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_PhaseIndependence_goldenRatio_rpow_e
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.Real.GoldenRatio

namespace RH.PhaseIndependence

noncomputable section
open scoped Real Complex
open Complex Polynomial IntermediateField

/-- `φ^e = e^{e log φ}`. -/
@[blueprint "thm:rh-phaseindependence-goldenratio-rpow-e"]
theorem goldenRatio_rpow_e : ((Real.goldenRatio ^ Real.exp 1 : ℝ) : ℂ) =
    cexp (cexp 1 * ((Real.log Real.goldenRatio : ℝ) : ℂ)) := by p2m_exact_reverting @P2MW.S_RH_PhaseIndependence_goldenRatio_rpow_e.solution

end

end RH.PhaseIndependence
