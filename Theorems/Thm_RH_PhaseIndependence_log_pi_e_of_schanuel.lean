-- GENERATED statement from intake/raw/plans_2026-12-13/phase_independence/PhaseIndependence.lean@6ce172894 (whole file; commit 6ce172894, plans 2026-12-13/phase independence: PhaseIndependence) :: RH.PhaseIndependence.log_pi_e_of_schanuel
-- (intake copy intake/raw/plans_2026-12-13/phase_independence/PhaseIndependence.lean; laid out at the pin as module Plans.Dec13.PhaseIndependence = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_PhaseIndependence_log_pi_e_of_schanuel
import Definitions.Def_U64_OAIStatements
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Rat
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.RingTheory.AlgebraicIndependent.Defs

namespace RH.PhaseIndependence

noncomputable section
open scoped Real Complex
open Complex Polynomial IntermediateField

/-- Under Schanuel (`n = 3`, `z = (1, log φ, iπ)`), `log φ`, `iπ`, `e` are algebraically independent over `ℚ`. -/
@[blueprint "thm:rh-phaseindependence-log-pi-e-of-schanuel"]
theorem log_pi_e_of_schanuel (hS : OAISchanuel) :
    AlgebraicIndependent ℚ ![((Real.log Real.goldenRatio : ℝ) : ℂ), (π : ℂ) * I, cexp 1] := by p2m_exact_reverting @P2MW.S_RH_PhaseIndependence_log_pi_e_of_schanuel.solution

end

end RH.PhaseIndependence
