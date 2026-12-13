-- GENERATED statement from intake/raw/plans_2026-12-13/phase_independence/PhaseIndependence.lean@6ce172894 (whole file; commit 6ce172894, plans 2026-12-13/phase independence: PhaseIndependence) :: RH.PhaseIndependence.phi_rpow_e_of_schanuel
-- (intake copy intake/raw/plans_2026-12-13/phase_independence/PhaseIndependence.lean; laid out at the pin as module Plans.Dec13.PhaseIndependence = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_PhaseIndependence_phi_rpow_e_of_schanuel
import Definitions.Def_U64_OAIStatements
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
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

/-- **`φ^e`** (door from Schanuel): `log φ`, `e`, `φ^e` and `π` are algebraically independent over `ℚ`. On the phase route:
the golden touch `log φ`, the hyperbolic unit `e`, their exponential `φ^e` and the half-turn `π` satisfy no polynomial
relation; in particular no polynomial in `e` and `π` gives `φ^e`. -/
@[blueprint "thm:rh-phaseindependence-phi-rpow-e-of-schanuel"]
theorem phi_rpow_e_of_schanuel (hS : OAISchanuel) :
    AlgebraicIndependent ℚ ![Real.log Real.goldenRatio, Real.exp 1, Real.goldenRatio ^ Real.exp 1, π] := by p2m_exact_reverting @P2MW.S_RH_PhaseIndependence_phi_rpow_e_of_schanuel.solution

end

end RH.PhaseIndependence
