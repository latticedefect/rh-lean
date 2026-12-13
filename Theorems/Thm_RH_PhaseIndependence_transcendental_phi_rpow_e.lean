-- GENERATED statement from intake/raw/plans_2026-12-13/phase_independence/PhaseIndependence.lean@6ce172894 (whole file; commit 6ce172894, plans 2026-12-13/phase independence: PhaseIndependence) :: RH.PhaseIndependence.transcendental_phi_rpow_e
-- (intake copy intake/raw/plans_2026-12-13/phase_independence/PhaseIndependence.lean; laid out at the pin as module Plans.Dec13.PhaseIndependence = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_PhaseIndependence_transcendental_phi_rpow_e
import Definitions.Def_U64_OAIStatements
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.RingTheory.Algebraic.Defs

namespace RH.PhaseIndependence

noncomputable section
open scoped Real Complex
open Complex Polynomial IntermediateField

/-- Under Schanuel, `φ^e` is transcendental. -/
@[blueprint "thm:rh-phaseindependence-transcendental-phi-rpow-e"]
theorem transcendental_phi_rpow_e (hS : OAISchanuel) : Transcendental ℚ (Real.goldenRatio ^ Real.exp 1) := by p2m_exact_reverting @P2MW.S_RH_PhaseIndependence_transcendental_phi_rpow_e.solution

end

end RH.PhaseIndependence
