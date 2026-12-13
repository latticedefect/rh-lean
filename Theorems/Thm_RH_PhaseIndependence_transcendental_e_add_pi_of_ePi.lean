-- GENERATED statement from intake/raw/plans_2026-12-13/phase_independence/PhaseIndependence.lean@6ce172894 (whole file; commit 6ce172894, plans 2026-12-13/phase independence: PhaseIndependence) :: RH.PhaseIndependence.transcendental_e_add_pi_of_ePi
-- (intake copy intake/raw/plans_2026-12-13/phase_independence/PhaseIndependence.lean; laid out at the pin as module Plans.Dec13.PhaseIndependence = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_PhaseIndependence_transcendental_e_add_pi_of_ePi
import Definitions.Def_U64_OAIStatements
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.RingTheory.Algebraic.Defs

namespace RH.PhaseIndependence

noncomputable section
open scoped Real Complex
open Complex Polynomial IntermediateField

/-- Under `OAIEPi`, `e`, `π` and `e + π` are transcendental. -/
@[blueprint "thm:rh-phaseindependence-transcendental-e-add-pi-of-epi"]
theorem transcendental_e_add_pi_of_ePi (h : OAIEPi) :
    Transcendental ℚ (Real.exp 1) ∧ Transcendental ℚ π ∧ Transcendental ℚ (Real.exp 1 + π) := by p2m_exact_reverting @P2MW.S_RH_PhaseIndependence_transcendental_e_add_pi_of_ePi.solution

end

end RH.PhaseIndependence
