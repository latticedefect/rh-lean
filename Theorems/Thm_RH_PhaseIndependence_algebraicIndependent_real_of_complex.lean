-- GENERATED statement from intake/raw/plans_2026-12-13/phase_independence/PhaseIndependence.lean@6ce172894 (whole file; commit 6ce172894, plans 2026-12-13/phase independence: PhaseIndependence) :: RH.PhaseIndependence.algebraicIndependent_real_of_complex
-- (intake copy intake/raw/plans_2026-12-13/phase_independence/PhaseIndependence.lean; laid out at the pin as module Plans.Dec13.PhaseIndependence = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_PhaseIndependence_algebraicIndependent_real_of_complex
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Defs

namespace RH.PhaseIndependence

noncomputable section
open scoped Real Complex
open Complex Polynomial IntermediateField

/-- A family of real numbers whose complex images are algebraically independent over `ℚ` is algebraically independent over
`ℚ`. -/
@[blueprint "thm:rh-phaseindependence-algebraicindependent-real-of-complex"]
theorem algebraicIndependent_real_of_complex {ι : Type*} {x : ι → ℝ}
    (h : AlgebraicIndependent ℚ (fun i => (x i : ℂ))) : AlgebraicIndependent ℚ x := by p2m_exact_reverting @P2MW.S_RH_PhaseIndependence_algebraicIndependent_real_of_complex.solution

end

end RH.PhaseIndependence
