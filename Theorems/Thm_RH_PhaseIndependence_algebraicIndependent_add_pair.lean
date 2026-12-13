-- GENERATED statement from intake/raw/plans_2026-12-13/phase_independence/PhaseIndependence.lean@6ce172894 (whole file; commit 6ce172894, plans 2026-12-13/phase independence: PhaseIndependence) :: RH.PhaseIndependence.algebraicIndependent_add_pair
-- (intake copy intake/raw/plans_2026-12-13/phase_independence/PhaseIndependence.lean; laid out at the pin as module Plans.Dec13.PhaseIndependence = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_PhaseIndependence_algebraicIndependent_add_pair
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Defs

namespace RH.PhaseIndependence

noncomputable section
open scoped Real Complex
open Complex Polynomial IntermediateField

/-- If `x, y` are algebraically independent over `ℚ`, so are `x + y, y`. -/
@[blueprint "thm:rh-phaseindependence-algebraicindependent-add-pair"]
theorem algebraicIndependent_add_pair {A : Type*} [CommRing A] [Algebra ℚ A] {x y : A}
    (h : AlgebraicIndependent ℚ ![x, y]) : AlgebraicIndependent ℚ ![x + y, y] := by p2m_exact_reverting @P2MW.S_RH_PhaseIndependence_algebraicIndependent_add_pair.solution

end

end RH.PhaseIndependence
