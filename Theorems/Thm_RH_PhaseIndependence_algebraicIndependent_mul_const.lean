-- GENERATED statement from intake/raw/plans_2026-12-13/phase_independence/PhaseIndependence.lean@6ce172894 (whole file; commit 6ce172894, plans 2026-12-13/phase independence: PhaseIndependence) :: RH.PhaseIndependence.algebraicIndependent_mul_const
-- (intake copy intake/raw/plans_2026-12-13/phase_independence/PhaseIndependence.lean; laid out at the pin as module Plans.Dec13.PhaseIndependence = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_PhaseIndependence_algebraicIndependent_mul_const
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Defs

namespace RH.PhaseIndependence

noncomputable section
open scoped Real Complex
open Complex Polynomial IntermediateField

/-- Multiplying each member of an algebraically independent family by a nonzero scalar of the base field keeps it
algebraically independent. On the phase route: `touch (p + 1) = ½ log p` and `iπ/5 ↦ π` are such scalings. -/
@[blueprint "thm:rh-phaseindependence-algebraicindependent-mul-const"]
theorem algebraicIndependent_mul_const {ι K A : Type*} [Field K] [CommRing A] [Algebra K A]
    {x : ι → A} (hx : AlgebraicIndependent K x) (c : ι → K) (hc : ∀ i, c i ≠ 0) :
    AlgebraicIndependent K (fun i => algebraMap K A (c i) * x i) := by p2m_exact_reverting @P2MW.S_RH_PhaseIndependence_algebraicIndependent_mul_const.solution

end

end RH.PhaseIndependence
