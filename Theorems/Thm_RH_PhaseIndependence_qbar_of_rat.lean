-- GENERATED statement from intake/raw/plans_2026-12-13/phase_independence/PhaseIndependence.lean@6ce172894 (whole file; commit 6ce172894, plans 2026-12-13/phase independence: PhaseIndependence) :: RH.PhaseIndependence.qbar_of_rat
-- (intake copy intake/raw/plans_2026-12-13/phase_independence/PhaseIndependence.lean; laid out at the pin as module Plans.Dec13.PhaseIndependence = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_PhaseIndependence_qbar_of_rat
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Defs

namespace RH.PhaseIndependence
local notation "ℚ̄" => algebraicClosure ℚ ℂ

noncomputable section
open scoped Real Complex
open Complex Polynomial IntermediateField

/-- Algebraic independence over `ℚ` of complex numbers is algebraic independence over the algebraic numbers `ℚ̄`. -/
@[blueprint "thm:rh-phaseindependence-qbar-of-rat"]
theorem qbar_of_rat {ι : Type*} {x : ι → ℂ} (h : AlgebraicIndependent ℚ x) : AlgebraicIndependent ℚ̄ x := by p2m_exact_reverting @P2MW.S_RH_PhaseIndependence_qbar_of_rat.solution

end

end RH.PhaseIndependence
