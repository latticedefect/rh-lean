-- GENERATED statement from intake/raw/plans_2026-12-13/phase_independence/PhaseIndependence.lean@6ce172894 (whole file; commit 6ce172894, plans 2026-12-13/phase independence: PhaseIndependence) :: RH.PhaseIndependence.algebraicIndependent_rat_mul
-- (intake copy intake/raw/plans_2026-12-13/phase_independence/PhaseIndependence.lean; laid out at the pin as module Plans.Dec13.PhaseIndependence = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_PhaseIndependence_algebraicIndependent_rat_mul
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.Subfield.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Algebra.Ring.Subring.Defs
import Mathlib.Algebra.Ring.Subsemiring.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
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

/-- Multiplying each member of a family of complex numbers algebraically independent over `ℚ` by a nonzero algebraic number
keeps it algebraically independent over `ℚ`. On the phase route: it moves `iπ` to `π`. -/
@[blueprint "thm:rh-phaseindependence-algebraicindependent-rat-mul"]
theorem algebraicIndependent_rat_mul {ι : Type*} {x : ι → ℂ} (h : AlgebraicIndependent ℚ x) (c : ι → ℚ̄)
    (hc : ∀ i, c i ≠ 0) : AlgebraicIndependent ℚ (fun i => (c i : ℂ) * x i) := by p2m_exact_reverting @P2MW.S_RH_PhaseIndependence_algebraicIndependent_rat_mul.solution

end

end RH.PhaseIndependence
