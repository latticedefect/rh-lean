-- GENERATED statement from intake/raw/plans_2026-12-13/phase_independence/PhaseIndependence.lean@6ce172894 (whole file; commit 6ce172894, plans 2026-12-13/phase independence: PhaseIndependence) :: RH.PhaseIndependence.algebraicIndependent_of_le_trdeg
-- (intake copy intake/raw/plans_2026-12-13/phase_independence/PhaseIndependence.lean; laid out at the pin as module Plans.Dec13.PhaseIndependence = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_PhaseIndependence_algebraicIndependent_of_le_trdeg
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.CharP.IntermediateField
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.SetTheory.Cardinal.Defs
import Mathlib.SetTheory.Cardinal.Order

namespace RH.PhaseIndependence

noncomputable section
open scoped Real Complex
open Complex Polynomial IntermediateField

/-- **Transcendence degree to independence.** Let `x₁, …, x_m` lie in `ℚ(T)` and let every element of `T` lie in `ℚ[x]` or be
algebraic over `ℚ`. If `ℚ(T)` has transcendence degree at least `m`, then `x` is algebraically independent over `ℚ`. On the
phase route: it reads Schanuel's bound as independence of `log φ`, `e`, `φ^e`, `iπ`. -/
@[blueprint "thm:rh-phaseindependence-algebraicindependent-of-le-trdeg"]
theorem algebraicIndependent_of_le_trdeg {m : ℕ} (T : Set ℂ) (x : Fin m → ℂ)
    (hx : ∀ j, x j ∈ IntermediateField.adjoin ℚ T)
    (hT : ∀ t ∈ T, t ∈ Algebra.adjoin ℚ (Set.range x) ∨ IsAlgebraic ℚ t)
    (hdeg : (m : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ T)) :
    AlgebraicIndependent ℚ x := by p2m_exact_reverting @P2MW.S_RH_PhaseIndependence_algebraicIndependent_of_le_trdeg.solution

end

end RH.PhaseIndependence
