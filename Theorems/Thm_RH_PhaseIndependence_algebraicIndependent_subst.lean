-- GENERATED statement from intake/raw/plans_2026-12-13/phase_independence/PhaseIndependence.lean@6ce172894 (whole file; commit 6ce172894, plans 2026-12-13/phase independence: PhaseIndependence) :: RH.PhaseIndependence.algebraicIndependent_subst
-- (intake copy intake/raw/plans_2026-12-13/phase_independence/PhaseIndependence.lean; laid out at the pin as module Plans.Dec13.PhaseIndependence = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_PhaseIndependence_algebraicIndependent_subst
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Defs

namespace RH.PhaseIndependence

noncomputable section
open scoped Real Complex
open Complex Polynomial IntermediateField

/-- Composing an algebraically independent family with an injective substitution `Xᵢ ↦ σ(Xᵢ)` gives an algebraically
independent family. On the phase route: the scalings and shifts below are such substitutions. -/
@[blueprint "thm:rh-phaseindependence-algebraicindependent-subst"]
theorem algebraicIndependent_subst {ι R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {x : ι → A} (hx : AlgebraicIndependent R x)
    (σ : MvPolynomial ι R →ₐ[R] MvPolynomial ι R) (hσ : Function.Injective σ) :
    AlgebraicIndependent R (fun i => MvPolynomial.aeval x (σ (MvPolynomial.X i))) := by p2m_exact_reverting @P2MW.S_RH_PhaseIndependence_algebraicIndependent_subst.solution

end

end RH.PhaseIndependence
