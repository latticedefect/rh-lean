import Mathlib
import Definitions.Def_JacJ1Iface
import Definitions.Def_AlgebraicGeometry_RelativeGroupLaw
import Definitions.Def_AlgebraicGeometry_NeronModelEndomorphismExtension
import Definitions.Def_AlgebraicGeometry_RelativeGroupLawEndDegree

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.RelativeGroupLaw.exists_isHomogeneous_eval_eq_endDegree_of_abelianSchemePropertyBundle
    (K : Type u) [Field K] [IsAlgClosed K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    {ι : Type*} [Fintype ι] (α : ι → SchemeHomOver f f)
    (hα : ∀ (i : ι) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) (α i) =
        L.mul t (NeronModelInfra.schemeHomOverComp x (α i)) (NeronModelInfra.schemeHomOverComp y (α i))) :
    ∃ P : MvPolynomial ι ℚ, P.IsHomogeneous (2 * g) ∧
      ∀ n : ι → ℤ,
        ((L.endDegree (letI := L.pointCommGroup hc f; ∏ i, α i ^ n i) : ℕ) : ℚ) =
          MvPolynomial.eval (fun i => (n i : ℚ)) P := by sorry
