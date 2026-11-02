import Mathlib
import Definitions.Def_AlgebraicCurve_CurveModel
import Definitions.Def_AlgebraicCurve_IsCurveOver
import Definitions.Def_AlgebraicCurve_Correspondence

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry AlgebraicCurve

universe u v

theorem AlgebraicCurve.CurveModel.exists_semilinear_iso_pointEquivPlace_eq_restrictAlong_frobenius
    (k : Type*) (K : Type u) (F₀ : Type*) (F : Type v) [Field k] [Finite k] [Field K] [IsAlgClosed K]
    [Field F₀] [Field F] [Algebra k F₀] [Algebra K F] [Algebra F₀ F] [AlgebraicCurve.IsCurveOver K F]
    (hgen : IntermediateField.adjoin K (Set.range (algebraMap F₀ F)) = ⊤)
    (φ : F →ₐ[K] F) (hφi : φ.toRingHom.IsIntegral)
    (hφ : ∀ x : F₀, φ (algebraMap F₀ F x) = algebraMap F₀ F (x ^ Nat.card k))
    (M : CurveModel K F) :
    ∃ σ : K →+* K, (∀ c : K, σ c = c ^ Nat.card k) ∧
      ∃ B : M.C ≅ M.C, B.hom ≫ M.toBase ≫ Spec.map (CommRingCat.ofHom σ) = M.toBase ∧
        ∀ y : {q : Spec (CommRingCat.of K) ⟶ M.C // q ≫ M.toBase = 𝟙 _},
          ∃ hy : (Spec.map (CommRingCat.ofHom σ) ≫ y.1 ≫ B.hom) ≫ M.toBase = 𝟙 _,
            M.pointEquivPlace ⟨Spec.map (CommRingCat.ofHom σ) ≫ y.1 ≫ B.hom, hy⟩ =
              AlgebraicCurve.Place.restrictAlong φ hφi (M.pointEquivPlace y) := by sorry
