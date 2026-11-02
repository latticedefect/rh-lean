import Mathlib
import Definitions.Def_AlgebraicGeometry_SquareZeroDeformation
import Definitions.Def_AlgebraicGeometry_TwoAffineOpenCover

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

universe u

open scoped TensorProduct
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra

theorem AlgebraicGeometry.RelPicard.exists_trivialModDeformations_map_H1_tensor_natural
    {K : Type u} [Field K] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of K))
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) c) (𝒱 : C.TwoAffineOpenCover) :
    ∃ β : ∀ (V : Type u) [AddCommGroup V] [Module K V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V],
        TrivialModDeformations c ε V → (𝒱.structureSheafSections c).H1 ⊗[K] V,
      (∀ (V : Type u) [AddCommGroup V] [Module K V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V]
          (L L' : TrivialModDeformations c ε V), β V L = β V L' ↔ Nonempty (L.1.L ≅ L'.1.L)) ∧
      (∀ (V : Type u) [AddCommGroup V] [Module K V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V],
          Function.Surjective (β V)) ∧
      (∀ (V : Type u) [AddCommGroup V] [Module K V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V]
          (W : Type u) [AddCommGroup W] [Module K W] [Module Kᵐᵒᵖ W] [IsCentralScalar K W]
          (φ : V →ₗ[K] W) (L : TrivialModDeformations c ε V),
          β W (L.map φ) = LinearMap.lTensor ((𝒱.structureSheafSections c).H1) φ (β V L)) := by sorry
