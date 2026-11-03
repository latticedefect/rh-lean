import Mathlib
import Vendor.P2M.Definitions.Def_AlgebraicCurve_CurveModel
import P2M.Util
import Vendor.P2M.Sol.S_AlgebraicGeometry_exists_algHom_tensorProduct_functionField_pullback_injective_isFractionRing

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve
open scoped TensorProduct

theorem AlgebraicGeometry.exists_algHom_tensorProduct_functionField_pullback_injective_isFractionRing
    {K : Type u} [Field K] (K' : Type u) [Field K'] [Algebra K K']
    {X : Scheme.{u}} (x : X ⟶ Spec (CommRingCat.of K)) [IsIntegral X]
    [IsIntegral ↑(pullback x (Spec.map (CommRingCat.ofHom (algebraMap K K'))))] :
    letI := (baseToFunctionField x).toAlgebra
    letI := (baseToFunctionField
      (pullback.snd x (Spec.map (CommRingCat.ofHom (algebraMap K K'))))).toAlgebra
    ∃ Φ : K' ⊗[K] X.functionField →ₐ[K']
        (pullback x (Spec.map (CommRingCat.ofHom (algebraMap K K')))).functionField,
      Function.Injective Φ ∧
      (letI := Φ.toRingHom.toAlgebra
       IsFractionRing (K' ⊗[K] X.functionField)
         (pullback x (Spec.map (CommRingCat.ofHom (algebraMap K K')))).functionField) ∧
      ∀ (U : X.Opens) [hU : Nonempty (U : Scheme.{u})]
        [hU' : Nonempty (((pullback.fst x (Spec.map (CommRingCat.ofHom (algebraMap K K')))) ⁻¹ᵁ U : (pullback x (Spec.map (CommRingCat.ofHom (algebraMap K K')))).Opens) : Scheme.{u})]
        (s : Γ(X, U)),
        Φ (1 ⊗ₜ X.germToFunctionField U s) =
          (pullback x (Spec.map (CommRingCat.ofHom (algebraMap K K')))).germToFunctionField
            ((pullback.fst x (Spec.map (CommRingCat.ofHom (algebraMap K K')))) ⁻¹ᵁ U)
            ((pullback.fst x (Spec.map (CommRingCat.ofHom (algebraMap K K')))).app U s) := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_exists_algHom_tensorProduct_functionField_pullback_injective_isFractionRing.solution
