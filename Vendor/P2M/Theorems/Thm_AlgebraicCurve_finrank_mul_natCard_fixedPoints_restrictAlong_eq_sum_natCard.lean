import Mathlib
import Vendor.FLT.Definitions.Def_AlgebraicCurve_BaseChangeGalois
import Vendor.FLT.Definitions.Def_AlgebraicCurve_Correspondence
import P2M.Util
import Vendor.P2M.Sol.S_AlgebraicCurve_finrank_mul_natCard_fixedPoints_restrictAlong_eq_sum_natCard

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

theorem AlgebraicCurve.finrank_mul_natCard_fixedPoints_restrictAlong_eq_sum_natCard
    (K F' M : Type*) [Field K] [Field F'] [Field M] [Algebra K F'] [Algebra K M] [Algebra F' M]
    [IsScalarTower K F' M] [FiniteDimensional F' M] [IsGalois F' M]
    (φ : F' →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral)
    (ψ : M →ₐ[K] M) (hψ : ψ.toRingHom.IsIntegral)
    (hcomp : ∀ x : F', ψ (algebraMap F' M x) = algebraMap F' M (φ x))
    (hfin : (Function.fixedPoints (AlgebraicCurve.Place.restrictAlong φ hφ)).Finite) :
    (∀ τ : M ≃ₐ[F'] M,
        {W : AlgebraicCurve.Place K M | W.restrictAlong ψ hψ =
            AlgebraicCurve.SemilinearAut.ofAlgAut (τ.restrictScalars K) • W}.Finite) ∧
      Module.finrank F' M *
          Nat.card (Function.fixedPoints (AlgebraicCurve.Place.restrictAlong φ hφ)) =
        ∑ τ : M ≃ₐ[F'] M,
          Nat.card {W : AlgebraicCurve.Place K M | W.restrictAlong ψ hψ =
            AlgebraicCurve.SemilinearAut.ofAlgAut (τ.restrictScalars K) • W} := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicCurve_finrank_mul_natCard_fixedPoints_restrictAlong_eq_sum_natCard.solution
