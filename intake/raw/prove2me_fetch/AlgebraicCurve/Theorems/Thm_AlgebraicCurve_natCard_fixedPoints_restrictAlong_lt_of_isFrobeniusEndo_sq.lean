import Mathlib
import Definitions.Def_AlgebraicCurve_Correspondence
import Definitions.Def_AlgebraicCurve_FrobeniusEndo
import Definitions.Def_AlgebraicCurve_IsCurveOver
import Definitions.Def_AlgebraicCurve_Repartitions

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

theorem AlgebraicCurve.natCard_fixedPoints_restrictAlong_lt_of_isFrobeniusEndo_sq
    (K E : Type*) [Field K] [IsAlgClosed K] [Field E] [Algebra K E]
    [AlgebraicCurve.IsCurveOver K E]
    (hfg : ∃ s : Finset E, IntermediateField.adjoin K (s : Set E) = ⊤)
    (q : ℕ) (hq : (AlgebraicCurve.genusFF K E + 1) ^ 2 < q)
    (ψ : E →ₐ[K] E) (hψi : ψ.toRingHom.IsIntegral)
    (hψ : AlgebraicCurve.IsFrobeniusEndo (q ^ 2) ψ) :
    (Function.fixedPoints (AlgebraicCurve.Place.restrictAlong ψ hψi)).Finite ∧
      Nat.card (Function.fixedPoints (AlgebraicCurve.Place.restrictAlong ψ hψi)) <
        q ^ 2 + 1 + (2 * AlgebraicCurve.genusFF K E + 1) * q := by sorry
