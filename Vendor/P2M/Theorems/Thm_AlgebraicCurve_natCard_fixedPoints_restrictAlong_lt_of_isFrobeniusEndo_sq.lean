import Mathlib
import Vendor.FLT.Definitions.Def_AlgebraicCurve_Correspondence
import Vendor.FLT.Definitions.Def_AlgebraicCurve_FrobeniusEndo
import Vendor.FLT.Definitions.Def_AlgebraicCurve_IsCurveOver
import Vendor.P2M.Definitions.Def_AlgebraicCurve_Repartitions
import P2M.Util
import Vendor.P2M.Sol.S_AlgebraicCurve_natCard_fixedPoints_restrictAlong_lt_of_isFrobeniusEndo_sq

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
        q ^ 2 + 1 + (2 * AlgebraicCurve.genusFF K E + 1) * q := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicCurve_natCard_fixedPoints_restrictAlong_lt_of_isFrobeniusEndo_sq.solution
