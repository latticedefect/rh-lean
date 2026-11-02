import Mathlib
import Definitions.Def_AlgebraicCurve_PlaceEvaluation

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

open AlgebraicCurve Polynomial

theorem AlgebraicCurve.Place.derivative_evalEval_evalAt_ne_zero_of_ord_sub_eq_one_of_forall_evalAt_ne_of_isSeparable
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (x₀ : F) [FiniteDimensional (IntermediateField.adjoin K ({x₀} : Set F)) F]
    (hrat : ∀ w : Place K F, w.IsRational)
    {z y : F} (hz : Transcendental K z)
    [Algebra.IsSeparable (IntermediateField.adjoin K ({z} : Set F)) F]
    (G : Polynomial (Polynomial K)) (hGirr : Irreducible G)
    (hG : (G.map (Polynomial.mapRingHom (algebraMap K F))).evalEval z y = 0)
    (Q : Place K F) (hzQ : z ∈ Q.toValuationSubring) (hyQ : y ∈ Q.toValuationSubring)
    (he : Q.ord (z - algebraMap K F (Q.evalAt z)) = 1)
    (hlead : G.leadingCoeff.eval (Q.evalAt z) ≠ 0)
    (hsep : ∀ Q' : Place K F, Q' ≠ Q → z ∈ Q'.toValuationSubring → Q'.evalAt z = Q.evalAt z →
      y ∈ Q'.toValuationSubring → Q'.evalAt y ≠ Q.evalAt y) :
    (Polynomial.derivative G).evalEval (Q.evalAt z) (Q.evalAt y) ≠ 0 := by sorry
