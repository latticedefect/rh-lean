import Mathlib
import Definitions.Def_AlgebraicCurve_DivisorClassGroup

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

open AlgebraicCurve

theorem AlgebraicCurve.Place.exists_isIntegral_adjoin_and_ord_eq_one_and_forall_ord_eq_zero
    {k F : Type*} [Field k] [Field F] [Algebra k F] (x : F) (hx : Transcendental k x)
    [FiniteDimensional (IntermediateField.adjoin k ({x} : Set F)) F]
    [Algebra.IsSeparable (IntermediateField.adjoin k ({x} : Set F)) F]
    (S : Finset (Place k F)) (P : Place k F) (hP : P ∈ S)
    (hS : ∀ Q ∈ S, x ∈ Q.toValuationSubring) :
    ∃ y : F, IsIntegral (Algebra.adjoin k ({x} : Set F)) y ∧ P.ord y = 1 ∧
      ∀ Q ∈ S, Q ≠ P → Q.ord y = 0 := by sorry
