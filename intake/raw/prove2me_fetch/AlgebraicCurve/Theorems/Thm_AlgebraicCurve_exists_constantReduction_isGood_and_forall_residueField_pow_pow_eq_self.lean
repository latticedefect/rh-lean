import Mathlib
import Definitions.Def_AlgebraicCurve_ConstantReduction
import Definitions.Def_AlgebraicCurve_IsCurveOver

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

open AlgebraicCurve

universe u v

theorem AlgebraicCurve.exists_constantReduction_isGood_and_forall_residueField_pow_pow_eq_self
    (K : Type u) (F : Type v) [Field K] [Field F] [Algebra K F] [IsAlgClosed K]
    (p : ℕ) [ExpChar K p]
    (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    [IsCurveOver K F] :
    ∃ (A : ValuationSubring K) (Fbar : Type v) (_ : Field Fbar)
      (_ : Algebra (IsLocalRing.ResidueField A) Fbar)
      (_ : IsAlgClosed (IsLocalRing.ResidueField A))
      (_ : IsCurveOver (IsLocalRing.ResidueField A) Fbar)
      (R : ConstantReduction A F Fbar),
      R.IsGood ∧
        (∀ a : IsLocalRing.ResidueField A, ∃ n : ℕ, 0 < n ∧ a ^ p ^ n = a) ∧
          ∃ y : Fbar, Transcendental (IsLocalRing.ResidueField A) y ∧
            FiniteDimensional
              (IntermediateField.adjoin (IsLocalRing.ResidueField A) ({y} : Set Fbar)) Fbar := by sorry
