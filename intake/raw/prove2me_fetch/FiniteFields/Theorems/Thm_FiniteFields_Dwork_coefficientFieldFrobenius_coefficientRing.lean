import Mathlib
import Definitions.Def_FiniteFields_Dwork_Foundations

open scoped WithZero
open FiniteFields.Dwork
variable (k : Type*) (p : ℕ) [Fact p.Prime] [Field k] [CharP k p] [Finite k]

theorem FiniteFields.Dwork.coefficientFieldFrobenius_coefficientRing (x : CoefficientRing k p) :
    coefficientFieldFrobenius k p (coefficientRingAlgebraMap k p x) =
      coefficientRingAlgebraMap k p (frobeniusLiftEquiv k p x) := by sorry
