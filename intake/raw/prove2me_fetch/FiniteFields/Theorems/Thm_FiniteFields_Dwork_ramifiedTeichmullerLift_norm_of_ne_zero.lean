import Mathlib
import Definitions.Def_FiniteFields_Dwork_AdditiveCharacter

open scoped BigOperators WithZero
open FiniteFields.Dwork
variable (k : Type*) (p : ℕ) [Fact p.Prime] [Field k] [hpChar : CharP k p] [Finite k]
attribute [local instance] FiniteFields.Dwork.dw4eResiduePrimeAlgebra
attribute [local instance] FiniteFields.Dwork.dw4eDecidableEq

theorem FiniteFields.Dwork.ramifiedTeichmullerLift_norm_of_ne_zero {x : k} (hx : x ≠ 0) :
    ‖ramifiedTeichmullerLift k p x‖ = 1 := by sorry
