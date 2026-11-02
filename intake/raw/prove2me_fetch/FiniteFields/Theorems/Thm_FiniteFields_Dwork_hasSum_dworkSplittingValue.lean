import Mathlib
import Definitions.Def_FiniteFields_Dwork_AdditiveCharacter

open scoped BigOperators WithZero
open FiniteFields.Dwork
variable (k : Type*) (p : ℕ) [Fact p.Prime] [Field k] [hpChar : CharP k p] [Finite k]
attribute [local instance] FiniteFields.Dwork.dw4eResiduePrimeAlgebra
attribute [local instance] FiniteFields.Dwork.dw4eDecidableEq

theorem FiniteFields.Dwork.hasSum_dworkSplittingValue (x : k) :
    HasSum
      (fun n : ℕ => PowerSeries.coeff n (dworkSplittingFunction k p) *
        ramifiedTeichmullerLift k p x ^ n)
      (dworkSplittingValue k p x) := by sorry
