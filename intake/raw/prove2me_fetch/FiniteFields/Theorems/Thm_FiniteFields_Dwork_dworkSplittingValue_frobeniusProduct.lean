import Mathlib
import Definitions.Def_FiniteFields_Dwork_AdditiveCharacter

open PowerSeries IsUltrametricDist
open FiniteFields.Dwork
variable (k : Type*) (p : ℕ) [Fact p.Prime] [Field k] [CharP k p] [Finite k]

theorem FiniteFields.Dwork.dworkSplittingValue_frobeniusProduct (x : k) :
    (Additive.toMul (artinHasseWittHom k p
        (wittTraceTeichmuller k p (teichmullerLift k p x)))).val
      = dworkFrobeniusConjugateProduct k p x := by sorry
