import Mathlib
import Definitions.Def_FiniteFields_Dwork_AdditiveCharacter

open PowerSeries IsUltrametricDist
open FiniteFields.Dwork
variable (k : Type*) (p : ℕ) [Fact p.Prime] [Field k] [CharP k p] [Finite k]
attribute [local instance] FiniteFields.Dwork.dw4e2TraceLimitResiduePrimeAlgebra

theorem FiniteFields.Dwork.frobenius_wittTraceTeichmuller (x : k) :
    WittVector.frobenius (wittTraceTeichmuller k p (teichmullerLift k p x))
      = wittTraceTeichmuller k p (teichmullerLift k p x) := by sorry
