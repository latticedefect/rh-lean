import Mathlib
import Definitions.Def_FiniteFields_Dwork_AdditiveCharacter

open PowerSeries IsUltrametricDist
open FiniteFields.Dwork
variable (k : Type*) (p : ℕ) [Fact p.Prime] [Field k] [CharP k p] [Finite k]
attribute [local instance] FiniteFields.Dwork.dw4e2TraceLimitResiduePrimeAlgebra
omit [Finite k]

theorem FiniteFields.Dwork.exists_natCast_approx (σ : CoefficientRing (ZMod p) p) (M : ℕ) :
    ∃ N : ℕ, ∃ c : CoefficientRing k p,
      wittPrimeFieldMap k p σ - (N : CoefficientRing k p)
        = (p : CoefficientRing k p) ^ M * c := by sorry
