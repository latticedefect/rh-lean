import Mathlib
import Vendor.P2M.Definitions.Def_FiniteFields_Dwork_AdditiveCharacter
import P2M.Util
import Vendor.P2M.Sol.S_FiniteFields_Dwork_exists_natCast_approx

open PowerSeries IsUltrametricDist
open FiniteFields.Dwork
variable (k : Type*) (p : ℕ) [Fact p.Prime] [Field k] [CharP k p] [Finite k]
attribute [local instance] FiniteFields.Dwork.dw4e2TraceLimitResiduePrimeAlgebra
omit [Finite k]

theorem FiniteFields.Dwork.exists_natCast_approx (σ : CoefficientRing (ZMod p) p) (M : ℕ) :
    ∃ N : ℕ, ∃ c : CoefficientRing k p,
      wittPrimeFieldMap k p σ - (N : CoefficientRing k p)
        = (p : CoefficientRing k p) ^ M * c := by p2m_exact_reverting @_root_.P2MW.S_FiniteFields_Dwork_exists_natCast_approx.solution
