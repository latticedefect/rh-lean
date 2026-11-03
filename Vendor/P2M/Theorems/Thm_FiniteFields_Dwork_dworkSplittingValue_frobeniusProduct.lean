import Mathlib
import Vendor.P2M.Definitions.Def_FiniteFields_Dwork_AdditiveCharacter
import P2M.Util
import Vendor.P2M.Sol.S_FiniteFields_Dwork_dworkSplittingValue_frobeniusProduct

open PowerSeries IsUltrametricDist
open FiniteFields.Dwork
variable (k : Type*) (p : ℕ) [Fact p.Prime] [Field k] [CharP k p] [Finite k]

theorem FiniteFields.Dwork.dworkSplittingValue_frobeniusProduct (x : k) :
    (Additive.toMul (artinHasseWittHom k p
        (wittTraceTeichmuller k p (teichmullerLift k p x)))).val
      = dworkFrobeniusConjugateProduct k p x := by p2m_exact_reverting @_root_.P2MW.S_FiniteFields_Dwork_dworkSplittingValue_frobeniusProduct.solution
