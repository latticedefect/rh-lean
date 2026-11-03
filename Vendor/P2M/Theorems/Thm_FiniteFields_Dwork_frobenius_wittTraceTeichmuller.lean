import Mathlib
import Vendor.P2M.Definitions.Def_FiniteFields_Dwork_AdditiveCharacter
import P2M.Util
import Vendor.P2M.Sol.S_FiniteFields_Dwork_frobenius_wittTraceTeichmuller

open PowerSeries IsUltrametricDist
open FiniteFields.Dwork
variable (k : Type*) (p : ℕ) [Fact p.Prime] [Field k] [CharP k p] [Finite k]
attribute [local instance] FiniteFields.Dwork.dw4e2TraceLimitResiduePrimeAlgebra

theorem FiniteFields.Dwork.frobenius_wittTraceTeichmuller (x : k) :
    WittVector.frobenius (wittTraceTeichmuller k p (teichmullerLift k p x))
      = wittTraceTeichmuller k p (teichmullerLift k p x) := by p2m_exact_reverting @_root_.P2MW.S_FiniteFields_Dwork_frobenius_wittTraceTeichmuller.solution
