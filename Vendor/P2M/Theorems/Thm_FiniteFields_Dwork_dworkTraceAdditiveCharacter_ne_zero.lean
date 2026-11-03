import Mathlib
import Vendor.P2M.Definitions.Def_FiniteFields_Dwork_AdditiveCharacter
import P2M.Util
import Vendor.P2M.Sol.S_FiniteFields_Dwork_dworkTraceAdditiveCharacter_ne_zero

open scoped BigOperators WithZero
open FiniteFields.Dwork
variable (k : Type*) (p : ℕ) [Fact p.Prime] [Field k] [hpChar : CharP k p] [Finite k]
attribute [local instance] FiniteFields.Dwork.dw4eResiduePrimeAlgebra
attribute [local instance] FiniteFields.Dwork.dw4eDecidableEq

theorem FiniteFields.Dwork.dworkTraceAdditiveCharacter_ne_zero :
    dworkTraceAdditiveCharacter k p ≠ 0 := by p2m_exact_reverting @_root_.P2MW.S_FiniteFields_Dwork_dworkTraceAdditiveCharacter_ne_zero.solution
