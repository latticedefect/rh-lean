import Mathlib
import Vendor.P2M.Definitions.Def_FiniteFields_Dwork_AdditiveCharacter
import P2M.Util
import Vendor.P2M.Sol.S_FiniteFields_Dwork_ramifiedTeichmullerLift_norm_of_ne_zero

open scoped BigOperators WithZero
open FiniteFields.Dwork
variable (k : Type*) (p : ℕ) [Fact p.Prime] [Field k] [hpChar : CharP k p] [Finite k]
attribute [local instance] FiniteFields.Dwork.dw4eResiduePrimeAlgebra
attribute [local instance] FiniteFields.Dwork.dw4eDecidableEq

theorem FiniteFields.Dwork.ramifiedTeichmullerLift_norm_of_ne_zero {x : k} (hx : x ≠ 0) :
    ‖ramifiedTeichmullerLift k p x‖ = 1 := by p2m_exact_reverting @_root_.P2MW.S_FiniteFields_Dwork_ramifiedTeichmullerLift_norm_of_ne_zero.solution
