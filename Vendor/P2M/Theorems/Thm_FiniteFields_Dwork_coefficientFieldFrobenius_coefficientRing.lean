import Mathlib
import Vendor.P2M.Definitions.Def_FiniteFields_Dwork_Foundations
import P2M.Util
import Vendor.P2M.Sol.S_FiniteFields_Dwork_coefficientFieldFrobenius_coefficientRing

open scoped WithZero
open FiniteFields.Dwork
variable (k : Type*) (p : ℕ) [Fact p.Prime] [Field k] [CharP k p] [Finite k]

theorem FiniteFields.Dwork.coefficientFieldFrobenius_coefficientRing (x : CoefficientRing k p) :
    coefficientFieldFrobenius k p (coefficientRingAlgebraMap k p x) =
      coefficientRingAlgebraMap k p (frobeniusLiftEquiv k p x) := by p2m_exact_reverting @_root_.P2MW.S_FiniteFields_Dwork_coefficientFieldFrobenius_coefficientRing.solution
