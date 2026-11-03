import Mathlib
import Vendor.P2M.Definitions.Def_FiniteFields_Dwork_TraceFormula
import P2M.Util
import Vendor.P2M.Sol.S_FiniteFields_Dwork_coefficientField_valuation_p

open Polynomial
open scoped NNReal WithZero
open FiniteFields.Dwork
variable (k : Type*) (p : ℕ) [Fact p.Prime] [Field k] [CharP k p] [Finite k]

theorem FiniteFields.Dwork.coefficientField_valuation_p :
    Valued.v (p : CoefficientField k p) = WithZero.exp (-1 : ℤ) := by p2m_exact_reverting @_root_.P2MW.S_FiniteFields_Dwork_coefficientField_valuation_p.solution
