import Mathlib
import Definitions.Def_FiniteFields_Dwork_TraceFormula

open Polynomial
open scoped NNReal WithZero
open FiniteFields.Dwork
variable (k : Type*) (p : ℕ) [Fact p.Prime] [Field k] [CharP k p] [Finite k]

theorem FiniteFields.Dwork.coefficientField_valuation_p :
    Valued.v (p : CoefficientField k p) = WithZero.exp (-1 : ℤ) := by sorry
