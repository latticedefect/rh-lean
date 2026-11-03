import Mathlib
import Vendor.P2M.Definitions.Def_FiniteFields_Dwork_TraceFormula
import P2M.Util -- rule WRAP: p2m_open

namespace P2MW.S_FiniteFields_Dwork_coefficientField_valuation_p -- rule WRAP: raw platform solution laid under its own namespace (vendor_p2m.py)
open Polynomial
open scoped NNReal WithZero
open FiniteFields.Dwork
variable (k : Type*) (p : ℕ) [Fact p.Prime] [Field k] [CharP k p] [Finite k]
theorem solution :
    Valued.v (p : CoefficientField k p) = WithZero.exp (-1 : ℤ) := by
  rw [show (p : CoefficientField k p) =
      ((p : WithVal (coefficientValuation k p)) : CoefficientField k p) by
        exact (map_natCast
          (UniformSpace.Completion.coeRingHom :
            WithVal (coefficientValuation k p) →+* CoefficientField k p) p).symm]
  rw [Valued.valuedCompletion_apply]
  change coefficientValuation k p (p : CoefficientFractionField k p) = _
  rw [show (p : CoefficientFractionField k p) =
      algebraMap (CoefficientRing k p) (CoefficientFractionField k p) p by simp,
    coefficientValuation_p]
