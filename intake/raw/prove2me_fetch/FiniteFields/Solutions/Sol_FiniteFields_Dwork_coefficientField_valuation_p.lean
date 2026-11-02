import Mathlib
import Definitions.Def_FiniteFields_Dwork_TraceFormula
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
