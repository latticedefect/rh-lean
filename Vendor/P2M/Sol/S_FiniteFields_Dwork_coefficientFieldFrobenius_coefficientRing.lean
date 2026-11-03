import Mathlib
import Vendor.P2M.Definitions.Def_FiniteFields_Dwork_Foundations
import P2M.Util -- rule WRAP: p2m_open

namespace P2MW.S_FiniteFields_Dwork_coefficientFieldFrobenius_coefficientRing -- rule WRAP: raw platform solution laid under its own namespace (vendor_p2m.py)
open scoped WithZero
open FiniteFields.Dwork
variable (k : Type*) (p : ℕ) [Fact p.Prime] [Field k] [CharP k p] [Finite k]
theorem solution (x : CoefficientRing k p) :
    coefficientFieldFrobenius k p (coefficientRingAlgebraMap k p x) =
      coefficientRingAlgebraMap k p (frobeniusLiftEquiv k p x) := by
  change coefficientFieldFrobenius k p
      (((WithVal.equiv (coefficientValuation k p)).symm
          (algebraMap (CoefficientRing k p) (CoefficientFractionField k p) x) :
        WithVal (coefficientValuation k p)) : CoefficientField k p) = _
  rw [coefficientFieldFrobenius_coe]
  change UniformSpace.Completion.coeRingHom
      ((WithVal.equiv (coefficientValuation k p)).symm
        (WittVector.FractionRing.frobenius p k
          (algebraMap (CoefficientRing k p) (CoefficientFractionField k p) x))) = _
  have hf : WittVector.FractionRing.frobenius p k
        (algebraMap (CoefficientRing k p) (CoefficientFractionField k p) x) =
      algebraMap (CoefficientRing k p) (CoefficientFractionField k p)
        (frobeniusLiftEquiv k p x) :=
    IsFractionRing.ringEquivOfRingEquiv_algebraMap
      (K := CoefficientFractionField k p) (L := CoefficientFractionField k p)
      (frobeniusLiftEquiv k p) x
  rw [hf]
  rfl
