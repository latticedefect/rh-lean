import GaloisTransport
import GenericReturn

namespace DesertOctavian.V142
open V134 V135 V137 V138 V141

/-- Field clock rotation commutes with the rational-to-real embedding. -/
theorem clockField_ratCast (a : Fin 8 → ℚ) :
    genericRatCast (clockField a) = clockField (genericRatCast a) := by
  funext n
  fin_cases n <;> simp [genericRatCast,clockField,fieldMul,h]

/-- Every ordered real pair is retained literally, including original paired
lattice membership. No generic nonzero-coordinate restriction is needed. -/
theorem tau_lattice_return_transport (s u t w : ℝ) (a i j : VecR)
    (hbal : s^2+t^2=2*(u^2+w^2)) :
    ((∀ v, (normSq i)⁻¹ • star j (star i v)=tauOperator (quaternion s u t w) a v) ∧
      InOriginalLattice i ∧ InOriginalLattice j) ↔
    ((∀ v, (normSq i)⁻¹ • star j (star i v)=
      normalizedConjugateOperator (quaternion (-t) u s w) (clockField a) v) ∧
      InOriginalLattice i ∧ InOriginalLattice j) := by
  simp only [tauOperator_transport s u t w a _ hbal]

/-- Any attained positive minimum transports with exactly the same norm. -/
theorem tau_return_minimum_transport (s u t w : ℝ) (a : VecR) (M : ℝ)
    (hbal : s^2+t^2=2*(u^2+w^2)) :
    V139.IsReturnMinimum (tauOperator (quaternion s u t w) a) M ↔
      V139.IsReturnMinimum
        (normalizedConjugateOperator (quaternion (-t) u s w) (clockField a)) M := by
  have hop : tauOperator (quaternion s u t w) a =
      normalizedConjugateOperator (quaternion (-t) u s w) (clockField a) := by
    funext v
    exact tauOperator_transport s u t w a v hbal
  rw [hop]

/-- Full rational generic return for the remaining noncircular Galois branch.
The operator transport keeps every real ordered pair literally unchanged.
The square mesh, signed labels, dual norm form and attained minimum are derived
from actual scalar-symmetry and field-unit hypotheses, not assumed. -/
theorem tau_generic_actual_return_law (s u t w : ℚ) (a : Fin 8 → ℚ)
    (hbal : s^2+t^2=2*(u^2+w^2)) (hs : s≠0) (ht : t≠0)
    (hscalar : ScalarSymmetric (tauOperator (quaternion s u t w) a))
    (hunit : FieldUnit a) :
    ∃ x y g : ℚ, g≠0 ∧ clockField a=fullMultiplier u w x y ∧
    ∃ S B C D : ℤ,
      -t=g*S ∧ s=g*B ∧ 3*(u^2+w^2)*y=g*C ∧ (u^2+w^2)*(2*x+y)=g*D ∧
      (∃ p q r v : ℤ, p*(2*S)+q*B+r*C+v*(2*D)=1) ∧
      S^2+B^2=(C-D)^2+2*D^2 ∧ 0<S^2+B^2 ∧
      (∀ i j : VecR, i≠0 →
        (((∀ v, (normSq i)⁻¹ • star j (star i v)=tauOperator
          (genericRatCast (quaternion s u t w)) (genericRatCast a) v) ∧
          InOriginalLattice i ∧ InOriginalLattice j) ↔
          ∃ m n : ℤ, i=genericMeshInput (-t) u s w x y g m n ∧
            j=genericMeshOutput (-t) u s w x y g m n)) ∧
      (∀ m n : ℤ,
        normSq (genericMeshInput (-t) u s w x y g m n)=
          (S^2+B^2:ℤ)*((m:ℝ)^2+(n:ℝ)^2) ∧
        normSq (genericMeshOutput (-t) u s w x y g m n)=
          (S^2+B^2:ℤ)*((m:ℝ)^2+(n:ℝ)^2)) ∧
      V139.IsReturnMinimum
        (tauOperator (genericRatCast (quaternion s u t w)) (genericRatCast a))
        (S^2+B^2:ℤ) := by
  have hbal' : (-t)^2+s^2=2*(u^2+w^2) := by nlinarith [hbal]
  have htransport : tauOperator (quaternion s u t w) a =
      normalizedConjugateOperator (quaternion (-t) u s w) (clockField a) := by
    funext v
    exact tauOperator_transport s u t w a v hbal
  have hscalar' : ScalarSymmetric
      (normalizedConjugateOperator (quaternion (-t) u s w) (clockField a)) := by
    rw [← htransport]
    exact hscalar
  have hunit' : FieldUnit (clockField a) := (fieldUnit_clockField_iff a).mpr hunit
  have hop : tauOperator (genericRatCast (quaternion s u t w)) (genericRatCast a) =
      normalizedConjugateOperator (genericRatCast (quaternion (-t) u s w))
        (genericRatCast (clockField a)) := by
    rw [generic_cast_quaternion,generic_cast_quaternion,clockField_ratCast]
    have hbr : (s:ℝ)^2+(t:ℝ)^2=2*((u:ℝ)^2+(w:ℝ)^2) := by exact_mod_cast hbal
    simp only [Rat.cast_neg]
    funext v
    exact tauOperator_transport (s:ℝ) (u:ℝ) (t:ℝ) (w:ℝ) (genericRatCast a) v hbr
  simpa only [hop,Rat.cast_neg] using
    generic_actual_return_law (-t) u s w (clockField a) hbal' (neg_ne_zero.mpr ht) hs hscalar' hunit'

end DesertOctavian.V142
