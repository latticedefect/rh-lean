import PureOuter
import BoundaryAdmission

namespace DesertOctavian.V155
open V133 V134 V138

/-- Exhaustive coordinate law; the guards keep the three cases disjoint. -/
def HyperplaneKernel {R : Type*} [CommRing R] (b a : Fin 8 → R) : Prop :=
  (b 0=0 ∧ PureSupport a) ∨
  (b 0≠0 ∧ b 2=0 ∧ V154.ZeroProducts b a) ∨
  (b 0≠0 ∧ b 2≠0 ∧ V153.BoundaryConstraints b a)

/-- One full field-unit equation system, valid across every identity case. -/
def HyperplaneUnitEquations {R : Type*} [CommRing R] (a : Fin 8 → R) : Prop :=
  normSq a=1 ∧
  a 0*a 1+3*a 2*a 3+3*a 6*a 7=0 ∧
  a 0*a 2+2*a 1*a 3+a 4*a 6=0 ∧
  a 0*a 3+a 1*a 2+a 5*a 6=0

section Field
variable {K : Type*} [Field K] [CharZero K]

/-- Complete identity admission on the whole hyperplane; no b0 or b2 premise. -/
theorem actual_hyperplane_scalar_iff (b a : Fin 8 → K)
    (h4 : b 4=0) (hq : normSq b≠0) :
    ScalarSymmetric (V151.admissionOperator b a true true true) ↔ HyperplaneKernel b a := by
  constructor
  · intro hs
    by_cases h0 : b 0=0
    · exact Or.inl ⟨h0,(actual_pure_scalar_iff b a h0 h4 hq).mp hs⟩
    · by_cases h2 : b 2=0
      · exact Or.inr (Or.inl ⟨h0,h2,(V154.actual_zero_scalar_iff b a h2 h4 h0 hq).mp hs⟩)
      · exact Or.inr (Or.inr ⟨h0,h2,(V153.actual_boundary_scalar_iff b a h4 h0 h2 hq).mp hs⟩)
  · rintro (⟨h0,ha⟩ | ⟨h0,h2,ha⟩ | ⟨h0,h2,ha⟩)
    · exact (actual_pure_scalar_iff b a h0 h4 hq).mpr ha
    · exact (V154.actual_zero_scalar_iff b a h2 h4 h0 hq).mpr ha
    · exact (V153.actual_boundary_scalar_iff b a h4 h0 h2 hq).mpr ha

omit [CharZero K] in
/-- These three discarded cross terms vanish in every case, not by averaging. -/
theorem hyperplane_cross (b a : Fin 8 → K)
    (h4 : b 4=0) (hq : normSq b≠0) (ha : HyperplaneKernel b a) :
    a 4*a 5=0 ∧ a 5*a 7=0 ∧ a 4*a 7=0 := by
  rcases ha with ⟨_,ha⟩ | ⟨_,h2,ha⟩ | ⟨_,_,ha⟩
  · rcases ha with ⟨_,_,ha4,ha5⟩
    simp [ha4,ha5]
  · rcases V154.products_cross b a h2 h4 hq ha with
      ⟨_,_,_,h74,_,_,_,h75,_,_,_,h45⟩
    exact ⟨h45,by simpa [mul_comm] using h75,by simpa [mul_comm] using h74⟩
  · simp [ha.1,ha.2.1]

end Field

/-- Original modulus readers with exactly the universally vanishing terms removed. -/
theorem hyperplane_moduli {R : Type*} [CommRing R] (a : Fin 8 → R)
    (hc : a 4*a 5=0 ∧ a 5*a 7=0 ∧ a 4*a 7=0) :
    cm2 a=2*(a 0*a 1+3*a 2*a 3+3*a 6*a 7) ∧
    cm3 a=2*(a 0*a 2+2*a 1*a 3+a 4*a 6) ∧
    cm6 a=2*(a 0*a 3+a 1*a 2+a 5*a 6) := by
  rcases hc with ⟨h45,h57,h47⟩
  refine ⟨?_,?_,?_⟩
  · unfold cm2
    linear_combination 2*h45
  · unfold cm3
    linear_combination 4*h57
  · unfold cm6
    linear_combination 2*h47

section CharacteristicZero
variable {K : Type*} [Field K] [CharZero K]

/-- Full eight-coordinate FieldUnit on the complete hyperplane kernel. -/
theorem hyperplane_fieldUnit_iff (b a : Fin 8 → K)
    (h4 : b 4=0) (hq : normSq b≠0) (ha : HyperplaneKernel b a) :
    FieldUnit a ↔ HyperplaneUnitEquations a := by
  rcases hyperplane_moduli a (hyperplane_cross b a h4 hq ha) with ⟨hc2,hc3,hc6⟩
  rw [V154.fieldUnit_iff_modulus,hc2,hc3,hc6]
  unfold HyperplaneUnitEquations
  have htwo : (2:K)≠0 := by norm_num
  simp only [mul_eq_zero,htwo,false_or]

/-- Complete admission and full field unit, with arbitrary eight-coordinate multiplier. -/
theorem actual_hyperplane_fieldUnit_iff (b a : Fin 8 → K)
    (h4 : b 4=0) (hq : normSq b≠0) :
    (ScalarSymmetric (V151.admissionOperator b a true true true) ∧ FieldUnit a) ↔
      HyperplaneKernel b a ∧ HyperplaneUnitEquations a := by
  rw [actual_hyperplane_scalar_iff b a h4 hq]
  constructor
  · rintro ⟨hk,hu⟩
    exact ⟨hk,(hyperplane_fieldUnit_iff b a h4 hq hk).mp hu⟩
  · rintro ⟨hk,hu⟩
    exact ⟨hk,(hyperplane_fieldUnit_iff b a h4 hq hk).mpr hu⟩

/-- A single exact scalar formula across the whole hyperplane, including both zero faces. -/
theorem actual_hyperplane_symmetric_formula (b a v z : Fin 8 → K)
    (h4 : b 4=0) (hq : normSq b≠0) (ha : HyperplaneKernel b a) :
    weightedInner (V151.admissionOperator b a true true true v) z+
      weightedInner v (V151.admissionOperator b a true true true z)=
      (12*a 6*b 0*b 2/normSq b)*weightedInner v z := by
  rcases ha with ⟨h0,ha⟩ | ⟨_,h2,ha⟩ | ⟨_,_,ha⟩
  · simpa only [h0,mul_zero,zero_mul,zero_div] using
      actual_pure_symmetric_formula b a v z h0 h4 hq ha
  · simpa only [h2,mul_zero,zero_mul,zero_div] using
      V154.actual_zero_symmetric_formula b a v z h2 h4 hq ha
  · exact V153.actual_boundary_symmetric_formula b a v z h4 ha

/-- The scalar is forced by the actual bilinear identity; no choice of scalar is hidden. -/
theorem actual_hyperplane_scalar_value (b a : Fin 8 → K) (c : K)
    (h4 : b 4=0) (hq : normSq b≠0)
    (hc : ∀ v z, weightedInner (V151.admissionOperator b a true true true v) z+
      weightedInner v (V151.admissionOperator b a true true true z)=c*weightedInner v z) :
    c=12*a 6*b 0*b 2/normSq b := by
  have hk := (actual_hyperplane_scalar_iff b a h4 hq).mp ⟨c,hc⟩
  have hformula := actual_hyperplane_symmetric_formula b a (coordinateBasis 0) (coordinateBasis 0) h4 hq hk
  rw [hc] at hformula
  simpa [weightedInner,coordinateBasis] using hformula

end CharacteristicZero
end DesertOctavian.V155
