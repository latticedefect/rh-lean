import BoundaryIdentity
import BoundaryUnits

namespace DesertOctavian.V153
open V133 V134 V138

section Field
variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
private theorem scalar_smul_iff (r : K) (hr : r≠0)
    (T : (Fin 8 → K) → (Fin 8 → K)) :
    ScalarSymmetric (fun v => r • T v) ↔ ScalarSymmetric T := by
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨c/r,?_⟩
    intro v z
    have hh := hc v z
    rw [weightedInner_smul_left, weightedInner_smul_right, ← mul_add] at hh
    apply mul_left_cancel₀ hr
    rw [hh]
    field_simp
  · rintro ⟨c,hc⟩
    refine ⟨r*c,?_⟩
    intro v z
    rw [weightedInner_smul_left, weightedInner_smul_right, ← mul_add, hc]
    ring

/-- Complete identity-branch admission on this boundary, including every zero intersection. -/
theorem actual_boundary_scalar_iff (b a : Fin 8 → K)
    (hb : b 4=0) (h0 : b 0≠0) (h2 : b 2≠0) (hq : normSq b≠0) :
    ScalarSymmetric (V151.admissionOperator b a true true true) ↔
      BoundaryConstraints b a := by
  have hop : V151.admissionOperator b a true true true =
      fun v => (normSq b)⁻¹ • V152.rawIdentityOperator b a v :=
    funext (V152.admissionOperator_identity b a)
  rw [hop, scalar_smul_iff _ (inv_ne_zero hq), raw_boundary_scalar_iff b a hb h0 h2]

omit [CharZero K] in
/-- The exact actual scalar; the full boundary constraints are retained. -/
theorem actual_boundary_symmetric_formula (b a v z : Fin 8 → K)
    (hb : b 4=0) (ha : BoundaryConstraints b a) :
    weightedInner (V151.admissionOperator b a true true true v) z +
      weightedInner v (V151.admissionOperator b a true true true z) =
      (12*a 6*b 0*b 2/normSq b)*weightedInner v z := by
  rw [V152.admissionOperator_identity, V152.admissionOperator_identity,
    weightedInner_smul_left, weightedInner_smul_right, ← mul_add,
    raw_boundary_symmetric_formula b a v z hb ha]
  simp only [div_eq_mul_inv]
  ring

/-- Full field-unit admission is exactly the kernel plus all four field equations. -/
theorem actual_boundary_fieldUnit_iff (b a : Fin 8 → K)
    (hb : b 4=0) (h0 : b 0≠0) (h2 : b 2≠0) (hq : normSq b≠0) :
    (ScalarSymmetric (V151.admissionOperator b a true true true) ∧ FieldUnit a) ↔
      BoundaryConstraints b a ∧
      (a 0)^2+2*(a 1)^2+3*(a 2)^2+6*(a 3)^2+3*(a 6)^2=1 ∧
      a 0*a 1+3*a 2*a 3=0 ∧ a 0*a 2+2*a 1*a 3=0 ∧ a 0*a 3+a 1*a 2=0 := by
  rw [actual_boundary_scalar_iff b a hb h0 h2 hq]
  constructor
  · rintro ⟨ha,hu⟩
    exact ⟨ha,(boundary_fieldUnit_iff_of_support a ha.1 ha.2.1 ha.2.2.1).mp hu⟩
  · rintro ⟨ha,hu⟩
    exact ⟨ha,(boundary_fieldUnit_iff_of_support a ha.1 ha.2.1 ha.2.2.1).mpr hu⟩

end Field

/-- A rational outer on radialImbalance=0 with nonzero transverse sum. -/
def boundaryWitnessOuter : VecQ := ![3,0,1,1,0,0,0,0]

/-- A field unit with a nonzero e3 coordinate, beyond the generic span{e0,e6}. -/
def boundaryWitnessUnit : VecQ := ![0,0,0,1/3,0,0,1/3,0]

private theorem boundaryWitness_values :
    boundaryWitnessOuter 0=3 ∧ boundaryWitnessOuter 1=0 ∧ boundaryWitnessOuter 2=1 ∧
    boundaryWitnessOuter 3=1 ∧ boundaryWitnessOuter 4=0 ∧ boundaryWitnessOuter 5=0 ∧
    boundaryWitnessOuter 6=0 ∧ boundaryWitnessOuter 7=0 ∧
    boundaryWitnessUnit 0=0 ∧ boundaryWitnessUnit 1=0 ∧ boundaryWitnessUnit 2=0 ∧
    boundaryWitnessUnit 3=1/3 ∧ boundaryWitnessUnit 4=0 ∧ boundaryWitnessUnit 5=0 ∧
    boundaryWitnessUnit 6=1/3 ∧ boundaryWitnessUnit 7=0 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem boundaryWitness_geometry :
    normSq boundaryWitnessOuter=18 ∧ radialImbalance boundaryWitnessOuter=0 ∧
      V152.transverseSum boundaryWitnessOuter=1 := by
  rcases boundaryWitness_values with ⟨h0,h1,h2,h3,h4,h5,h6,h7,_⟩
  norm_num [normSq,radialImbalance,V152.transverseSum,h0,h1,h2,h3,h4,h5,h6,h7]

theorem boundaryWitness_constraints : BoundaryConstraints boundaryWitnessOuter boundaryWitnessUnit := by
  rcases boundaryWitness_values with ⟨h0,h1,h2,h3,h4,h5,h6,h7,a0,a1,a2,a3,a4,a5,a6,a7⟩
  norm_num [BoundaryConstraints,boundaryWitness_geometry.2.1,h1,h3,h5,h6,h7,a1,a2,a3,a4,a5,a7]

theorem boundaryWitness_admission :
    ScalarSymmetric (V151.admissionOperator boundaryWitnessOuter boundaryWitnessUnit true true true) ∧
      FieldUnit boundaryWitnessUnit := by
  have hb : boundaryWitnessOuter 4=0 := rfl
  have h0 : boundaryWitnessOuter 0≠0 := by change (3:ℚ)≠0; norm_num
  have h2 : boundaryWitnessOuter 2≠0 := by change (1:ℚ)≠0; norm_num
  have hq : normSq boundaryWitnessOuter≠0 := by rw [boundaryWitness_geometry.1]; norm_num
  apply (actual_boundary_fieldUnit_iff _ _ hb h0 h2 hq).mpr
  refine ⟨boundaryWitness_constraints,?_⟩
  rcases boundaryWitness_values with ⟨_,_,_,_,_,_,_,_,a0,a1,a2,a3,_,_,a6,_⟩
  norm_num [a0,a1,a2,a3,a6]

theorem boundaryWitness_beyond_generic :
    ¬∃ x y : ℚ, boundaryWitnessUnit=V152.identityMultiplier x y := by
  rintro ⟨x,y,h⟩
  have hh := congrFun h 3
  change (1/3:ℚ)=0 at hh
  norm_num at hh

theorem boundaryWitness_symmetric_scalar (v z : VecQ) :
    weightedInner (V151.admissionOperator boundaryWitnessOuter boundaryWitnessUnit true true true v) z +
      weightedInner v (V151.admissionOperator boundaryWitnessOuter boundaryWitnessUnit true true true z) =
      (2/3:ℚ)*weightedInner v z := by
  have hh := actual_boundary_symmetric_formula boundaryWitnessOuter boundaryWitnessUnit v z rfl
    boundaryWitness_constraints
  have h0 : boundaryWitnessOuter 0=3 := rfl
  have h2 : boundaryWitnessOuter 2=1 := rfl
  have a6 : boundaryWitnessUnit 6=1/3 := rfl
  norm_num only [boundaryWitness_geometry.1,h0,h2,a6] at hh
  exact hh

end DesertOctavian.V153
