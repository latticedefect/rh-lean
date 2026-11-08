import OuterKernel

/-! The full field-unit equations for the five-coordinate boundary multiplier.
The product is computed with the original field table and field conjugation.
Every label may vanish; no parametrization or positivity hypothesis is used. -/
namespace DesertOctavian.V153
open V138

variable {R : Type*} [CommRing R]

/-- The full support allowed by the identity boundary kernel. -/
def boundaryMultiplier (x u z w y : R) : Fin 8 → R := ![x,u,z,w,0,0,y,0]

/-- All eight coordinates of the product with actual field conjugation. -/
theorem boundaryMultiplier_field_product (x u z w y : R) :
    fieldMul (boundaryMultiplier x u z w y)
      (fieldConj (boundaryMultiplier x u z w y)) =
      ![x^2+2*u^2+3*z^2+6*w^2+3*y^2,
        2*(x*u+3*z*w),2*(x*z+2*u*w),2*(x*w+u*z),0,0,0,0] := by
  funext i
  fin_cases i <;> simp [boundaryMultiplier, fieldMul, fieldConj] <;> ring

/-- An arbitrary full-eight vector with the three forced zero coordinates. -/
theorem boundaryMultiplier_eq_of_support (a : Fin 8 → R)
    (h4 : a 4=0) (h5 : a 5=0) (h7 : a 7=0) :
    a=boundaryMultiplier (a 0) (a 1) (a 2) (a 3) (a 6) := by
  funext i
  fin_cases i <;> simp [boundaryMultiplier, h4, h5, h7]

section Field
variable {K : Type*} [Field K] [CharZero K]

/-- Full FieldUnit is exactly the norm equation and all three cross equations. -/
theorem boundaryMultiplier_fieldUnit_iff (x u z w y : K) :
    FieldUnit (boundaryMultiplier x u z w y) ↔
      x^2+2*u^2+3*z^2+6*w^2+3*y^2=1 ∧
      x*u+3*z*w=0 ∧ x*z+2*u*w=0 ∧ x*w+u*z=0 := by
  unfold FieldUnit
  rw [boundaryMultiplier_field_product]
  constructor
  · intro hh
    have h0 := congrFun hh 0
    have h1 := congrFun hh 1
    have h2 := congrFun hh 2
    have h3 := congrFun hh 3
    simp only [Matrix.cons_val_zero, Matrix.cons_val] at h0 h1 h2 h3
    exact ⟨h0,
      (mul_eq_zero.mp h1).resolve_left (by norm_num),
      (mul_eq_zero.mp h2).resolve_left (by norm_num),
      (mul_eq_zero.mp h3).resolve_left (by norm_num)⟩
  · rintro ⟨h0,h1,h2,h3⟩
    rw [h0,h1,h2,h3,mul_zero]

/-- The complete unit equations directly in the coordinates of arbitrary a. -/
theorem boundary_fieldUnit_iff_of_support (a : Fin 8 → K)
    (h4 : a 4=0) (h5 : a 5=0) (h7 : a 7=0) :
    FieldUnit a ↔
      a 0^2+2*a 1^2+3*a 2^2+6*a 3^2+3*a 6^2=1 ∧
      a 0*a 1+3*a 2*a 3=0 ∧
      a 0*a 2+2*a 1*a 3=0 ∧ a 0*a 3+a 1*a 2=0 := by
  have hu := boundaryMultiplier_fieldUnit_iff (a 0) (a 1) (a 2) (a 3) (a 6)
  rw [← boundaryMultiplier_eq_of_support a h4 h5 h7] at hu
  exact hu

end Field
end DesertOctavian.V153
