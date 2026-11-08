import NegativeCore

namespace DesertOctavian.V146
open V134 V138 V133
variable {R : Type*} [CommRing R]

/-- Full field-conjugate product, retaining its seven nonscalar coordinates. -/
def ScalarFieldProduct (r : R) (a : Fin 8 → R) : Prop :=
  fieldMul a (fieldConj a) = ![r,0,0,0,0,0,0,0]

theorem alpha_coordinates (d k : Bool) (u w : R) (a : Fin 8 → R) :
    alphaCoordinates d k u w a =
      ![-2*u*a 1+2*galoisSign k*w*a 5,-u*a 0+galoisSign k*w*a 4,
        -2*u*a 3+2*galoisSign k*w*a 7,-u*a 2+galoisSign k*w*a 6,
        -2*u*a 5-2*galoisSign k*w*a 1,-u*a 4-galoisSign k*w*a 0,
        -2*u*a 7-2*galoisSign k*w*a 3,-u*a 6-galoisSign k*w*a 2] := by
  funext n
  cases k <;> fin_cases n <;> simp [alphaCoordinates,galoisMap,quaternion,fieldMul,galoisSign] <;> ring

private theorem alpha_product_0 (d k : Bool) (u w : R) (a : Fin 8 → R) :
    fieldMul (alphaCoordinates d k u w a) (fieldConj (alphaCoordinates d k u w a)) 0 =
      (2*(u^2+w^2)) * fieldMul a (fieldConj a) 0 := by
  cases k <;> simp only [alpha_coordinates,fieldMul,fieldConj,galoisSign,
    Bool.false_eq_true,ite_false,ite_true,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val,Fin.isValue] <;> ring

private theorem alpha_product_1 (d k : Bool) (u w : R) (a : Fin 8 → R) :
    fieldMul (alphaCoordinates d k u w a) (fieldConj (alphaCoordinates d k u w a)) 1 =
      (2*(u^2+w^2)) * fieldMul a (fieldConj a) 1 := by
  cases k <;> simp only [alpha_coordinates,fieldMul,fieldConj,galoisSign,
    Bool.false_eq_true,ite_false,ite_true,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val,Fin.isValue] <;> ring

private theorem alpha_product_2 (d k : Bool) (u w : R) (a : Fin 8 → R) :
    fieldMul (alphaCoordinates d k u w a) (fieldConj (alphaCoordinates d k u w a)) 2 =
      (2*(u^2+w^2)) * fieldMul a (fieldConj a) 2 := by
  cases k <;> simp only [alpha_coordinates,fieldMul,fieldConj,galoisSign,
    Bool.false_eq_true,ite_false,ite_true,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val,Fin.isValue] <;> ring

private theorem alpha_product_3 (d k : Bool) (u w : R) (a : Fin 8 → R) :
    fieldMul (alphaCoordinates d k u w a) (fieldConj (alphaCoordinates d k u w a)) 3 =
      (2*(u^2+w^2)) * fieldMul a (fieldConj a) 3 := by
  cases k <;> simp only [alpha_coordinates,fieldMul,fieldConj,galoisSign,
    Bool.false_eq_true,ite_false,ite_true,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val,Fin.isValue] <;> ring

private theorem alpha_product_4 (d k : Bool) (u w : R) (a : Fin 8 → R) :
    fieldMul (alphaCoordinates d k u w a) (fieldConj (alphaCoordinates d k u w a)) 4 =
      (2*(u^2+w^2)) * fieldMul a (fieldConj a) 4 := by
  cases k <;> simp only [alpha_coordinates,fieldMul,fieldConj,galoisSign,
    Bool.false_eq_true,ite_false,ite_true,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val,Fin.isValue] <;> ring

private theorem alpha_product_5 (d k : Bool) (u w : R) (a : Fin 8 → R) :
    fieldMul (alphaCoordinates d k u w a) (fieldConj (alphaCoordinates d k u w a)) 5 =
      (2*(u^2+w^2)) * fieldMul a (fieldConj a) 5 := by
  cases k <;> simp only [alpha_coordinates,fieldMul,fieldConj,galoisSign,
    Bool.false_eq_true,ite_false,ite_true,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val,Fin.isValue] <;> ring

private theorem alpha_product_6 (d k : Bool) (u w : R) (a : Fin 8 → R) :
    fieldMul (alphaCoordinates d k u w a) (fieldConj (alphaCoordinates d k u w a)) 6 =
      (2*(u^2+w^2)) * fieldMul a (fieldConj a) 6 := by
  cases k <;> simp only [alpha_coordinates,fieldMul,fieldConj,galoisSign,
    Bool.false_eq_true,ite_false,ite_true,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val,Fin.isValue] <;> ring

private theorem alpha_product_7 (d k : Bool) (u w : R) (a : Fin 8 → R) :
    fieldMul (alphaCoordinates d k u w a) (fieldConj (alphaCoordinates d k u w a)) 7 =
      (2*(u^2+w^2)) * fieldMul a (fieldConj a) 7 := by
  cases k <;> simp only [alpha_coordinates,fieldMul,fieldConj,galoisSign,
    Bool.false_eq_true,ite_false,ite_true,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val,Fin.isValue] <;> ring

/-- Universal field-norm scaling, independent of balance and all individual zero coordinates. -/
theorem alpha_field_product (d k : Bool) (u w : R) (a : Fin 8 → R) :
    fieldMul (alphaCoordinates d k u w a) (fieldConj (alphaCoordinates d k u w a)) =
      (2*(u^2+w^2)) • fieldMul a (fieldConj a) := by
  funext n
  fin_cases n
  · exact alpha_product_0 d k u w a
  · exact alpha_product_1 d k u w a
  · exact alpha_product_2 d k u w a
  · exact alpha_product_3 d k u w a
  · exact alpha_product_4 d k u w a
  · exact alpha_product_5 d k u w a
  · exact alpha_product_6 d k u w a
  · exact alpha_product_7 d k u w a

private theorem alphaCoordinates_smul (d k : Bool) (u w r : R) (a : Fin 8 → R) :
    alphaCoordinates d k u w (r • a) = r • alphaCoordinates d k u w a := by
  funext n
  cases k <;> fin_cases n <;> simp [alpha_coordinates,galoisSign] <;> ring

/-- Inverse numerator, with no division by u or w. -/
theorem alpha_inverse_numerator (d k : Bool) (u w : R) (a : Fin 8 → R) :
    fieldMul (alphaCoordinates d k u w a)
      (fieldConj (galoisMap false d k (quaternion 0 u 0 w))) = (2*(u^2+w^2)) • a := by
  funext n
  cases k <;> fin_cases n <;>
    simp [alpha_coordinates,fieldMul,fieldConj,galoisMap,galoisSign,quaternion] <;> ring

/-- Opposite inverse numerator; the alpha change is surjective as well as injective. -/
theorem alpha_inverse_numerator_left (d k : Bool) (u w : R) (a : Fin 8 → R) :
    alphaCoordinates d k u w
      (fieldMul a (fieldConj (galoisMap false d k (quaternion 0 u 0 w)))) =
      (2*(u^2+w^2)) • a := by
  funext n
  cases k <;> fin_cases n <;>
    simp [alpha_coordinates,fieldMul,fieldConj,galoisMap,galoisSign,quaternion] <;> ring

def negativeInterior (d : Bool) (x y z : R) : Fin 8 → R :=
  if d then ![0,0,x,y,z,0,0,0] else ![z,0,0,0,0,0,x,y]

def negativeW (x y z c : R) : Fin 8 → R := ![0,0,x,y,0,0,z,c]

def negativeB4 (d : Bool) (x y z c : R) : Fin 8 → R :=
  if d then ![0,0,x,y,z,c,0,0] else ![z,c,0,0,0,0,x,y]

def negativeB5 (d : Bool) (p r x y z : R) : Fin 8 → R :=
  if d then ![p,r,x,y,z,0,0,0] else ![z,0,0,0,p,r,x,y]

theorem negativeInterior_product (d : Bool) (x y z : R) :
    fieldMul (negativeInterior d x y z) (fieldConj (negativeInterior d x y z)) =
      ![z^2+3*x^2+6*y^2,6*x*y,0,0,0,0,0,0] := by
  funext n
  cases d <;> fin_cases n <;> simp [negativeInterior,fieldMul,fieldConj] <;> ring

theorem negativeW_product (x y z c : R) :
    fieldMul (negativeW x y z c) (fieldConj (negativeW x y z c)) =
      ![3*(x^2+z^2)+6*(y^2+c^2),6*(x*y+z*c),0,0,0,0,0,0] := by
  funext n
  fin_cases n <;> simp [negativeW,fieldMul,fieldConj] <;> ring

theorem negativeB4_product (d : Bool) (x y z c : R) :
    fieldMul (negativeB4 d x y z c) (fieldConj (negativeB4 d x y z c)) =
      ![z^2+2*c^2+3*x^2+6*y^2,2*(z*c+3*x*y),0,0,0,0,0,0] := by
  funext n
  cases d <;> fin_cases n <;> simp [negativeB4,fieldMul,fieldConj] <;> ring

private theorem negativeB5_product_true (p r x y z : R) :
    fieldMul (negativeB5 true p r x y z) (fieldConj (negativeB5 true p r x y z)) =
      ![p^2+2*r^2+3*x^2+6*y^2+z^2,2*(p*r+3*x*y),
        2*(p*x+2*r*y),2*(p*y+r*x),0,0,0,0] := by
  funext n
  fin_cases n <;> simp [negativeB5,fieldMul,fieldConj] <;> ring

private theorem negativeB5_product_false (p r x y z : R) :
    fieldMul (negativeB5 false p r x y z) (fieldConj (negativeB5 false p r x y z)) =
      ![p^2+2*r^2+3*x^2+6*y^2+z^2,2*(p*r+3*x*y),
        2*(p*x+2*r*y),2*(p*y+r*x),0,0,0,0] := by
  funext n
  fin_cases n <;> simp [negativeB5,fieldMul,fieldConj] <;> ring

theorem negativeB5_product (d : Bool) (p r x y z : R) :
    fieldMul (negativeB5 d p r x y z) (fieldConj (negativeB5 d p r x y z)) =
      ![p^2+2*r^2+3*x^2+6*y^2+z^2,2*(p*r+3*x*y),
        2*(p*x+2*r*y),2*(p*y+r*x),0,0,0,0] := by
  cases d
  · exact negativeB5_product_false p r x y z
  · exact negativeB5_product_true p r x y z

section Field
variable {K : Type*} [Field K] [CharZero K]

/-- Bijection on every nonzero-U fiber; all signs and individual zero coordinates remain. -/
theorem alphaInverse_alphaCoordinates (d k : Bool) (u w : K) (a : Fin 8 → K)
    (hU : u^2+w^2 ≠ 0) : alphaInverse d k u w (alphaCoordinates d k u w a) = a := by
  have h : (2:K)*(u^2+w^2) ≠ 0 := mul_ne_zero (by norm_num) hU
  unfold alphaInverse
  rw [alpha_inverse_numerator,smul_smul,inv_mul_cancel₀ h,one_smul]

theorem alphaCoordinates_alphaInverse (d k : Bool) (u w : K) (a : Fin 8 → K)
    (hU : u^2+w^2 ≠ 0) : alphaCoordinates d k u w (alphaInverse d k u w a) = a := by
  have h : (2:K)*(u^2+w^2) ≠ 0 := mul_ne_zero (by norm_num) hU
  unfold alphaInverse
  rw [alphaCoordinates_smul]
  rw [alpha_inverse_numerator_left,smul_smul,inv_mul_cancel₀ h,one_smul]

/-- The whole field-unit equation is equivalent to the scaled equation, not just its scalar part. -/
theorem fieldUnit_iff_alpha (d k : Bool) (u w : K) (a : Fin 8 → K)
    (hU : u^2+w^2 ≠ 0) :
    FieldUnit a ↔ ScalarFieldProduct (2*(u^2+w^2)) (alphaCoordinates d k u w a) := by
  have hn : (2:K)*(u^2+w^2) ≠ 0 := mul_ne_zero (by norm_num) hU
  unfold FieldUnit ScalarFieldProduct
  rw [alpha_field_product]
  constructor
  · intro ha
    rw [ha]
    funext n
    fin_cases n <;> simp
  · intro ha
    funext n
    have hi := congrFun ha n
    fin_cases n <;> simp only [Pi.smul_apply,smul_eq_mul,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val,Fin.reduceFinMk,Fin.isValue] at hi ⊢
    · exact (mul_eq_left₀ hn).mp hi
    all_goals exact (mul_eq_zero.mp hi).resolve_left hn

theorem scalarFieldProduct_inverse_iff (d k : Bool) (u w : K) (a : Fin 8 → K)
    (hU : u^2+w^2 ≠ 0) :
    FieldUnit (alphaInverse d k u w a) ↔ ScalarFieldProduct (2*(u^2+w^2)) a := by
  rw [fieldUnit_iff_alpha d k u w _ hU,alphaCoordinates_alphaInverse d k u w a hU]

theorem negativeInterior_unit_iff (d : Bool) (U x y z : K) :
    ScalarFieldProduct (2*U) (negativeInterior d x y z) ↔
      z^2+3*x^2+6*y^2=2*U ∧ x*y=0 := by
  unfold ScalarFieldProduct
  rw [negativeInterior_product]
  constructor
  · intro hh
    have h0 := congrFun hh 0
    have h1 := congrFun hh 1
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one] at h0 h1
    exact ⟨h0,by linear_combination (1/6:K)*h1⟩
  · rintro ⟨hn,hxy⟩
    rw [hn,show 6*x*y=0 by linear_combination 6*hxy]

/-- Rational/field admission is exactly the union of two binary norm forms. -/
theorem negativeInterior_admission_iff (d : Bool) (U : K) :
    (∃ x y z : K, ScalarFieldProduct (2*U) (negativeInterior d x y z)) ↔
      (∃ z x : K, 2*U=z^2+3*x^2) ∨ (∃ z y : K, 2*U=z^2+6*y^2) := by
  constructor
  · rintro ⟨x,y,z,ha⟩
    obtain ⟨hn,hxy⟩ := (negativeInterior_unit_iff d U x y z).mp ha
    rcases mul_eq_zero.mp hxy with hx | hy
    · exact Or.inr ⟨z,y,by rw [hx] at hn; simpa using hn.symm⟩
    · exact Or.inl ⟨z,x,by rw [hy] at hn; simpa using hn.symm⟩
  · rintro (⟨z,x,h⟩ | ⟨z,y,h⟩)
    · exact ⟨x,0,z,(negativeInterior_unit_iff d U x 0 z).mpr ⟨by simpa using h.symm,by simp⟩⟩
    · exact ⟨0,y,z,(negativeInterior_unit_iff d U 0 y z).mpr ⟨by simpa using h.symm,by simp⟩⟩

end Field
end DesertOctavian.V146
