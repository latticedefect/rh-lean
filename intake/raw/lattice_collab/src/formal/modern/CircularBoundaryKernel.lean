import CircularKernel
import BoundaryRankOne

namespace DesertOctavian.V144
open V133 V134 V138 V143

variable {R : Type*} [CommRing R]

/-- The entire identity-Galois s=0 surviving coordinate plane. -/
def identityBoundaryS (x y z k : R) : Fin 8 → R := ![x,0,0,z,y,0,0,k]

/-- The entire identity-Galois t=0 surviving coordinate plane. -/
def identityBoundaryT (x y z k : R) : Fin 8 → R := ![x,0,z,0,y,0,k,0]

/-- Literal full field product, retaining the non-scalar coordinate. -/
theorem boundaryS_field_product (x y z k : R) :
    fieldMul (identityBoundaryS x y z k) (fieldConj (identityBoundaryS x y z k)) =
      ![x^2+y^2+6*(z^2+k^2),0,0,2*(x*z+y*k),0,0,0,0] := by
  funext n
  fin_cases n <;> simp [identityBoundaryS,fieldMul,fieldConj] <;> ring

/-- Literal full field product on the second boundary. -/
theorem boundaryT_field_product (x y z k : R) :
    fieldMul (identityBoundaryT x y z k) (fieldConj (identityBoundaryT x y z k)) =
      ![x^2+y^2+3*(z^2+k^2),0,2*(x*z+y*k),0,0,0,0,0] := by
  funext n
  fin_cases n <;> simp [identityBoundaryT,fieldMul,fieldConj] <;> ring

section Field
variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
private theorem pair_zero (u w p q : K) (hU : u^2+w^2 ≠ 0)
    (h1 : u*p-w*q=0) (h2 : w*p+u*q=0) : p=0 ∧ q=0 := by
  constructor
  · apply (mul_eq_zero.mp (show (u^2+w^2)*p=0 by
      linear_combination u*h1+w*h2)).resolve_left hU
  · apply (mul_eq_zero.mp (show (u^2+w^2)*q=0 by
      linear_combination (-w)*h1+u*h2)).resolve_left hU

omit [CharZero K] in
/-- Neither u nor w is divided out; both zero-coordinate cases are included. -/
theorem s_zero_constraints_iff (u t w : K) (a : Fin 8 → K)
    (ht : t ≠ 0) (hU : u^2+w^2 ≠ 0) :
    identityConstraints 0 u t w a ↔
      a = identityBoundaryS (a 0) (a 4) (a 3) (a 7) := by
  constructor
  · intro hf
    have h0 := (mul_eq_zero.mp (hf 0)).resolve_left ht
    have h1 := (mul_eq_zero.mp (hf 1)).resolve_left ht
    have h5 := (mul_eq_zero.mp (hf 5)).resolve_left ht
    have h7 := (mul_eq_zero.mp (hf 7)).resolve_left ht
    obtain ⟨ha2,ha6⟩ := pair_zero u w (a 2) (a 6) hU h0 h1
    obtain ⟨ha1,ha5⟩ := pair_zero u w (a 1) (a 5) hU h5 h7
    funext n
    fin_cases n <;> simp [identityBoundaryS,ha1,ha2,ha5,ha6]
  · intro ha n
    rw [ha]
    fin_cases n <;> simp [identityF,identityBoundaryS]

omit [CharZero K] in
/-- Complete second-boundary elimination, including every zero coordinate. -/
theorem t_zero_constraints_iff (s u w : K) (a : Fin 8 → K)
    (hs : s ≠ 0) (hU : u^2+w^2 ≠ 0) :
    identityConstraints s u 0 w a ↔
      a = identityBoundaryT (a 0) (a 4) (a 2) (a 6) := by
  constructor
  · intro hf
    have h2 := (mul_eq_zero.mp (hf 2)).resolve_left hs
    have h3 := (mul_eq_zero.mp (hf 3)).resolve_left hs
    have h4 := (mul_eq_zero.mp (hf 4)).resolve_left hs
    have h6 := (mul_eq_zero.mp (hf 6)).resolve_left hs
    obtain ⟨ha3,ha7⟩ := pair_zero u w (a 3) (a 7) hU h3 h2
    obtain ⟨ha1,ha5⟩ := pair_zero u w (a 1) (a 5) hU h6 h4
    funext n
    fin_cases n <;> simp [identityBoundaryT,ha1,ha3,ha5,ha7]
  · intro ha n
    rw [ha]
    fin_cases n <;> simp [identityF,identityBoundaryT]

/-- Complete actual normalized identity-Galois s=0 kernel over the same field. -/
theorem identity_s_zero_kernel_iff (u t w : K) (a : Fin 8 → K)
    (hb : t^2=2*(u^2+w^2)) (ht : t ≠ 0) (hU : u^2+w^2 ≠ 0) :
    ScalarSymmetric (identityOperator (quaternion 0 u t w) a) ↔
      a = identityBoundaryS (a 0) (a 4) (a 3) (a 7) := by
  rw [identity_scalar_iff_constraints 0 u t w a (by simpa using hb) hU]
  exact s_zero_constraints_iff u t w a ht hU

/-- Complete actual normalized identity-Galois t=0 kernel over the same field. -/
theorem identity_t_zero_kernel_iff (s u w : K) (a : Fin 8 → K)
    (hb : s^2=2*(u^2+w^2)) (hs : s ≠ 0) (hU : u^2+w^2 ≠ 0) :
    ScalarSymmetric (identityOperator (quaternion s u 0 w) a) ↔
      a = identityBoundaryT (a 0) (a 4) (a 2) (a 6) := by
  rw [identity_scalar_iff_constraints s u 0 w a (by simpa using hb) hU]
  exact t_zero_constraints_iff s u w a hs hU

/-- Necessity and sufficiency of the full eight-coordinate field unit. -/
theorem boundaryS_unit_iff (x y z k : K) :
    FieldUnit (identityBoundaryS x y z k) ↔
      x^2+y^2+6*(z^2+k^2)=1 ∧ x*z+y*k=0 := by
  unfold FieldUnit
  rw [boundaryS_field_product]
  constructor
  · intro hh
    have h0 := congrFun hh 0
    have h3 := congrFun hh 3
    simp only [Matrix.cons_val_zero,Matrix.cons_val] at h0 h3
    exact ⟨h0,(mul_eq_zero.mp h3).resolve_left (by norm_num)⟩
  · rintro ⟨h0,h3⟩
    rw [h0,h3,mul_zero]

/-- Full field units on the other boundary retain their cross equation. -/
theorem boundaryT_unit_iff (x y z k : K) :
    FieldUnit (identityBoundaryT x y z k) ↔
      x^2+y^2+3*(z^2+k^2)=1 ∧ x*z+y*k=0 := by
  unfold FieldUnit
  rw [boundaryT_field_product]
  constructor
  · intro hh
    have h0 := congrFun hh 0
    have h2 := congrFun hh 2
    simp only [Matrix.cons_val_zero,Matrix.cons_val] at h0 h2
    exact ⟨h0,(mul_eq_zero.mp h2).resolve_left (by norm_num)⟩
  · rintro ⟨h0,h2⟩
    rw [h0,h2,mul_zero]

omit [CharZero K] in
private theorem cross_labels_iff (x y z k : K) :
    x*z+y*k=0 ↔ ∃ p0 p1 q0 q1 : K,
      x=p0*q0 ∧ y=p0*q1 ∧ z= -p1*q1 ∧ k=p1*q0 := by
  have hd : x*z+y*k=0 ↔ x*(-z)=y*k := by
    constructor <;> intro hh <;> linear_combination -hh
  rw [hd,V139.matrix_rank_one_iff]
  constructor
  · rintro ⟨p0,p1,q0,q1,hx,hy,hk,hz⟩
    refine ⟨p0,p1,q0,q1,hx,hy,?_,hk⟩
    linear_combination -hz
  · rintro ⟨p0,p1,q0,q1,hx,hy,hz,hk⟩
    refine ⟨p0,p1,q0,q1,hx,hy,hk,?_⟩
    linear_combination -hz

/-- Every boundary unit has labels in the same coefficient field, without a
chosen nonzero pivot or square roots. -/
theorem boundaryS_unit_labels (x y z k : K)
    (ha : FieldUnit (identityBoundaryS x y z k)) :
    ∃ p0 p1 q0 q1 : K,
      x=p0*q0 ∧ y=p0*q1 ∧ z= -p1*q1 ∧ k=p1*q0 ∧
      (p0^2+6*p1^2)*(q0^2+q1^2)=1 := by
  obtain ⟨hn,hc⟩ := (boundaryS_unit_iff x y z k).mp ha
  obtain ⟨p0,p1,q0,q1,rfl,rfl,rfl,rfl⟩ := (cross_labels_iff x y z k).mp hc
  refine ⟨p0,p1,q0,q1,rfl,rfl,rfl,rfl,?_⟩
  linear_combination hn

/-- All pivots, signs and zero labels are also retained on the t=0 boundary. -/
theorem boundaryT_unit_labels (x y z k : K)
    (ha : FieldUnit (identityBoundaryT x y z k)) :
    ∃ p0 p1 q0 q1 : K,
      x=p0*q0 ∧ y=p0*q1 ∧ z= -p1*q1 ∧ k=p1*q0 ∧
      (p0^2+3*p1^2)*(q0^2+q1^2)=1 := by
  obtain ⟨hn,hc⟩ := (boundaryT_unit_iff x y z k).mp ha
  obtain ⟨p0,p1,q0,q1,rfl,rfl,rfl,rfl⟩ := (cross_labels_iff x y z k).mp hc
  refine ⟨p0,p1,q0,q1,rfl,rfl,rfl,rfl,?_⟩
  linear_combination hn

end Field

/-- On intended real inputs, balance and t≠0 supply nonzero U. -/
theorem identity_s_zero_kernel_iff_real (u t w : ℝ) (a : VecR)
    (hb : t^2=2*(u^2+w^2)) (ht : t ≠ 0) :
    ScalarSymmetric (identityOperator (quaternion 0 u t w) a) ↔
      a = identityBoundaryS (a 0) (a 4) (a 3) (a 7) := by
  have hU : u^2+w^2 ≠ 0 := by
    have ht2 : 0 < t^2 := sq_pos_of_ne_zero ht
    nlinarith
  exact identity_s_zero_kernel_iff u t w a hb ht hU

/-- The second real boundary needs no extra nonzero-U assumption. -/
theorem identity_t_zero_kernel_iff_real (s u w : ℝ) (a : VecR)
    (hb : s^2=2*(u^2+w^2)) (hs : s ≠ 0) :
    ScalarSymmetric (identityOperator (quaternion s u 0 w) a) ↔
      a = identityBoundaryT (a 0) (a 4) (a 2) (a 6) := by
  have hU : u^2+w^2 ≠ 0 := by
    have hs2 : 0 < s^2 := sq_pos_of_ne_zero hs
    nlinarith
  exact identity_t_zero_kernel_iff s u w a hb hs hU

/-- Every actual admissible real s=0 multiplier, with both field-unit equations. -/
theorem identity_s_zero_admissible_iff (u t w : ℝ) (a : VecR)
    (hb : t^2=2*(u^2+w^2)) (ht : t ≠ 0) :
    (ScalarSymmetric (identityOperator (quaternion 0 u t w) a) ∧ FieldUnit a) ↔
      ∃ x y z k : ℝ, a = identityBoundaryS x y z k ∧
        x^2+y^2+6*(z^2+k^2)=1 ∧ x*z+y*k=0 := by
  constructor
  · rintro ⟨hs,hu⟩
    have he := (identity_s_zero_kernel_iff_real u t w a hb ht).mp hs
    refine ⟨a 0,a 4,a 3,a 7,he,?_⟩
    rw [he] at hu
    exact (boundaryS_unit_iff _ _ _ _).mp hu
  · rintro ⟨x,y,z,k,rfl,hn,hc⟩
    constructor
    · apply (identity_s_zero_kernel_iff_real u t w _ hb ht).mpr
      rfl
    · exact (boundaryS_unit_iff x y z k).mpr ⟨hn,hc⟩

/-- Every actual admissible real t=0 multiplier, with no nonzero label restriction. -/
theorem identity_t_zero_admissible_iff (s u w : ℝ) (a : VecR)
    (hb : s^2=2*(u^2+w^2)) (hs : s ≠ 0) :
    (ScalarSymmetric (identityOperator (quaternion s u 0 w) a) ∧ FieldUnit a) ↔
      ∃ x y z k : ℝ, a = identityBoundaryT x y z k ∧
        x^2+y^2+3*(z^2+k^2)=1 ∧ x*z+y*k=0 := by
  constructor
  · rintro ⟨hscalar,hu⟩
    have he := (identity_t_zero_kernel_iff_real s u w a hb hs).mp hscalar
    refine ⟨a 0,a 4,a 2,a 6,he,?_⟩
    rw [he] at hu
    exact (boundaryT_unit_iff _ _ _ _).mp hu
  · rintro ⟨x,y,z,k,rfl,hn,hc⟩
    constructor
    · apply (identity_t_zero_kernel_iff_real s u w _ hb hs).mpr
      rfl
    · exact (boundaryT_unit_iff x y z k).mpr ⟨hn,hc⟩

end DesertOctavian.V144
