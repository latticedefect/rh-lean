import FullKernel

namespace DesertOctavian.V138
open V134 V137 V133
variable {R : Type*} [CommRing R]

/-- The complete s=0 kernel family, with no restriction on either u or w. -/
def boundaryS (u w x y z k : R) : Fin 8 → R :=
  ![u*z,-w*k,-w*y,u*x,w*z,u*k,u*y,w*x]

/-- The complete t=0 kernel family, with no restriction on either u or w. -/
def boundaryT (u w x y z k : R) : Fin 8 → R :=
  ![-w*z,u*k,-w*y,u*x,u*z,w*k,u*y,w*x]

theorem boundaryS_field_product (u w x y z k : R) :
    fieldMul (boundaryS u w x y z k) (fieldConj (boundaryS u w x y z k)) =
      ![(u^2+w^2)*(z^2+2*k^2+6*x^2+3*y^2),0,0,
        2*(u^2+w^2)*(k*y+x*z),0,0,0,0] := by
  funext n
  fin_cases n <;> simp [boundaryS,fieldMul,fieldConj] <;> ring

theorem boundaryT_field_product (u w x y z k : R) :
    fieldMul (boundaryT u w x y z k) (fieldConj (boundaryT u w x y z k)) =
      ![(u^2+w^2)*(z^2+2*k^2+6*x^2+3*y^2),0,
        2*(u^2+w^2)*(2*k*x+y*z),0,0,0,0,0] := by
  funext n
  fin_cases n <;> simp [boundaryT,fieldMul,fieldConj] <;> ring

section Field
variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
private theorem pair_parallel (u w p q : K) (hU : u^2+w^2 ≠ 0)
    (hp : -w*p+u*q=0) :
    p=u*((u*p+w*q)/(u^2+w^2)) ∧ q=w*((u*p+w*q)/(u^2+w^2)) := by
  constructor
  · field_simp [hU]
    linear_combination (-w)*hp
  · field_simp [hU]
    linear_combination u*hp

omit [CharZero K] in
private theorem pair_orthogonal (u w p q : K) (hU : u^2+w^2 ≠ 0)
    (hp : u*p+w*q=0) :
    p= -w*((-w*p+u*q)/(u^2+w^2)) ∧ q=u*((-w*p+u*q)/(u^2+w^2)) := by
  constructor
  · field_simp [hU]
    linear_combination u*hp
  · field_simp [hU]
    linear_combination w*hp

omit [CharZero K] in
private theorem pair_zero (u w p q : K) (hU : u^2+w^2 ≠ 0)
    (h1 : u*p+w*q=0) (h2 : -w*p+u*q=0) : p=0 ∧ q=0 := by
  have hh := pair_parallel u w p q hU h2
  simpa [h1] using hh

omit [CharZero K] in
/-- Generic stratum, with rational coefficients whenever the inputs are rational. -/
theorem generic_kernel_iff (s u t w : K) (a : Fin 8 → K)
    (hs : s ≠ 0) (ht : t ≠ 0) (hU : u^2+w^2 ≠ 0) :
    kernelConstraints s u t w a ↔ ∃ x y : K, a = fullMultiplier u w x y := by
  constructor
  · intro hf
    have h0 := (mul_eq_zero.mp (hf 0)).resolve_left hs
    have h2 := (mul_eq_zero.mp (hf 2)).resolve_left hs
    have h4 := (mul_eq_zero.mp (hf 4)).resolve_left hs
    have h5 := (mul_eq_zero.mp (hf 5)).resolve_left ht
    have h6 := (mul_eq_zero.mp (hf 6)).resolve_left ht
    have h7 := (mul_eq_zero.mp (hf 7)).resolve_left hs
    obtain ⟨ha2,ha6⟩ := pair_orthogonal u w (a 2) (a 6) hU h0
    obtain ⟨ha3,ha7⟩ := pair_parallel u w (a 3) (a 7) hU h2
    obtain ⟨ha0,ha4⟩ := pair_zero u w (a 0) (a 4) hU h4 h5
    obtain ⟨ha1,ha5⟩ := pair_zero u w (a 1) (a 5) hU h6 h7
    refine ⟨(u*a 3+w*a 7)/(u^2+w^2),(-w*a 2+u*a 6)/(u^2+w^2),?_⟩
    funext n
    fin_cases n <;> simp only [fullMultiplier,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val,Fin.reduceFinMk,Fin.isValue] <;> assumption
  · rintro ⟨x,y,rfl⟩
    intro n
    fin_cases n <;> simp only [kernelF,fullMultiplier,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val,Fin.reduceFinMk,Fin.isValue] <;> ring

omit [CharZero K] in
/-- The whole s=0 stratum, including u=0 and w=0. -/
theorem s_zero_kernel_iff (u t w : K) (a : Fin 8 → K)
    (ht : t ≠ 0) (hU : u^2+w^2 ≠ 0) :
    kernelConstraints 0 u t w a ↔ ∃ x y z k : K, a = boundaryS u w x y z k := by
  constructor
  · intro hf
    have h1 := (mul_eq_zero.mp (hf 1)).resolve_left ht
    have h3 := (mul_eq_zero.mp (hf 3)).resolve_left ht
    have h5 := (mul_eq_zero.mp (hf 5)).resolve_left ht
    have h6 := (mul_eq_zero.mp (hf 6)).resolve_left ht
    obtain ⟨ha2,ha6⟩ := pair_orthogonal u w (a 2) (a 6) hU h1
    obtain ⟨ha3,ha7⟩ := pair_parallel u w (a 3) (a 7) hU h3
    obtain ⟨ha0,ha4⟩ := pair_parallel u w (a 0) (a 4) hU h5
    obtain ⟨ha1,ha5⟩ := pair_orthogonal u w (a 1) (a 5) hU h6
    refine ⟨(u*a 3+w*a 7)/(u^2+w^2),(-w*a 2+u*a 6)/(u^2+w^2),
      (u*a 0+w*a 4)/(u^2+w^2),(-w*a 1+u*a 5)/(u^2+w^2),?_⟩
    funext n
    fin_cases n <;> simp only [boundaryS,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val,Fin.reduceFinMk,Fin.isValue] <;> assumption
  · rintro ⟨x,y,z,k,rfl⟩
    intro n
    fin_cases n <;> simp only [kernelF,boundaryS,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val,Fin.reduceFinMk,Fin.isValue] <;> ring

omit [CharZero K] in
/-- The whole t=0 stratum, including u=0 and w=0. -/
theorem t_zero_kernel_iff (s u w : K) (a : Fin 8 → K)
    (hs : s ≠ 0) (hU : u^2+w^2 ≠ 0) :
    kernelConstraints s u 0 w a ↔ ∃ x y z k : K, a = boundaryT u w x y z k := by
  constructor
  · intro hf
    have h0 := (mul_eq_zero.mp (hf 0)).resolve_left hs
    have h2 := (mul_eq_zero.mp (hf 2)).resolve_left hs
    have h4 := (mul_eq_zero.mp (hf 4)).resolve_left hs
    have h7 := (mul_eq_zero.mp (hf 7)).resolve_left hs
    obtain ⟨ha2,ha6⟩ := pair_orthogonal u w (a 2) (a 6) hU h0
    obtain ⟨ha3,ha7⟩ := pair_parallel u w (a 3) (a 7) hU h2
    obtain ⟨ha0,ha4⟩ := pair_orthogonal u w (a 0) (a 4) hU h4
    obtain ⟨ha1,ha5⟩ := pair_parallel u w (a 1) (a 5) hU h7
    refine ⟨(u*a 3+w*a 7)/(u^2+w^2),(-w*a 2+u*a 6)/(u^2+w^2),
      (-w*a 0+u*a 4)/(u^2+w^2),(u*a 1+w*a 5)/(u^2+w^2),?_⟩
    funext n
    fin_cases n <;> simp only [boundaryT,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val,Fin.reduceFinMk,Fin.isValue] <;> assumption
  · rintro ⟨x,y,z,k,rfl⟩
    intro n
    fin_cases n <;> simp only [kernelF,boundaryT,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val,Fin.reduceFinMk,Fin.isValue] <;> ring

/-- Full field unit, not merely physical norm one. -/
def FieldUnit (a : Fin 8 → K) : Prop := fieldMul a (fieldConj a) = ![1,0,0,0,0,0,0,0]

omit [CharZero K] in
theorem full_field_unit_iff (u w x y : K) :
    FieldUnit (fullMultiplier u w x y) ↔ (u^2+w^2)*(6*x^2+3*y^2)=1 := by
  unfold FieldUnit
  rw [full_field_product]
  constructor
  · intro hh
    exact congrFun hh 0
  · intro hh
    rw [hh]

theorem boundaryS_field_unit_iff (u w x y z k : K) (hU : u^2+w^2 ≠ 0) :
    FieldUnit (boundaryS u w x y z k) ↔
      (u^2+w^2)*(z^2+2*k^2+6*x^2+3*y^2)=1 ∧ k*y+x*z=0 := by
  unfold FieldUnit
  rw [boundaryS_field_product]
  constructor
  · intro hh
    have h0 := congrFun hh 0
    have h3 := congrFun hh 3
    simp only [Matrix.cons_val_zero,Matrix.cons_val] at h0 h3
    exact ⟨h0,(mul_eq_zero.mp h3).resolve_left (mul_ne_zero (by norm_num) hU)⟩
  · rintro ⟨h0,h3⟩
    rw [h0,h3,mul_zero]

theorem boundaryT_field_unit_iff (u w x y z k : K) (hU : u^2+w^2 ≠ 0) :
    FieldUnit (boundaryT u w x y z k) ↔
      (u^2+w^2)*(z^2+2*k^2+6*x^2+3*y^2)=1 ∧ 2*k*x+y*z=0 := by
  unfold FieldUnit
  rw [boundaryT_field_product]
  constructor
  · intro hh
    have h0 := congrFun hh 0
    have h2 := congrFun hh 2
    simp only [Matrix.cons_val_zero,Matrix.cons_val] at h0 h2
    exact ⟨h0,(mul_eq_zero.mp h2).resolve_left (mul_ne_zero (by norm_num) hU)⟩
  · rintro ⟨h0,h2⟩
    rw [h0,h2,mul_zero]


/-- Balanced nonzero-U outer coordinates have exactly these three possible strata. -/
theorem balanced_coordinate_strata (s u t w : K)
    (hb : s^2+t^2=2*(u^2+w^2)) (hU : u^2+w^2 ≠ 0) :
    (s ≠ 0 ∧ t ≠ 0) ∨ (s = 0 ∧ t ≠ 0) ∨ (t = 0 ∧ s ≠ 0) := by
  have hnot : ¬ (s=0 ∧ t=0) := by
    rintro ⟨hs,ht⟩
    rw [hs,ht] at hb
    have h2 : (2:K)*(u^2+w^2)=0 := by simpa only [zero_pow (by decide : 2 ≠ 0),zero_add] using hb.symm
    exact hU ((mul_eq_zero.mp h2).resolve_left (by norm_num))
  by_cases hs : s=0
  · exact Or.inr (Or.inl ⟨hs,fun ht => hnot ⟨hs,ht⟩⟩)
  · by_cases ht : t=0
    · exact Or.inr (Or.inr ⟨ht,hs⟩)
    · exact Or.inl ⟨hs,ht⟩

/-- Complete classification of the actual weighted scalar-adjoint kernel. -/
theorem actual_kernel_strata_iff (s u t w : K) (a : Fin 8 → K)
    (hb : s^2+t^2=2*(u^2+w^2)) (hU : u^2+w^2 ≠ 0) :
    ScalarSymmetric (normalizedConjugateOperator (quaternion s u t w) a) ↔
      ((s ≠ 0 ∧ t ≠ 0) ∧ ∃ x y : K, a = fullMultiplier u w x y) ∨
      ((s = 0 ∧ t ≠ 0) ∧ ∃ x y z k : K, a = boundaryS u w x y z k) ∨
      ((t = 0 ∧ s ≠ 0) ∧ ∃ x y z k : K, a = boundaryT u w x y z k) := by
  rw [actual_scalar_iff_constraints s u t w a hb hU]
  constructor
  · intro hf
    rcases balanced_coordinate_strata s u t w hb hU with ⟨hs,ht⟩ | ⟨hs,ht⟩ | ⟨ht,hs⟩
    · exact Or.inl ⟨⟨hs,ht⟩,(generic_kernel_iff s u t w a hs ht hU).mp hf⟩
    · subst s
      exact Or.inr (Or.inl ⟨⟨rfl,ht⟩,(s_zero_kernel_iff u t w a ht hU).mp hf⟩)
    · subst t
      exact Or.inr (Or.inr ⟨⟨rfl,hs⟩,(t_zero_kernel_iff s u w a hs hU).mp hf⟩)
  · rintro (⟨⟨hs,ht⟩,hh⟩ | ⟨⟨hs,ht⟩,hh⟩ | ⟨⟨ht,hs⟩,hh⟩)
    · exact (generic_kernel_iff s u t w a hs ht hU).mpr hh
    · subst s
      exact (s_zero_kernel_iff u t w a ht hU).mpr hh
    · subst t
      exact (t_zero_kernel_iff s u w a hs hU).mpr hh

/-- No field-unit multiplier can give a scalar operator, including scalar zero. -/
theorem field_unit_not_scalar_operator (s u t w : K) (a : Fin 8 → K)
    (hb : s^2+t^2=2*(u^2+w^2)) (hU : u^2+w^2 ≠ 0) (ha : FieldUnit a) :
    ¬ ∃ c : K, ∀ v, normalizedConjugateOperator (quaternion s u t w) a v = c • v := by
  rintro ⟨c,hc⟩
  have hz := (actual_scalar_operator_zero s u t w c a hb hU hc).2
  subst a
  have he := congrFun ha 0
  norm_num [fieldMul,fieldConj] at he

end Field

/-- Positivity supplies the nonzero-U hypothesis on the intended real objects. -/
theorem real_actual_kernel_strata_iff (s u t w : ℝ) (a : VecR)
    (hb : quaternion s u t w ≠ 0) (hbal : s^2+t^2=2*(u^2+w^2)) :
    ScalarSymmetric (normalizedConjugateOperator (quaternion s u t w) a) ↔
      ((s ≠ 0 ∧ t ≠ 0) ∧ ∃ x y : ℝ, a = fullMultiplier u w x y) ∨
      ((s = 0 ∧ t ≠ 0) ∧ ∃ x y z k : ℝ, a = boundaryS u w x y z k) ∨
      ((t = 0 ∧ s ≠ 0) ∧ ∃ x y z k : ℝ, a = boundaryT u w x y z k) := by
  exact actual_kernel_strata_iff s u t w a hbal (ne_of_gt (full_balanced_U_pos s u t w hb hbal))

end DesertOctavian.V138
