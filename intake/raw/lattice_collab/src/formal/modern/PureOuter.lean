import ZeroAdmission

/-! The full b₀=b₄=0 face. All eight multiplier coordinates are quantified
before necessity; b₂ and the remaining outer coordinates are unrestricted. -/
namespace DesertOctavian.V155
open V133 V134 V138

section Ring
variable {R : Type*} [CommRing R]

/-- Complete surviving multiplier support on the pure-outer face. -/
def PureSupport (a : Fin 8 → R) : Prop :=
  a 2=0 ∧ a 3=0 ∧ a 4=0 ∧ a 5=0

private theorem pure_outer_row_0 (b v : Fin 8 → R) (h0 : b 0=0) (h4 : b 4=0) :
    outer b v 0 = -(normSq b)*(star h v) 0 := by
  simp [outer, star, h, octConj, normSq, h0, h4]
  ring

private theorem pure_outer_row_1 (b v : Fin 8 → R) (h0 : b 0=0) (h4 : b 4=0) :
    outer b v 1 = -(normSq b)*(star h v) 1 := by
  simp [outer, star, h, octConj, normSq, h0, h4]
  ring

private theorem pure_outer_row_2 (b v : Fin 8 → R) (h0 : b 0=0) (h4 : b 4=0) :
    outer b v 2 = -(normSq b)*(star h v) 2 := by
  simp [outer, star, h, octConj, normSq, h0, h4]
  ring

private theorem pure_outer_row_3 (b v : Fin 8 → R) (h0 : b 0=0) (h4 : b 4=0) :
    outer b v 3 = -(normSq b)*(star h v) 3 := by
  simp [outer, star, h, octConj, normSq, h0, h4]
  ring

private theorem pure_outer_row_4 (b v : Fin 8 → R) (h0 : b 0=0) (h4 : b 4=0) :
    outer b v 4 = -(normSq b)*(star h v) 4 := by
  simp [outer, star, h, octConj, normSq, h0, h4]
  ring

private theorem pure_outer_row_5 (b v : Fin 8 → R) (h0 : b 0=0) (h4 : b 4=0) :
    outer b v 5 = -(normSq b)*(star h v) 5 := by
  simp [outer, star, h, octConj, normSq, h0, h4]
  ring

private theorem pure_outer_row_6 (b v : Fin 8 → R) (h0 : b 0=0) (h4 : b 4=0) :
    outer b v 6 = -(normSq b)*(star h v) 6 := by
  simp [outer, star, h, octConj, normSq, h0, h4]
  ring

private theorem pure_outer_row_7 (b v : Fin 8 → R) (h0 : b 0=0) (h4 : b 4=0) :
    outer b v 7 = -(normSq b)*(star h v) 7 := by
  simp [outer, star, h, octConj, normSq, h0, h4]
  ring

/-- Literal actual outer composition, with b₂ free and no nonzero premise. -/
theorem pure_outer (b v : Fin 8 → R) (h0 : b 0=0) (h4 : b 4=0) :
    outer b v = -(normSq b) • star h v := by
  funext i
  fin_cases i
  · exact pure_outer_row_0 b v h0 h4
  · exact pure_outer_row_1 b v h0 h4
  · exact pure_outer_row_2 b v h0 h4
  · exact pure_outer_row_3 b v h0 h4
  · exact pure_outer_row_4 b v h0 h4
  · exact pure_outer_row_5 b v h0 h4
  · exact pure_outer_row_6 b v h0 h4
  · exact pure_outer_row_7 b v h0 h4

private theorem field_smul_right_0 (r : R) (a v : Fin 8 → R) :
    fieldMul a (r • v) 0=r * fieldMul a v 0 := by
  simp [fieldMul]
  ring

private theorem field_smul_right_1 (r : R) (a v : Fin 8 → R) :
    fieldMul a (r • v) 1=r * fieldMul a v 1 := by
  simp [fieldMul]
  ring

private theorem field_smul_right_2 (r : R) (a v : Fin 8 → R) :
    fieldMul a (r • v) 2=r * fieldMul a v 2 := by
  simp [fieldMul]
  ring

private theorem field_smul_right_3 (r : R) (a v : Fin 8 → R) :
    fieldMul a (r • v) 3=r * fieldMul a v 3 := by
  simp [fieldMul]
  ring

private theorem field_smul_right_4 (r : R) (a v : Fin 8 → R) :
    fieldMul a (r • v) 4=r * fieldMul a v 4 := by
  simp [fieldMul]
  ring

private theorem field_smul_right_5 (r : R) (a v : Fin 8 → R) :
    fieldMul a (r • v) 5=r * fieldMul a v 5 := by
  simp [fieldMul]
  ring

private theorem field_smul_right_6 (r : R) (a v : Fin 8 → R) :
    fieldMul a (r • v) 6=r * fieldMul a v 6 := by
  simp [fieldMul]
  ring

private theorem field_smul_right_7 (r : R) (a v : Fin 8 → R) :
    fieldMul a (r • v) 7=r * fieldMul a v 7 := by
  simp [fieldMul]
  ring

private theorem field_smul_right (r : R) (a v : Fin 8 → R) :
    fieldMul a (r • v)=r • fieldMul a v := by
  funext i
  fin_cases i
  · exact field_smul_right_0 r a v
  · exact field_smul_right_1 r a v
  · exact field_smul_right_2 r a v
  · exact field_smul_right_3 r a v
  · exact field_smul_right_4 r a v
  · exact field_smul_right_5 r a v
  · exact field_smul_right_6 r a v
  · exact field_smul_right_7 r a v

/-- The minus sign in the actual identity operator cancels the outer minus. -/
theorem raw_pure_operator (b a v : Fin 8 → R) (h0 : b 0=0) (h4 : b 4=0) :
    V152.rawIdentityOperator b a v = normSq b • fieldMul a (star h v) := by
  rw [V152.rawIdentityOperator, pure_outer b v h0 h4]
  rw [field_smul_right,neg_smul,neg_neg]

/-- The surviving multiplier has the full four-coordinate physical norm. -/
theorem pure_normSq (a : Fin 8 → R) (ha : PureSupport a) :
    normSq a=(a 0)^2+2*(a 1)^2+3*(a 6)^2+6*(a 7)^2 := by
  rcases ha with ⟨h2,h3,h4,h5⟩
  simp [normSq,h2,h3,h4,h5]

/-- All three original field-modulus cross readers, without dropping any equation. -/
theorem pure_cross_moduli (a : Fin 8 → R) (ha : PureSupport a) :
    cm2 a=2*(a 0*a 1+3*a 6*a 7) ∧ cm3 a=0 ∧ cm6 a=0 := by
  rcases ha with ⟨h2,h3,h4,h5⟩
  simp [cm2,cm3,cm6,h2,h3,h4,h5]
  ring

/-- The complete surviving support gives zero weighted symmetric part. -/
theorem pure_symmetric_formula (a v z : Fin 8 → R) (ha : PureSupport a) :
    weightedInner (fieldMul a (star h v)) z+
      weightedInner v (fieldMul a (star h z))=0 := by
  rcases ha with ⟨h2,h3,h4,h5⟩
  simp [weightedInner,fieldMul,star,h,h2,h3,h4,h5]
  ring

private theorem pure_entry_00 (a : Fin 8 → R) :
    weightedInner (fieldMul a (star h (coordinateBasis 0))) (coordinateBasis 0)+
      weightedInner (coordinateBasis 0) (fieldMul a (star h (coordinateBasis 0)))=-2*a 4 := by
  simp [weightedInner,coordinateBasis,fieldMul,star,h]
  ring

private theorem pure_entry_22 (a : Fin 8 → R) :
    weightedInner (fieldMul a (star h (coordinateBasis 2))) (coordinateBasis 2)+
      weightedInner (coordinateBasis 2) (fieldMul a (star h (coordinateBasis 2)))=6*a 4 := by
  simp [weightedInner,coordinateBasis,fieldMul,star,h]
  ring

private theorem pure_entry_01 (a : Fin 8 → R) :
    weightedInner (fieldMul a (star h (coordinateBasis 0))) (coordinateBasis 1)+
      weightedInner (coordinateBasis 0) (fieldMul a (star h (coordinateBasis 1)))=-4*a 5 := by
  simp [weightedInner,coordinateBasis,fieldMul,star,h]
  ring

private theorem pure_entry_06 (a : Fin 8 → R) :
    weightedInner (fieldMul a (star h (coordinateBasis 0))) (coordinateBasis 6)+
      weightedInner (coordinateBasis 0) (fieldMul a (star h (coordinateBasis 6)))=6*a 2 := by
  simp [weightedInner,coordinateBasis,fieldMul,star,h]
  ring

private theorem pure_entry_07 (a : Fin 8 → R) :
    weightedInner (fieldMul a (star h (coordinateBasis 0))) (coordinateBasis 7)+
      weightedInner (coordinateBasis 0) (fieldMul a (star h (coordinateBasis 7)))=12*a 3 := by
  simp [weightedInner,coordinateBasis,fieldMul,star,h]
  ring

end Ring

section Field
variable {K : Type*} [Field K]

/-- The actual normalized identity branch is independent of b on this face. -/
theorem actual_pure_operator (b a v : Fin 8 → K)
    (h0 : b 0=0) (h4 : b 4=0) (hq : normSq b≠0) :
    V151.admissionOperator b a true true true v=fieldMul a (star h v) := by
  rw [V152.admissionOperator_identity,raw_pure_operator b a v h0 h4,
    smul_smul,inv_mul_cancel₀ hq,one_smul]

/-- Every admitted support has exactly zero normalized symmetric part. -/
theorem actual_pure_symmetric_formula (b a v z : Fin 8 → K)
    (h0 : b 0=0) (h4 : b 4=0) (hq : normSq b≠0) (ha : PureSupport a) :
    weightedInner (V151.admissionOperator b a true true true v) z+
      weightedInner v (V151.admissionOperator b a true true true z)=0 := by
  rw [actual_pure_operator b a v h0 h4 hq,actual_pure_operator b a z h0 h4 hq]
  exact pure_symmetric_formula a v z ha

end Field

section CharacteristicZero
variable {K : Type*} [Field K] [CharZero K]

/-- Necessity tests an arbitrary full multiplier, before any support restriction. -/
theorem pure_scalar_iff (a : Fin 8 → K) :
    ScalarSymmetric (fun v => fieldMul a (star h v)) ↔ PureSupport a := by
  constructor
  · rintro ⟨c,hc⟩
    have h00 := hc (coordinateBasis 0) (coordinateBasis 0)
    have h22 := hc (coordinateBasis 2) (coordinateBasis 2)
    have h01 := hc (coordinateBasis 0) (coordinateBasis 1)
    have h06 := hc (coordinateBasis 0) (coordinateBasis 6)
    have h07 := hc (coordinateBasis 0) (coordinateBasis 7)
    rw [pure_entry_00] at h00
    rw [pure_entry_22] at h22
    rw [pure_entry_01] at h01
    rw [pure_entry_06] at h06
    rw [pure_entry_07] at h07
    norm_num [weightedInner,coordinateBasis,Fin.ext_iff] at h00 h22 h01 h06 h07
    refine ⟨?_,?_,?_,?_⟩
    · exact h06
    · exact h07
    · linear_combination (h22-3*h00) / 12
    · exact h01
  · intro ha
    exact ⟨0,fun v z => by rw [pure_symmetric_formula a v z ha,zero_mul]⟩

/-- Complete actual normalized kernel; b₂ remains unrestricted. -/
theorem actual_pure_scalar_iff (b a : Fin 8 → K)
    (h0 : b 0=0) (h4 : b 4=0) (hq : normSq b≠0) :
    ScalarSymmetric (V151.admissionOperator b a true true true) ↔ PureSupport a := by
  have hop : V151.admissionOperator b a true true true =
      fun v => fieldMul a (star h v) := funext (fun v => actual_pure_operator b a v h0 h4 hq)
  rw [hop,pure_scalar_iff]

/-- Full field-product unit equality, including the surviving cross equation. -/
theorem pure_fieldUnit_iff (a : Fin 8 → K) (ha : PureSupport a) :
    FieldUnit a ↔ normSq a=1 ∧ a 0*a 1+3*a 6*a 7=0 := by
  rcases pure_cross_moduli a ha with ⟨h2,h3,h6⟩
  rw [V154.fieldUnit_iff_modulus,h2,h3,h6]
  have htwo : (2:K)≠0 := by norm_num
  simp only [mul_eq_zero,htwo,false_or,and_true]

end CharacteristicZero
end DesertOctavian.V155
