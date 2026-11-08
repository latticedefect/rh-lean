import CollisionExtraction

namespace DesertOctavian.V152
open V134 V138 V133
variable {R : Type*} [CommRing R]

def imaginary6 : Fin 8 → R := ![0,0,0,0,0,0,1,0]
def anti6 (b v : Fin 8 → R) : Fin 8 → R :=
  fieldMul imaginary6 (outer b v) + outer b (fieldMul imaginary6 v)
def Extra6Support (b : Fin 8 → R) : Prop :=
  b 4*b 1=0 ∧ b 4*b 3=0 ∧ b 4*b 5=0 ∧ b 4*b 6=0 ∧ b 4*b 7=0
def ScalarAnti6 (b : Fin 8 → R) : Prop := ∃ r : R, ∀ v, anti6 b v = r • v

private theorem anti6_00 (b : Fin 8 → R) :
    anti6 b (coordinateBasis 0) 0 = -12*(b 0*b 2+b 4*b 6) := by
  simp [anti6, imaginary6, outer, h, coordinateBasis, star, fieldMul, octConj]
  ring

private theorem anti6_10 (b : Fin 8 → R) :
    anti6 b (coordinateBasis 0) 1 = -12*b 4*b 7 := by
  simp [anti6, imaginary6, outer, h, coordinateBasis, star, fieldMul, octConj]
  ring

private theorem anti6_30 (b : Fin 8 → R) :
    anti6 b (coordinateBasis 0) 3 = -4*b 4*b 5 := by
  simp [anti6, imaginary6, outer, h, coordinateBasis, star, fieldMul, octConj]
  ring

private theorem anti6_50 (b : Fin 8 → R) :
    anti6 b (coordinateBasis 0) 5 = 12*b 4*b 3 := by
  simp [anti6, imaginary6, outer, h, coordinateBasis, star, fieldMul, octConj]
  ring

private theorem anti6_70 (b : Fin 8 → R) :
    anti6 b (coordinateBasis 0) 7 = 4*b 4*b 1 := by
  simp [anti6, imaginary6, outer, h, coordinateBasis, star, fieldMul, octConj]
  ring

private theorem anti6_11 (b : Fin 8 → R) :
    anti6 b (coordinateBasis 1) 1 = -12*(b 0*b 2-b 4*b 6) := by
  simp [anti6, imaginary6, outer, h, coordinateBasis, star, fieldMul, octConj]
  ring

private theorem anti6_supported_0 (b v : Fin 8 → R) (hb : Extra6Support b) :
    anti6 b v 0 = (-12*(b 0*b 2+b 4*b 6)) * v 0 := by
  rcases hb with ⟨h1,h3,h5,h6,h7⟩
  simp [anti6, imaginary6, outer, h, star, fieldMul, octConj]
  linear_combination (-24) * v 1 * h7 + (-24) * v 3 * h5 + (24) * v 5 * h3 + (24) * v 7 * h1

private theorem anti6_supported_1 (b v : Fin 8 → R) (hb : Extra6Support b) :
    anti6 b v 1 = (-12*(b 0*b 2+b 4*b 6)) * v 1 := by
  rcases hb with ⟨h1,h3,h5,h6,h7⟩
  simp [anti6, imaginary6, outer, h, star, fieldMul, octConj]
  linear_combination (-12) * v 0 * h7 + (24) * v 1 * h6 + (12) * v 2 * h5 + (-12) * v 4 * h3 + (-12) * v 6 * h1

private theorem anti6_supported_2 (b v : Fin 8 → R) (hb : Extra6Support b) :
    anti6 b v 2 = (-12*(b 0*b 2+b 4*b 6)) * v 2 := by
  rcases hb with ⟨h1,h3,h5,h6,h7⟩
  simp [anti6, imaginary6, outer, h, star, fieldMul, octConj]
  linear_combination (8) * v 1 * h5 + (-24) * v 3 * h7 + (-8) * v 5 * h1 + (24) * v 7 * h3

private theorem anti6_supported_3 (b v : Fin 8 → R) (hb : Extra6Support b) :
    anti6 b v 3 = (-12*(b 0*b 2+b 4*b 6)) * v 3 := by
  rcases hb with ⟨h1,h3,h5,h6,h7⟩
  simp [anti6, imaginary6, outer, h, star, fieldMul, octConj]
  linear_combination (-4) * v 0 * h5 + (-12) * v 2 * h7 + (24) * v 3 * h6 + (4) * v 4 * h1 + (-12) * v 6 * h3

private theorem anti6_supported_4 (b v : Fin 8 → R) (hb : Extra6Support b) :
    anti6 b v 4 = (-12*(b 0*b 2+b 4*b 6)) * v 4 := by
  rcases hb with ⟨h1,h3,h5,h6,h7⟩
  simp [anti6, imaginary6, outer, h, star, fieldMul, octConj]
  linear_combination (-24) * v 1 * h3 + (24) * v 3 * h1 + (-24) * v 5 * h7 + (24) * v 7 * h5

private theorem anti6_supported_5 (b v : Fin 8 → R) (hb : Extra6Support b) :
    anti6 b v 5 = (-12*(b 0*b 2+b 4*b 6)) * v 5 := by
  rcases hb with ⟨h1,h3,h5,h6,h7⟩
  simp [anti6, imaginary6, outer, h, star, fieldMul, octConj]
  linear_combination (12) * v 0 * h3 + (-12) * v 2 * h1 + (-12) * v 4 * h7 + (24) * v 5 * h6 + (-12) * v 6 * h5

private theorem anti6_supported_6 (b v : Fin 8 → R) (hb : Extra6Support b) :
    anti6 b v 6 = (-12*(b 0*b 2+b 4*b 6)) * v 6 := by
  rcases hb with ⟨h1,h3,h5,h6,h7⟩
  simp [anti6, imaginary6, outer, h, star, fieldMul, octConj]
  linear_combination (-8) * v 1 * h1 + (-24) * v 3 * h3 + (-8) * v 5 * h5 + (-24) * v 7 * h7

private theorem anti6_supported_7 (b v : Fin 8 → R) (hb : Extra6Support b) :
    anti6 b v 7 = (-12*(b 0*b 2+b 4*b 6)) * v 7 := by
  rcases hb with ⟨h1,h3,h5,h6,h7⟩
  simp [anti6, imaginary6, outer, h, star, fieldMul, octConj]
  linear_combination (4) * v 0 * h1 + (12) * v 2 * h3 + (4) * v 4 * h5 + (-12) * v 6 * h7 + (24) * v 7 * h6

theorem anti6_of_support (b v : Fin 8 → R) (hb : Extra6Support b) :
    anti6 b v = (-12*(b 0*b 2+b 4*b 6)) • v := by
  funext i
  fin_cases i
  · exact anti6_supported_0 b v hb
  · exact anti6_supported_1 b v hb
  · exact anti6_supported_2 b v hb
  · exact anti6_supported_3 b v hb
  · exact anti6_supported_4 b v hb
  · exact anti6_supported_5 b v hb
  · exact anti6_supported_6 b v hb
  · exact anti6_supported_7 b v hb

theorem scalarAnti6_of_support (b : Fin 8 → R) (hb : Extra6Support b) :
    ScalarAnti6 b := ⟨_, fun v => anti6_of_support b v hb⟩

theorem weightedInner_outer (b v z : Fin 8 → R) :
    weightedInner (outer b v) z = -weightedInner v (outer b z) := by
  have hc : octConj (h : Fin 8 → R) = (-1 : R) • h := by
    funext i
    fin_cases i <;> simp [h, octConj]
  simp only [outer, weightedInner_star, octConj_involutive, hc,
    star_smul_left, weightedInner_smul_right, neg_one_mul]

theorem weightedInner_field (a v z : Fin 8 → R) :
    weightedInner (fieldMul a v) z = weightedInner v (fieldMul (fieldConj a) z) := by
  simp only [weightedInner, fieldMul, fieldConj, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

section Field
variable {K : Type*} [Field K] [CharZero K]

theorem support_of_scalarAnti6 (b : Fin 8 → K) (hs : ScalarAnti6 b) :
    Extra6Support b := by
  rcases hs with ⟨r, hr⟩
  have e00 := congrFun (hr (coordinateBasis 0)) 0
  rw [anti6_00] at e00
  simp only [Pi.smul_apply, smul_eq_mul, coordinateBasis, if_true, mul_one] at e00
  have e10 := congrFun (hr (coordinateBasis 0)) 1
  rw [anti6_10] at e10
  simp only [Pi.smul_apply, smul_eq_mul, coordinateBasis, Fin.reduceEq, if_false, mul_zero] at e10
  have e30 := congrFun (hr (coordinateBasis 0)) 3
  rw [anti6_30] at e30
  simp only [Pi.smul_apply, smul_eq_mul, coordinateBasis, Fin.reduceEq, if_false, mul_zero] at e30
  have e50 := congrFun (hr (coordinateBasis 0)) 5
  rw [anti6_50] at e50
  simp only [Pi.smul_apply, smul_eq_mul, coordinateBasis, Fin.reduceEq, if_false, mul_zero] at e50
  have e70 := congrFun (hr (coordinateBasis 0)) 7
  rw [anti6_70] at e70
  simp only [Pi.smul_apply, smul_eq_mul, coordinateBasis, Fin.reduceEq, if_false, mul_zero] at e70
  have e11 := congrFun (hr (coordinateBasis 1)) 1
  rw [anti6_11] at e11
  simp only [Pi.smul_apply, smul_eq_mul, coordinateBasis, if_true, mul_one] at e11
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (1 / 4 : K) * e70
  · linear_combination (1 / 12 : K) * e50
  · linear_combination (-1 / 4 : K) * e30
  · linear_combination (1 / 24 : K) * e11 - (1 / 24 : K) * e00
  · linear_combination (-1 / 12 : K) * e10

theorem scalarAnti6_iff_support (b : Fin 8 → K) :
    ScalarAnti6 b ↔ Extra6Support b :=
  ⟨support_of_scalarAnti6 b, scalarAnti6_of_support b⟩

omit [CharZero K] in
theorem support_iff_hyperplane_or_slice (b : Fin 8 → K) :
    Extra6Support b ↔ b 4=0 ∨ (b 1=0 ∧ b 3=0 ∧ b 5=0 ∧ b 6=0 ∧ b 7=0) := by
  constructor
  · intro hb
    by_cases h4 : b 4=0
    · exact Or.inl h4
    · rcases hb with ⟨h1,h3,h5,h6,h7⟩
      exact Or.inr ⟨(mul_eq_zero.mp h1).resolve_left h4,
        (mul_eq_zero.mp h3).resolve_left h4, (mul_eq_zero.mp h5).resolve_left h4,
        (mul_eq_zero.mp h6).resolve_left h4, (mul_eq_zero.mp h7).resolve_left h4⟩
  · rintro (h4 | ⟨h1,h3,h5,h6,h7⟩)
    · simp [Extra6Support, h4]
    · simp [Extra6Support, h1,h3,h5,h6,h7]

theorem scalarAnti6_iff_outer_locus (b : Fin 8 → K) :
    ScalarAnti6 b ↔ b 4=0 ∨ (b 1=0 ∧ b 3=0 ∧ b 5=0 ∧ b 6=0 ∧ b 7=0) :=
  (scalarAnti6_iff_support b).trans (support_iff_hyperplane_or_slice b)

end Field
end DesertOctavian.V152
