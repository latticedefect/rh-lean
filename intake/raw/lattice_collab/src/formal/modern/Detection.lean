import Shared

namespace DesertOctavian.V134
variable {R : Type*} [CommRing R]

def anti (b v : Fin 8 → R) : Fin 8 → R :=
  fieldMul h (outer b v) + outer b (fieldMul h v)

def radialImbalance (b : Fin 8 → R) : R :=
  b 0^2+b 4^2-2*b 1^2-3*b 2^2-6*b 3^2-2*b 5^2-3*b 6^2-6*b 7^2

def Balanced (b : Fin 8 → R) : Prop :=
  b 2=0 ∧ b 3=0 ∧ b 6=0 ∧ b 7=0 ∧ b 0^2+b 4^2=2*(b 1^2+b 5^2)

def ScalarAnti (b : Fin 8 → R) : Prop := ∃ r : R, ∀ v, anti b v = r • v

private theorem anti_00 (b : Fin 8 → R) :
    anti b (V133.coordinateBasis 0) 0 = -2 * radialImbalance b := by
  simp [anti, outer, h, V133.coordinateBasis, radialImbalance, star, fieldMul, octConj]
  ring

private theorem anti_22 (b : Fin 8 → R) :
    anti b (V133.coordinateBasis 2) 2 = 2 * radialImbalance b := by
  simp [anti, outer, h, V133.coordinateBasis, radialImbalance, star, fieldMul, octConj]
  ring

private theorem anti_02 (b : Fin 8 → R) :
    anti b (V133.coordinateBasis 2) 0 = -12*(b 0*b 2+b 4*b 6) := by
  simp [anti, outer, h, V133.coordinateBasis, star, fieldMul, octConj]
  ring

private theorem anti_03 (b : Fin 8 → R) :
    anti b (V133.coordinateBasis 3) 0 = -24*(b 0*b 3+b 4*b 7) := by
  simp [anti, outer, h, V133.coordinateBasis, star, fieldMul, octConj]
  ring

private theorem anti_06 (b : Fin 8 → R) :
    anti b (V133.coordinateBasis 6) 0 = -12*(b 0*b 6-b 2*b 4) := by
  simp [anti, outer, h, V133.coordinateBasis, star, fieldMul, octConj]
  ring

private theorem anti_07 (b : Fin 8 → R) :
    anti b (V133.coordinateBasis 7) 0 = -24*(b 0*b 7-b 3*b 4) := by
  simp [anti, outer, h, V133.coordinateBasis, star, fieldMul, octConj]
  ring

private theorem anti_12 (b : Fin 8 → R) :
    anti b (V133.coordinateBasis 2) 1 = 12*(b 0*b 3-b 4*b 7) := by
  simp [anti, outer, h, V133.coordinateBasis, star, fieldMul, octConj]
  ring

private theorem anti_13 (b : Fin 8 → R) :
    anti b (V133.coordinateBasis 3) 1 = -12*(b 0*b 2-b 4*b 6) := by
  simp [anti, outer, h, V133.coordinateBasis, star, fieldMul, octConj]
  ring

private theorem anti_16 (b : Fin 8 → R) :
    anti b (V133.coordinateBasis 6) 1 = -12*(b 0*b 7+b 3*b 4) := by
  simp [anti, outer, h, V133.coordinateBasis, star, fieldMul, octConj]
  ring

private theorem anti_17 (b : Fin 8 → R) :
    anti b (V133.coordinateBasis 7) 1 = 12*(b 0*b 6+b 2*b 4) := by
  simp [anti, outer, h, V133.coordinateBasis, star, fieldMul, octConj]
  ring

private theorem anti_balanced_0 (b : Fin 8 → R) (hb : Balanced b) (v : Fin 8 → R) :
    anti b v 0 = 0 := by
  rcases hb with ⟨h2,h3,h6,h7,hbal⟩
  simp [anti, outer, h, star, fieldMul, octConj, h2,h3,h6,h7]
  linear_combination -2 * v 0 * hbal

private theorem anti_balanced_1 (b : Fin 8 → R) (hb : Balanced b) (v : Fin 8 → R) :
    anti b v 1 = 0 := by
  rcases hb with ⟨h2,h3,h6,h7,hbal⟩
  simp [anti, outer, h, star, fieldMul, octConj, h2,h3,h6,h7]
  linear_combination -2 * v 1 * hbal

private theorem anti_balanced_2 (b : Fin 8 → R) (hb : Balanced b) (v : Fin 8 → R) :
    anti b v 2 = 0 := by
  rcases hb with ⟨h2,h3,h6,h7,hbal⟩
  simp [anti, outer, h, star, fieldMul, octConj, h2,h3,h6,h7]
  linear_combination 2 * v 2 * hbal

private theorem anti_balanced_3 (b : Fin 8 → R) (hb : Balanced b) (v : Fin 8 → R) :
    anti b v 3 = 0 := by
  rcases hb with ⟨h2,h3,h6,h7,hbal⟩
  simp [anti, outer, h, star, fieldMul, octConj, h2,h3,h6,h7]
  linear_combination 2 * v 3 * hbal

private theorem anti_balanced_4 (b : Fin 8 → R) (hb : Balanced b) (v : Fin 8 → R) :
    anti b v 4 = 0 := by
  rcases hb with ⟨h2,h3,h6,h7,hbal⟩
  simp [anti, outer, h, star, fieldMul, octConj, h2,h3,h6,h7]
  linear_combination -2 * v 4 * hbal

private theorem anti_balanced_5 (b : Fin 8 → R) (hb : Balanced b) (v : Fin 8 → R) :
    anti b v 5 = 0 := by
  rcases hb with ⟨h2,h3,h6,h7,hbal⟩
  simp [anti, outer, h, star, fieldMul, octConj, h2,h3,h6,h7]
  linear_combination -2 * v 5 * hbal

private theorem anti_balanced_6 (b : Fin 8 → R) (hb : Balanced b) (v : Fin 8 → R) :
    anti b v 6 = 0 := by
  rcases hb with ⟨h2,h3,h6,h7,hbal⟩
  simp [anti, outer, h, star, fieldMul, octConj, h2,h3,h6,h7]
  linear_combination 2 * v 6 * hbal

private theorem anti_balanced_7 (b : Fin 8 → R) (hb : Balanced b) (v : Fin 8 → R) :
    anti b v 7 = 0 := by
  rcases hb with ⟨h2,h3,h6,h7,hbal⟩
  simp [anti, outer, h, star, fieldMul, octConj, h2,h3,h6,h7]
  linear_combination 2 * v 7 * hbal

theorem anti_zero_of_balanced (b : Fin 8 → R) (hb : Balanced b) (v : Fin 8 → R) :
    anti b v = 0 := by
  funext i
  fin_cases i
  · exact anti_balanced_0 b hb v
  · exact anti_balanced_1 b hb v
  · exact anti_balanced_2 b hb v
  · exact anti_balanced_3 b hb v
  · exact anti_balanced_4 b hb v
  · exact anti_balanced_5 b hb v
  · exact anti_balanced_6 b hb v
  · exact anti_balanced_7 b hb v

theorem scalarAnti_of_balanced (b : Fin 8 → R) (hb : Balanced b) : ScalarAnti b := by
  refine ⟨0, fun v => ?_⟩
  rw [zero_smul, anti_zero_of_balanced b hb]

theorem balanced_of_scalarAnti (b : VecR) (hn : b ≠ 0) (hs : ScalarAnti b) : Balanced b := by
  rcases hs with ⟨r,hr⟩
  have e00 := congrFun (hr (V133.coordinateBasis 0)) 0
  rw [anti_00] at e00
  simp only [Pi.smul_apply, smul_eq_mul, V133.coordinateBasis] at e00
  have e22 := congrFun (hr (V133.coordinateBasis 2)) 2
  rw [anti_22] at e22
  simp only [Pi.smul_apply, smul_eq_mul, V133.coordinateBasis] at e22
  have e02 := congrFun (hr (V133.coordinateBasis 2)) 0
  rw [anti_02] at e02
  simp only [Pi.smul_apply, smul_eq_mul, V133.coordinateBasis, if_neg (by decide : (2 : Fin 8) ≠ 0), mul_zero] at e02
  have e03 := congrFun (hr (V133.coordinateBasis 3)) 0
  rw [anti_03] at e03
  simp only [Pi.smul_apply, smul_eq_mul, V133.coordinateBasis, if_neg (by decide : (3 : Fin 8) ≠ 0), mul_zero] at e03
  have e06 := congrFun (hr (V133.coordinateBasis 6)) 0
  rw [anti_06] at e06
  simp only [Pi.smul_apply, smul_eq_mul, V133.coordinateBasis, if_neg (by decide : (6 : Fin 8) ≠ 0), mul_zero] at e06
  have e07 := congrFun (hr (V133.coordinateBasis 7)) 0
  rw [anti_07] at e07
  simp only [Pi.smul_apply, smul_eq_mul, V133.coordinateBasis, if_neg (by decide : (7 : Fin 8) ≠ 0), mul_zero] at e07
  have e12 := congrFun (hr (V133.coordinateBasis 2)) 1
  rw [anti_12] at e12
  simp only [Pi.smul_apply, smul_eq_mul, V133.coordinateBasis, if_neg (by decide : (2 : Fin 8) ≠ 1), mul_zero] at e12
  have e13 := congrFun (hr (V133.coordinateBasis 3)) 1
  rw [anti_13] at e13
  simp only [Pi.smul_apply, smul_eq_mul, V133.coordinateBasis, if_neg (by decide : (3 : Fin 8) ≠ 1), mul_zero] at e13
  have e16 := congrFun (hr (V133.coordinateBasis 6)) 1
  rw [anti_16] at e16
  simp only [Pi.smul_apply, smul_eq_mul, V133.coordinateBasis, if_neg (by decide : (6 : Fin 8) ≠ 1), mul_zero] at e16
  have e17 := congrFun (hr (V133.coordinateBasis 7)) 1
  rw [anti_17] at e17
  simp only [Pi.smul_apply, smul_eq_mul, V133.coordinateBasis, if_neg (by decide : (7 : Fin 8) ≠ 1), mul_zero] at e17
  have ha : radialImbalance b = 0 := by linarith [e00,e22]
  have hq : normSq b = 2*(b 0^2+b 4^2) := by
    dsimp [normSq, radialImbalance] at *
    linarith
  have hp : 0 < b 0^2+b 4^2 := by linarith [normSq_pos b hn]
  have hchoice : b 0 ≠ 0 ∨ b 4 ≠ 0 := by
    by_contra hz
    push_neg at hz
    rcases hz with ⟨hz0,hz4⟩
    rw [hz0,hz4] at hp
    norm_num at hp
  have z02 : b 0*b 2=0 := by linarith [e02,e13]
  have z42 : b 4*b 2=0 := by nlinarith [e06,e17]
  have z03 : b 0*b 3=0 := by linarith [e03,e12]
  have z43 : b 4*b 3=0 := by nlinarith [e07,e16]
  have z06 : b 0*b 6=0 := by nlinarith [e06,e17]
  have z46 : b 4*b 6=0 := by linarith [e02,e13]
  have z07 : b 0*b 7=0 := by nlinarith [e07,e16]
  have z47 : b 4*b 7=0 := by linarith [e03,e12]
  have vanish : ∀ k : Fin 8, b 0*b k=0 → b 4*b k=0 → b k=0 := by
    intro k h0 h4
    rcases hchoice with hc|hc
    · exact (mul_eq_zero.mp h0).resolve_left hc
    · exact (mul_eq_zero.mp h4).resolve_left hc
  have h2 := vanish 2 z02 z42
  have h3 := vanish 3 z03 z43
  have h6 := vanish 6 z06 z46
  have h7 := vanish 7 z07 z47
  refine ⟨h2,h3,h6,h7,?_⟩
  dsimp [radialImbalance] at ha
  rw [h2,h3,h6,h7] at ha
  nlinarith

/-- Exact component detection; nonzero excludes the origin, which is balanced as well. -/
theorem scalarAnti_iff_balanced (b : VecR) (hn : b ≠ 0) : ScalarAnti b ↔ Balanced b :=
  ⟨balanced_of_scalarAnti b hn, scalarAnti_of_balanced b⟩

end DesertOctavian.V134
