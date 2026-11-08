import FullOperator

namespace DesertOctavian.V138
open V134 V137 V133
variable {R : Type*} [CommRing R]

/-- Literal unnormalized M_a c_K A_b inverse numerator. -/
def rawConjugateOperator (b a v : Fin 8 → R) : Fin 8 → R :=
  -fieldMul a (fieldConj (outer b v))

/-- The actual weighted scalar-adjoint condition, with its scalar retained. -/
def ScalarSymmetric (T : (Fin 8 → R) → (Fin 8 → R)) : Prop :=
  ∃ c : R, ∀ v z, weightedInner (T v) z + weightedInner v (T z) = c * weightedInner v z

/-- The eight equations retain every compatible zero-coordinate stratum. -/
def kernelF (s u t w : R) (a : Fin 8 → R) : Fin 8 → R :=
  ![s*(u*a 2+w*a 6),t*(u*a 2+w*a 6),
    s*(-w*a 3+u*a 7),t*(-w*a 3+u*a 7),
    s*(u*a 0+w*a 4),t*(-w*a 0+u*a 4),
    t*(u*a 1+w*a 5),s*(-w*a 1+u*a 5)]

def kernelConstraints (s u t w : R) (a : Fin 8 → R) : Prop :=
  ∀ n, kernelF s u t w a n = 0

private def kernelOuter (s u t w : R) (v : Fin 8 → R) : Fin 8 → R :=
  (2*t) • star (quaternion 0 u 0 w) v - (2*s) • star h (star (quaternion 0 u 0 w) v)

private def kernelWeight : Fin 8 → R := ![1,2,3,6,1,2,3,6]
private def kernelBasis (n : Fin 8) : Fin 8 → R := fun j => if j = n then 1 else 0

private def kernelMatrix (s u t w : R) (a : Fin 8 → R) : Fin 8 → Fin 8 → R :=
  ![![4*(-(a 1)*s*w - (a 1)*t*u + (a 5)*s*u - (a 5)*t*w), -4*(-(a 0)*s*w - (a 0)*t*u + (a 4)*s*u - (a 4)*t*w), 12*(-(a 3)*s*w + (a 3)*t*u + (a 7)*s*u + (a 7)*t*w), -12*(-(a 2)*s*w + (a 2)*t*u + (a 6)*s*u + (a 6)*t*w), 4*((a 1)*s*u - (a 1)*t*w + (a 5)*s*w + (a 5)*t*u), -4*((a 0)*s*u - (a 0)*t*w + (a 4)*s*w + (a 4)*t*u), 12*((a 3)*s*u + (a 3)*t*w + (a 7)*s*w - (a 7)*t*u), -12*((a 2)*s*u + (a 2)*t*w + (a 6)*s*w - (a 6)*t*u)],
    ![2*(-(a 0)*s*w - (a 0)*t*u + (a 4)*s*u - (a 4)*t*w), -4*(-(a 1)*s*w - (a 1)*t*u + (a 5)*s*u - (a 5)*t*w), 6*(-(a 2)*s*w + (a 2)*t*u + (a 6)*s*u + (a 6)*t*w), -12*(-(a 3)*s*w + (a 3)*t*u + (a 7)*s*u + (a 7)*t*w), 2*((a 0)*s*u - (a 0)*t*w + (a 4)*s*w + (a 4)*t*u), -4*((a 1)*s*u - (a 1)*t*w + (a 5)*s*w + (a 5)*t*u), 6*((a 2)*s*u + (a 2)*t*w + (a 6)*s*w - (a 6)*t*u), -12*((a 3)*s*u + (a 3)*t*w + (a 7)*s*w - (a 7)*t*u)],
    ![4*(-(a 3)*s*w - (a 3)*t*u + (a 7)*s*u - (a 7)*t*w), -4*(-(a 2)*s*w - (a 2)*t*u + (a 6)*s*u - (a 6)*t*w), 4*(-(a 1)*s*w + (a 1)*t*u + (a 5)*s*u + (a 5)*t*w), -4*(-(a 0)*s*w + (a 0)*t*u + (a 4)*s*u + (a 4)*t*w), 4*((a 3)*s*u - (a 3)*t*w + (a 7)*s*w + (a 7)*t*u), -4*((a 2)*s*u - (a 2)*t*w + (a 6)*s*w + (a 6)*t*u), 4*((a 1)*s*u + (a 1)*t*w + (a 5)*s*w - (a 5)*t*u), -4*((a 0)*s*u + (a 0)*t*w + (a 4)*s*w - (a 4)*t*u)],
    ![2*(-(a 2)*s*w - (a 2)*t*u + (a 6)*s*u - (a 6)*t*w), -4*(-(a 3)*s*w - (a 3)*t*u + (a 7)*s*u - (a 7)*t*w), 2*(-(a 0)*s*w + (a 0)*t*u + (a 4)*s*u + (a 4)*t*w), -4*(-(a 1)*s*w + (a 1)*t*u + (a 5)*s*u + (a 5)*t*w), 2*((a 2)*s*u - (a 2)*t*w + (a 6)*s*w + (a 6)*t*u), -4*((a 3)*s*u - (a 3)*t*w + (a 7)*s*w + (a 7)*t*u), 2*((a 0)*s*u + (a 0)*t*w + (a 4)*s*w - (a 4)*t*u), -4*((a 1)*s*u + (a 1)*t*w + (a 5)*s*w - (a 5)*t*u)],
    ![-4*((a 1)*s*u - (a 1)*t*w + (a 5)*s*w + (a 5)*t*u), 4*((a 0)*s*u - (a 0)*t*w + (a 4)*s*w + (a 4)*t*u), -12*((a 3)*s*u + (a 3)*t*w + (a 7)*s*w - (a 7)*t*u), 12*((a 2)*s*u + (a 2)*t*w + (a 6)*s*w - (a 6)*t*u), 4*(-(a 1)*s*w - (a 1)*t*u + (a 5)*s*u - (a 5)*t*w), -4*(-(a 0)*s*w - (a 0)*t*u + (a 4)*s*u - (a 4)*t*w), 12*(-(a 3)*s*w + (a 3)*t*u + (a 7)*s*u + (a 7)*t*w), -12*(-(a 2)*s*w + (a 2)*t*u + (a 6)*s*u + (a 6)*t*w)],
    ![-2*((a 0)*s*u - (a 0)*t*w + (a 4)*s*w + (a 4)*t*u), 4*((a 1)*s*u - (a 1)*t*w + (a 5)*s*w + (a 5)*t*u), -6*((a 2)*s*u + (a 2)*t*w + (a 6)*s*w - (a 6)*t*u), 12*((a 3)*s*u + (a 3)*t*w + (a 7)*s*w - (a 7)*t*u), 2*(-(a 0)*s*w - (a 0)*t*u + (a 4)*s*u - (a 4)*t*w), -4*(-(a 1)*s*w - (a 1)*t*u + (a 5)*s*u - (a 5)*t*w), 6*(-(a 2)*s*w + (a 2)*t*u + (a 6)*s*u + (a 6)*t*w), -12*(-(a 3)*s*w + (a 3)*t*u + (a 7)*s*u + (a 7)*t*w)],
    ![-4*((a 3)*s*u - (a 3)*t*w + (a 7)*s*w + (a 7)*t*u), 4*((a 2)*s*u - (a 2)*t*w + (a 6)*s*w + (a 6)*t*u), -4*((a 1)*s*u + (a 1)*t*w + (a 5)*s*w - (a 5)*t*u), 4*((a 0)*s*u + (a 0)*t*w + (a 4)*s*w - (a 4)*t*u), 4*(-(a 3)*s*w - (a 3)*t*u + (a 7)*s*u - (a 7)*t*w), -4*(-(a 2)*s*w - (a 2)*t*u + (a 6)*s*u - (a 6)*t*w), 4*(-(a 1)*s*w + (a 1)*t*u + (a 5)*s*u + (a 5)*t*w), -4*(-(a 0)*s*w + (a 0)*t*u + (a 4)*s*u + (a 4)*t*w)],
    ![-2*((a 2)*s*u - (a 2)*t*w + (a 6)*s*w + (a 6)*t*u), 4*((a 3)*s*u - (a 3)*t*w + (a 7)*s*w + (a 7)*t*u), -2*((a 0)*s*u + (a 0)*t*w + (a 4)*s*w - (a 4)*t*u), 4*((a 1)*s*u + (a 1)*t*w + (a 5)*s*w - (a 5)*t*u), 2*(-(a 2)*s*w - (a 2)*t*u + (a 6)*s*u - (a 6)*t*w), -4*(-(a 3)*s*w - (a 3)*t*u + (a 7)*s*u - (a 7)*t*w), 2*(-(a 0)*s*w + (a 0)*t*u + (a 4)*s*u + (a 4)*t*w), -4*(-(a 1)*s*w + (a 1)*t*u + (a 5)*s*u + (a 5)*t*w)]]

private def kernelSym (s u t w : R) (a : Fin 8 → R) : Fin 8 → Fin 8 → R :=
  ![![-8*(kernelF s u t w a 6) + 8*(kernelF s u t w a 7), 0, 24*(kernelF s u t w a 2), -24*(kernelF s u t w a 1), 0, -8*(kernelF s u t w a 4) - 8*(kernelF s u t w a 5), -24*(kernelF s u t w a 3), -24*(kernelF s u t w a 0)],
    ![0, 16*(kernelF s u t w a 6) - 16*(kernelF s u t w a 7), 24*(kernelF s u t w a 1), -48*(kernelF s u t w a 2), 8*(kernelF s u t w a 4) + 8*(kernelF s u t w a 5), 0, 24*(kernelF s u t w a 0), 48*(kernelF s u t w a 3)],
    ![24*(kernelF s u t w a 2), 24*(kernelF s u t w a 1), 24*(kernelF s u t w a 6) + 24*(kernelF s u t w a 7), 0, 24*(kernelF s u t w a 3), -24*(kernelF s u t w a 0), 0, -24*(kernelF s u t w a 4) + 24*(kernelF s u t w a 5)],
    ![-24*(kernelF s u t w a 1), -48*(kernelF s u t w a 2), 0, -48*(kernelF s u t w a 6) - 48*(kernelF s u t w a 7), 24*(kernelF s u t w a 0), -48*(kernelF s u t w a 3), 24*(kernelF s u t w a 4) - 24*(kernelF s u t w a 5), 0],
    ![0, 8*(kernelF s u t w a 4) + 8*(kernelF s u t w a 5), 24*(kernelF s u t w a 3), 24*(kernelF s u t w a 0), -8*(kernelF s u t w a 6) + 8*(kernelF s u t w a 7), 0, 24*(kernelF s u t w a 2), -24*(kernelF s u t w a 1)],
    ![-8*(kernelF s u t w a 4) - 8*(kernelF s u t w a 5), 0, -24*(kernelF s u t w a 0), -48*(kernelF s u t w a 3), 0, 16*(kernelF s u t w a 6) - 16*(kernelF s u t w a 7), 24*(kernelF s u t w a 1), -48*(kernelF s u t w a 2)],
    ![-24*(kernelF s u t w a 3), 24*(kernelF s u t w a 0), 0, 24*(kernelF s u t w a 4) - 24*(kernelF s u t w a 5), 24*(kernelF s u t w a 2), 24*(kernelF s u t w a 1), 24*(kernelF s u t w a 6) + 24*(kernelF s u t w a 7), 0],
    ![-24*(kernelF s u t w a 0), 48*(kernelF s u t w a 3), -24*(kernelF s u t w a 4) + 24*(kernelF s u t w a 5), 0, -24*(kernelF s u t w a 1), -48*(kernelF s u t w a 2), 0, -48*(kernelF s u t w a 6) - 48*(kernelF s u t w a 7)]]

private theorem fin8_sum (f : Fin 8 → R) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  simp [Fin.sum_univ_succ]
  ring

private def kernelCore (s u t w : R) (a v : Fin 8 → R) : Fin 8 → R :=
  fun i => ∑ j, kernelMatrix s u t w a i j * v j

private theorem outer_balance_0 (s u t w : R) (v : Fin 8 → R)
    (hb : s^2+t^2=2*(u^2+w^2)) :
    outer (quaternion s u t w) v 0 = kernelOuter s u t w v 0 := by
  simp only [kernelOuter,outer,quaternion,star,octConj,h,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  linear_combination (-(v 4)) * hb

private theorem outer_balance_1 (s u t w : R) (v : Fin 8 → R)
    (hb : s^2+t^2=2*(u^2+w^2)) :
    outer (quaternion s u t w) v 1 = kernelOuter s u t w v 1 := by
  simp only [kernelOuter,outer,quaternion,star,octConj,h,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  linear_combination (-(v 5)) * hb

private theorem outer_balance_2 (s u t w : R) (v : Fin 8 → R)
    (hb : s^2+t^2=2*(u^2+w^2)) :
    outer (quaternion s u t w) v 2 = kernelOuter s u t w v 2 := by
  simp only [kernelOuter,outer,quaternion,star,octConj,h,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  linear_combination ((v 6)) * hb

private theorem outer_balance_3 (s u t w : R) (v : Fin 8 → R)
    (hb : s^2+t^2=2*(u^2+w^2)) :
    outer (quaternion s u t w) v 3 = kernelOuter s u t w v 3 := by
  simp only [kernelOuter,outer,quaternion,star,octConj,h,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  linear_combination ((v 7)) * hb

private theorem outer_balance_4 (s u t w : R) (v : Fin 8 → R)
    (hb : s^2+t^2=2*(u^2+w^2)) :
    outer (quaternion s u t w) v 4 = kernelOuter s u t w v 4 := by
  simp only [kernelOuter,outer,quaternion,star,octConj,h,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  linear_combination ((v 0)) * hb

private theorem outer_balance_5 (s u t w : R) (v : Fin 8 → R)
    (hb : s^2+t^2=2*(u^2+w^2)) :
    outer (quaternion s u t w) v 5 = kernelOuter s u t w v 5 := by
  simp only [kernelOuter,outer,quaternion,star,octConj,h,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  linear_combination ((v 1)) * hb

private theorem outer_balance_6 (s u t w : R) (v : Fin 8 → R)
    (hb : s^2+t^2=2*(u^2+w^2)) :
    outer (quaternion s u t w) v 6 = kernelOuter s u t w v 6 := by
  simp only [kernelOuter,outer,quaternion,star,octConj,h,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  linear_combination (-(v 2)) * hb

private theorem outer_balance_7 (s u t w : R) (v : Fin 8 → R)
    (hb : s^2+t^2=2*(u^2+w^2)) :
    outer (quaternion s u t w) v 7 = kernelOuter s u t w v 7 := by
  simp only [kernelOuter,outer,quaternion,star,octConj,h,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  linear_combination (-(v 3)) * hb

private theorem outer_balanced (s u t w : R) (v : Fin 8 → R)
    (hb : s^2+t^2=2*(u^2+w^2)) : outer (quaternion s u t w) v = kernelOuter s u t w v := by
  funext n
  fin_cases n
  · exact outer_balance_0 s u t w v hb
  · exact outer_balance_1 s u t w v hb
  · exact outer_balance_2 s u t w v hb
  · exact outer_balance_3 s u t w v hb
  · exact outer_balance_4 s u t w v hb
  · exact outer_balance_5 s u t w v hb
  · exact outer_balance_6 s u t w v hb
  · exact outer_balance_7 s u t w v hb

private theorem core_matrix_0 (s u t w : R) (a v : Fin 8 → R) :
    (-fieldMul a (fieldConj (kernelOuter s u t w v))) 0 = kernelCore s u t w a v 0 := by
  simp only [kernelOuter,kernelCore,kernelMatrix,quaternion,star,h,fieldMul,fieldConj,
    Pi.neg_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,fin8_sum,zero_mul,mul_zero,add_zero,zero_add,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue,
    add_zero]
  ring

private theorem core_matrix_1 (s u t w : R) (a v : Fin 8 → R) :
    (-fieldMul a (fieldConj (kernelOuter s u t w v))) 1 = kernelCore s u t w a v 1 := by
  simp only [kernelOuter,kernelCore,kernelMatrix,quaternion,star,h,fieldMul,fieldConj,
    Pi.neg_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,fin8_sum,zero_mul,mul_zero,add_zero,zero_add,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue,
    add_zero]
  ring

private theorem core_matrix_2 (s u t w : R) (a v : Fin 8 → R) :
    (-fieldMul a (fieldConj (kernelOuter s u t w v))) 2 = kernelCore s u t w a v 2 := by
  simp only [kernelOuter,kernelCore,kernelMatrix,quaternion,star,h,fieldMul,fieldConj,
    Pi.neg_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,fin8_sum,zero_mul,mul_zero,add_zero,zero_add,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue,
    add_zero]
  ring

private theorem core_matrix_3 (s u t w : R) (a v : Fin 8 → R) :
    (-fieldMul a (fieldConj (kernelOuter s u t w v))) 3 = kernelCore s u t w a v 3 := by
  simp only [kernelOuter,kernelCore,kernelMatrix,quaternion,star,h,fieldMul,fieldConj,
    Pi.neg_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,fin8_sum,zero_mul,mul_zero,add_zero,zero_add,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue,
    add_zero]
  ring

private theorem core_matrix_4 (s u t w : R) (a v : Fin 8 → R) :
    (-fieldMul a (fieldConj (kernelOuter s u t w v))) 4 = kernelCore s u t w a v 4 := by
  simp only [kernelOuter,kernelCore,kernelMatrix,quaternion,star,h,fieldMul,fieldConj,
    Pi.neg_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,fin8_sum,zero_mul,mul_zero,add_zero,zero_add,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue,
    add_zero]
  ring

private theorem core_matrix_5 (s u t w : R) (a v : Fin 8 → R) :
    (-fieldMul a (fieldConj (kernelOuter s u t w v))) 5 = kernelCore s u t w a v 5 := by
  simp only [kernelOuter,kernelCore,kernelMatrix,quaternion,star,h,fieldMul,fieldConj,
    Pi.neg_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,fin8_sum,zero_mul,mul_zero,add_zero,zero_add,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue,
    add_zero]
  ring

private theorem core_matrix_6 (s u t w : R) (a v : Fin 8 → R) :
    (-fieldMul a (fieldConj (kernelOuter s u t w v))) 6 = kernelCore s u t w a v 6 := by
  simp only [kernelOuter,kernelCore,kernelMatrix,quaternion,star,h,fieldMul,fieldConj,
    Pi.neg_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,fin8_sum,zero_mul,mul_zero,add_zero,zero_add,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue,
    add_zero]
  ring

private theorem core_matrix_7 (s u t w : R) (a v : Fin 8 → R) :
    (-fieldMul a (fieldConj (kernelOuter s u t w v))) 7 = kernelCore s u t w a v 7 := by
  simp only [kernelOuter,kernelCore,kernelMatrix,quaternion,star,h,fieldMul,fieldConj,
    Pi.neg_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,fin8_sum,zero_mul,mul_zero,add_zero,zero_add,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue,
    add_zero]
  ring

theorem rawConjugateOperator_balanced (s u t w : R) (a v : Fin 8 → R)
    (hb : s^2+t^2=2*(u^2+w^2)) :
    rawConjugateOperator (quaternion s u t w) a v = kernelCore s u t w a v := by
  unfold rawConjugateOperator
  rw [outer_balanced s u t w v hb]
  funext n
  fin_cases n
  · exact core_matrix_0 s u t w a v
  · exact core_matrix_1 s u t w a v
  · exact core_matrix_2 s u t w a v
  · exact core_matrix_3 s u t w a v
  · exact core_matrix_4 s u t w a v
  · exact core_matrix_5 s u t w a v
  · exact core_matrix_6 s u t w a v
  · exact core_matrix_7 s u t w a v

private theorem matrix_sym_0 (s u t w : R) (a : Fin 8 → R) (j : Fin 8) :
    kernelWeight 0 * kernelMatrix s u t w a 0 j +
      kernelWeight j * kernelMatrix s u t w a j 0 = kernelSym s u t w a 0 j := by
  fin_cases j <;>
    simp only [kernelWeight,kernelMatrix,kernelSym,kernelF,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val,Fin.reduceFinMk,Fin.isValue] <;> ring

private theorem matrix_sym_1 (s u t w : R) (a : Fin 8 → R) (j : Fin 8) :
    kernelWeight 1 * kernelMatrix s u t w a 1 j +
      kernelWeight j * kernelMatrix s u t w a j 1 = kernelSym s u t w a 1 j := by
  fin_cases j <;>
    simp only [kernelWeight,kernelMatrix,kernelSym,kernelF,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val,Fin.reduceFinMk,Fin.isValue] <;> ring

private theorem matrix_sym_2 (s u t w : R) (a : Fin 8 → R) (j : Fin 8) :
    kernelWeight 2 * kernelMatrix s u t w a 2 j +
      kernelWeight j * kernelMatrix s u t w a j 2 = kernelSym s u t w a 2 j := by
  fin_cases j <;>
    simp only [kernelWeight,kernelMatrix,kernelSym,kernelF,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val,Fin.reduceFinMk,Fin.isValue] <;> ring

private theorem matrix_sym_3 (s u t w : R) (a : Fin 8 → R) (j : Fin 8) :
    kernelWeight 3 * kernelMatrix s u t w a 3 j +
      kernelWeight j * kernelMatrix s u t w a j 3 = kernelSym s u t w a 3 j := by
  fin_cases j <;>
    simp only [kernelWeight,kernelMatrix,kernelSym,kernelF,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val,Fin.reduceFinMk,Fin.isValue] <;> ring

private theorem matrix_sym_4 (s u t w : R) (a : Fin 8 → R) (j : Fin 8) :
    kernelWeight 4 * kernelMatrix s u t w a 4 j +
      kernelWeight j * kernelMatrix s u t w a j 4 = kernelSym s u t w a 4 j := by
  fin_cases j <;>
    simp only [kernelWeight,kernelMatrix,kernelSym,kernelF,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val,Fin.reduceFinMk,Fin.isValue] <;> ring

private theorem matrix_sym_5 (s u t w : R) (a : Fin 8 → R) (j : Fin 8) :
    kernelWeight 5 * kernelMatrix s u t w a 5 j +
      kernelWeight j * kernelMatrix s u t w a j 5 = kernelSym s u t w a 5 j := by
  fin_cases j <;>
    simp only [kernelWeight,kernelMatrix,kernelSym,kernelF,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val,Fin.reduceFinMk,Fin.isValue] <;> ring

private theorem matrix_sym_6 (s u t w : R) (a : Fin 8 → R) (j : Fin 8) :
    kernelWeight 6 * kernelMatrix s u t w a 6 j +
      kernelWeight j * kernelMatrix s u t w a j 6 = kernelSym s u t w a 6 j := by
  fin_cases j <;>
    simp only [kernelWeight,kernelMatrix,kernelSym,kernelF,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val,Fin.reduceFinMk,Fin.isValue] <;> ring

private theorem matrix_sym_7 (s u t w : R) (a : Fin 8 → R) (j : Fin 8) :
    kernelWeight 7 * kernelMatrix s u t w a 7 j +
      kernelWeight j * kernelMatrix s u t w a j 7 = kernelSym s u t w a 7 j := by
  fin_cases j <;>
    simp only [kernelWeight,kernelMatrix,kernelSym,kernelF,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val,Fin.reduceFinMk,Fin.isValue] <;> ring

private theorem matrix_sym (s u t w : R) (a : Fin 8 → R) (i j : Fin 8) :
    kernelWeight i * kernelMatrix s u t w a i j +
      kernelWeight j * kernelMatrix s u t w a j i = kernelSym s u t w a i j := by
  fin_cases i
  · exact matrix_sym_0 s u t w a j
  · exact matrix_sym_1 s u t w a j
  · exact matrix_sym_2 s u t w a j
  · exact matrix_sym_3 s u t w a j
  · exact matrix_sym_4 s u t w a j
  · exact matrix_sym_5 s u t w a j
  · exact matrix_sym_6 s u t w a j
  · exact matrix_sym_7 s u t w a j

private theorem inner_sum (v z : Fin 8 → R) :
    weightedInner v z = ∑ i, kernelWeight i * v i * z i := by
  simp [weightedInner,kernelWeight,Fin.sum_univ_succ]
  ring

private theorem core_symmetric_formula (s u t w : R) (a v z : Fin 8 → R) :
    weightedInner (kernelCore s u t w a v) z + weightedInner v (kernelCore s u t w a z) =
      ∑ i, ∑ j, v i * z j * kernelSym s u t w a i j := by
  simp only [inner_sum,kernelCore,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm (f := fun i j => kernelWeight i * (kernelMatrix s u t w a i j * v j) * z i)]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← matrix_sym]
  ring

private theorem core_basis (s u t w : R) (a : Fin 8 → R) (i j : Fin 8) :
    weightedInner (kernelCore s u t w a (kernelBasis i)) (kernelBasis j) +
      weightedInner (kernelBasis i) (kernelCore s u t w a (kernelBasis j)) =
      kernelSym s u t w a i j := by
  rw [core_symmetric_formula]
  simp [kernelBasis]

private theorem kernelSym_zero (s u t w : R) (a : Fin 8 → R)
    (hf : kernelConstraints s u t w a) (i j : Fin 8) : kernelSym s u t w a i j = 0 := by
  change ∀ n, kernelF s u t w a n = 0 at hf
  simp only [kernelSym,hf]
  fin_cases i <;> fin_cases j <;> norm_num

section Field
variable {K : Type*} [Field K] [CharZero K]

private theorem core_scalar_iff (s u t w : K) (a : Fin 8 → K) :
    ScalarSymmetric (kernelCore s u t w a) ↔ kernelConstraints s u t w a := by
  constructor
  · rintro ⟨c,hc⟩
    have h00 := hc (kernelBasis 0) (kernelBasis 0)
    have h11 := hc (kernelBasis 1) (kernelBasis 1)
    have h22 := hc (kernelBasis 2) (kernelBasis 2)
    have h02 := hc (kernelBasis 0) (kernelBasis 2)
    have h03 := hc (kernelBasis 0) (kernelBasis 3)
    have h05 := hc (kernelBasis 0) (kernelBasis 5)
    have h06 := hc (kernelBasis 0) (kernelBasis 6)
    have h07 := hc (kernelBasis 0) (kernelBasis 7)
    have h27 := hc (kernelBasis 2) (kernelBasis 7)
    rw [core_basis] at h00 h11 h22 h02 h03 h05 h06 h07 h27
    norm_num [kernelSym,weightedInner,kernelBasis,Fin.ext_iff,Matrix.cons_val,Fin.reduceFinMk] at h00 h11 h22 h02 h03 h05 h06 h07 h27
    change -(8*kernelF s u t w a 6) + 8*kernelF s u t w a 7 = c at h00
    change 16*kernelF s u t w a 6 - 16*kernelF s u t w a 7 = c*2 at h11
    change 24*kernelF s u t w a 6 + 24*kernelF s u t w a 7 = c*3 at h22
    change 24*kernelF s u t w a 2 = 0 at h02
    change -(24*kernelF s u t w a 1) = 0 at h03
    change -(8*kernelF s u t w a 4) - 8*kernelF s u t w a 5 = 0 at h05
    change -(24*kernelF s u t w a 3) = 0 at h06
    change -(24*kernelF s u t w a 0) = 0 at h07
    change -(24*kernelF s u t w a 4) + 24*kernelF s u t w a 5 = 0 at h27
    have hz : c = 0 := by linear_combination (-1/2:K)*h00 + (-1/4:K)*h11
    simp only [hz,zero_mul] at h00 h11 h22
    intro n
    fin_cases n
    · change kernelF s u t w a 0 = 0
      linear_combination (-1/24:K)*h07
    · change kernelF s u t w a 1 = 0
      linear_combination (-1/24:K)*h03
    · change kernelF s u t w a 2 = 0
      linear_combination (1/24:K)*h02
    · change kernelF s u t w a 3 = 0
      linear_combination (-1/24:K)*h06
    · change kernelF s u t w a 4 = 0
      linear_combination (-1/16:K)*h05 + (-1/48:K)*h27
    · change kernelF s u t w a 5 = 0
      linear_combination (-1/16:K)*h05 + (1/48:K)*h27
    · change kernelF s u t w a 6 = 0
      linear_combination (-1/16:K)*h00 + (1/48:K)*h22
    · change kernelF s u t w a 7 = 0
      linear_combination (1/16:K)*h00 + (1/48:K)*h22
  · intro hf
    refine ⟨0,?_⟩
    intro v z
    rw [core_symmetric_formula]
    simp [kernelSym_zero s u t w a hf]

/-- Complete actual-table kernel criterion. No nonzero-coordinate assumptions are needed. -/
theorem raw_scalar_iff_constraints (s u t w : K) (a : Fin 8 → K)
    (hb : s^2+t^2=2*(u^2+w^2)) :
    ScalarSymmetric (rawConjugateOperator (quaternion s u t w) a) ↔
      kernelConstraints s u t w a := by
  have he : rawConjugateOperator (quaternion s u t w) a = kernelCore s u t w a := by
    funext v
    exact rawConjugateOperator_balanced s u t w a v hb
  rw [he]
  exact core_scalar_iff s u t w a

omit [CharZero K] in
/-- The full kernel is skew-adjoint, including its zero multiplier. -/
theorem raw_kernel_skew (s u t w : K) (a v z : Fin 8 → K)
    (hb : s^2+t^2=2*(u^2+w^2)) (hf : kernelConstraints s u t w a) :
    weightedInner (rawConjugateOperator (quaternion s u t w) a v) z +
      weightedInner v (rawConjugateOperator (quaternion s u t w) a z) = 0 := by
  rw [rawConjugateOperator_balanced s u t w a v hb,
    rawConjugateOperator_balanced s u t w a z hb,core_symmetric_formula]
  simp [kernelSym_zero s u t w a hf]

noncomputable def normalizedConjugateOperator (b a v : Fin 8 → K) : Fin 8 → K :=
  (normSq b)⁻¹ • rawConjugateOperator b a v

omit [CharZero K] in
private theorem weightedInner_smul_left (r : K) (v z : Fin 8 → K) :
    weightedInner (r • v) z = r * weightedInner v z := by
  rw [weightedInner_comm,weightedInner_smul_right,weightedInner_comm z v]

omit [CharZero K] in
private theorem scalar_smul_iff (r : K) (hr : r ≠ 0) (T : (Fin 8 → K) → (Fin 8 → K)) :
    ScalarSymmetric (fun v => r • T v) ↔ ScalarSymmetric T := by
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨c/r,?_⟩
    intro v z
    have hh := hc v z
    rw [weightedInner_smul_left,weightedInner_smul_right,← mul_add] at hh
    apply (mul_left_cancel₀ hr)
    rw [hh]
    field_simp
  · rintro ⟨c,hc⟩
    refine ⟨r*c,?_⟩
    intro v z
    rw [weightedInner_smul_left,weightedInner_smul_right,← mul_add,hc]
    ring

/-- Normalized actual operator criterion over every characteristic-zero field. -/
theorem actual_scalar_iff_constraints (s u t w : K) (a : Fin 8 → K)
    (hb : s^2+t^2=2*(u^2+w^2)) (hU : u^2+w^2 ≠ 0) :
    ScalarSymmetric (normalizedConjugateOperator (quaternion s u t w) a) ↔
      kernelConstraints s u t w a := by
  have hq : normSq (quaternion s u t w) ≠ 0 := by
    rw [normSq_quaternion,hb]
    have hn : 2*(u^2+w^2)+2*(u^2+w^2)=4*(u^2+w^2) := by ring
    rw [hn]
    exact mul_ne_zero (by norm_num) hU
  exact (scalar_smul_iff _ (inv_ne_zero hq) _).trans (raw_scalar_iff_constraints s u t w a hb)


omit [CharZero K] in
theorem actual_kernel_skew (s u t w : K) (a v z : Fin 8 → K)
    (hb : s^2+t^2=2*(u^2+w^2)) (hf : kernelConstraints s u t w a) :
    weightedInner (normalizedConjugateOperator (quaternion s u t w) a v) z +
      weightedInner v (normalizedConjugateOperator (quaternion s u t w) a z) = 0 := by
  unfold normalizedConjugateOperator
  rw [weightedInner_smul_left,weightedInner_smul_right,← mul_add,raw_kernel_skew s u t w a v z hb hf,mul_zero]

omit [CharZero K] in
private theorem raw_outer_unit (b a : Fin 8 → K) :
    rawConjugateOperator b a (outer b ![1,0,0,0,0,0,0,0]) = (normSq b)^2 • a := by
  unfold rawConjugateOperator
  rw [outer_square]
  funext n
  fin_cases n <;>
    simp [fieldMul,fieldConj,Pi.smul_apply,smul_eq_mul] <;> ring

/-- Only the zero multiplier gives a scalar operator in this component. -/
theorem actual_scalar_operator_zero (s u t w c : K) (a : Fin 8 → K)
    (hb : s^2+t^2=2*(u^2+w^2)) (hU : u^2+w^2 ≠ 0)
    (hT : ∀ v, normalizedConjugateOperator (quaternion s u t w) a v = c • v) :
    c = 0 ∧ a = 0 := by
  have hsym : ScalarSymmetric (normalizedConjugateOperator (quaternion s u t w) a) := by
    refine ⟨2*c,?_⟩
    intro v z
    rw [hT v,hT z,weightedInner_smul_left,weightedInner_smul_right]
    ring
  have hf := (actual_scalar_iff_constraints s u t w a hb hU).mp hsym
  have hh := actual_kernel_skew s u t w a ![1,0,0,0,0,0,0,0] ![1,0,0,0,0,0,0,0] hb hf
  rw [hT _,weightedInner_smul_left,weightedInner_smul_right] at hh
  have he : weightedInner (![1,0,0,0,0,0,0,0] : Fin 8 → K) ![1,0,0,0,0,0,0,0] = 1 := by
    change 1*1+2*0*0+3*0*0+6*0*0+0*0+2*0*0+3*0*0+6*0*0=(1:K)
    ring
  rw [he] at hh
  have hc : c = 0 := by linear_combination (1/2:K)*hh
  have hq : normSq (quaternion s u t w) ≠ 0 := by
    rw [normSq_quaternion,hb]
    have hn : 2*(u^2+w^2)+2*(u^2+w^2)=4*(u^2+w^2) := by ring
    rw [hn]
    exact mul_ne_zero (by norm_num) hU
  have hz := hT (outer (quaternion s u t w) ![1,0,0,0,0,0,0,0])
  rw [hc,zero_smul] at hz
  unfold normalizedConjugateOperator at hz
  rw [raw_outer_unit,smul_smul] at hz
  have hn : (normSq (quaternion s u t w))⁻¹ * normSq (quaternion s u t w)^2 ≠ 0 :=
    mul_ne_zero (inv_ne_zero hq) (pow_ne_zero _ hq)
  exact ⟨hc,(smul_eq_zero.mp hz).resolve_left hn⟩

end Field

end DesertOctavian.V138
