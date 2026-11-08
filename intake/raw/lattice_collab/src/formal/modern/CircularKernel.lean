import BoundaryKernel
import BalancedPlane

namespace DesertOctavian.V143
open V134 V138 V133
variable {R : Type*} [CommRing R]

/-- Literal unnormalized identity-Galois inverse numerator; no field conjugation. -/
def rawIdentityOperator (b a v : Fin 8 → R) : Fin 8 → R :=
  -fieldMul a (outer b v)

/-- The eight actual identity-component equations, retaining zero u or w. -/
def identityF (s u t w : R) (a : Fin 8 → R) : Fin 8 → R :=
  ![t*(u*a 2-w*a 6),t*(w*a 2+u*a 6),
    s*(w*a 3+u*a 7),s*(u*a 3-w*a 7),
    s*(w*a 1+u*a 5),t*(u*a 1-w*a 5),
    s*(u*a 1-w*a 5),t*(w*a 1+u*a 5)]

def identityConstraints (s u t w : R) (a : Fin 8 → R) : Prop :=
  ∀ n, identityF s u t w a n = 0

private def kernelOuter (s u t w : R) (v : Fin 8 → R) : Fin 8 → R :=
  (2*t) • star (quaternion 0 u 0 w) v - (2*s) • star h (star (quaternion 0 u 0 w) v)

private def kernelWeight : Fin 8 → R := ![1,2,3,6,1,2,3,6]
private def kernelBasis (n : Fin 8) : Fin 8 → R := fun j => if j = n then 1 else 0

private def kernelMatrix (s u t w : R) (a : Fin 8 → R) : Fin 8 → Fin 8 → R :=
  ![![-4*((a 1)*s*w + (a 1)*t*u + (a 5)*s*u - (a 5)*t*w), 4*((a 0)*s*w + (a 0)*t*u + (a 4)*s*u - (a 4)*t*w), -12*((a 3)*s*w - (a 3)*t*u + (a 7)*s*u + (a 7)*t*w), 12*((a 2)*s*w - (a 2)*t*u + (a 6)*s*u + (a 6)*t*w), 4*((a 1)*s*u - (a 1)*t*w - (a 5)*s*w - (a 5)*t*u), -4*((a 0)*s*u - (a 0)*t*w - (a 4)*s*w - (a 4)*t*u), 12*((a 3)*s*u + (a 3)*t*w - (a 7)*s*w + (a 7)*t*u), -12*((a 2)*s*u + (a 2)*t*w - (a 6)*s*w + (a 6)*t*u)],
    ![-2*((a 0)*s*w + (a 0)*t*u + (a 4)*s*u - (a 4)*t*w), 4*((a 1)*s*w + (a 1)*t*u + (a 5)*s*u - (a 5)*t*w), -6*((a 2)*s*w - (a 2)*t*u + (a 6)*s*u + (a 6)*t*w), 12*((a 3)*s*w - (a 3)*t*u + (a 7)*s*u + (a 7)*t*w), 2*((a 0)*s*u - (a 0)*t*w - (a 4)*s*w - (a 4)*t*u), -4*((a 1)*s*u - (a 1)*t*w - (a 5)*s*w - (a 5)*t*u), 6*((a 2)*s*u + (a 2)*t*w - (a 6)*s*w + (a 6)*t*u), -12*((a 3)*s*u + (a 3)*t*w - (a 7)*s*w + (a 7)*t*u)],
    ![-4*((a 3)*s*w + (a 3)*t*u + (a 7)*s*u - (a 7)*t*w), 4*((a 2)*s*w + (a 2)*t*u + (a 6)*s*u - (a 6)*t*w), -4*((a 1)*s*w - (a 1)*t*u + (a 5)*s*u + (a 5)*t*w), 4*((a 0)*s*w - (a 0)*t*u + (a 4)*s*u + (a 4)*t*w), 4*((a 3)*s*u - (a 3)*t*w - (a 7)*s*w - (a 7)*t*u), -4*((a 2)*s*u - (a 2)*t*w - (a 6)*s*w - (a 6)*t*u), 4*((a 1)*s*u + (a 1)*t*w - (a 5)*s*w + (a 5)*t*u), -4*((a 0)*s*u + (a 0)*t*w - (a 4)*s*w + (a 4)*t*u)],
    ![-2*((a 2)*s*w + (a 2)*t*u + (a 6)*s*u - (a 6)*t*w), 4*((a 3)*s*w + (a 3)*t*u + (a 7)*s*u - (a 7)*t*w), -2*((a 0)*s*w - (a 0)*t*u + (a 4)*s*u + (a 4)*t*w), 4*((a 1)*s*w - (a 1)*t*u + (a 5)*s*u + (a 5)*t*w), 2*((a 2)*s*u - (a 2)*t*w - (a 6)*s*w - (a 6)*t*u), -4*((a 3)*s*u - (a 3)*t*w - (a 7)*s*w - (a 7)*t*u), 2*((a 0)*s*u + (a 0)*t*w - (a 4)*s*w + (a 4)*t*u), -4*((a 1)*s*u + (a 1)*t*w - (a 5)*s*w + (a 5)*t*u)],
    ![4*((a 1)*s*u - (a 1)*t*w - (a 5)*s*w - (a 5)*t*u), -4*((a 0)*s*u - (a 0)*t*w - (a 4)*s*w - (a 4)*t*u), 12*((a 3)*s*u + (a 3)*t*w - (a 7)*s*w + (a 7)*t*u), -12*((a 2)*s*u + (a 2)*t*w - (a 6)*s*w + (a 6)*t*u), 4*((a 1)*s*w + (a 1)*t*u + (a 5)*s*u - (a 5)*t*w), -4*((a 0)*s*w + (a 0)*t*u + (a 4)*s*u - (a 4)*t*w), 12*((a 3)*s*w - (a 3)*t*u + (a 7)*s*u + (a 7)*t*w), -12*((a 2)*s*w - (a 2)*t*u + (a 6)*s*u + (a 6)*t*w)],
    ![2*((a 0)*s*u - (a 0)*t*w - (a 4)*s*w - (a 4)*t*u), -4*((a 1)*s*u - (a 1)*t*w - (a 5)*s*w - (a 5)*t*u), 6*((a 2)*s*u + (a 2)*t*w - (a 6)*s*w + (a 6)*t*u), -12*((a 3)*s*u + (a 3)*t*w - (a 7)*s*w + (a 7)*t*u), 2*((a 0)*s*w + (a 0)*t*u + (a 4)*s*u - (a 4)*t*w), -4*((a 1)*s*w + (a 1)*t*u + (a 5)*s*u - (a 5)*t*w), 6*((a 2)*s*w - (a 2)*t*u + (a 6)*s*u + (a 6)*t*w), -12*((a 3)*s*w - (a 3)*t*u + (a 7)*s*u + (a 7)*t*w)],
    ![4*((a 3)*s*u - (a 3)*t*w - (a 7)*s*w - (a 7)*t*u), -4*((a 2)*s*u - (a 2)*t*w - (a 6)*s*w - (a 6)*t*u), 4*((a 1)*s*u + (a 1)*t*w - (a 5)*s*w + (a 5)*t*u), -4*((a 0)*s*u + (a 0)*t*w - (a 4)*s*w + (a 4)*t*u), 4*((a 3)*s*w + (a 3)*t*u + (a 7)*s*u - (a 7)*t*w), -4*((a 2)*s*w + (a 2)*t*u + (a 6)*s*u - (a 6)*t*w), 4*((a 1)*s*w - (a 1)*t*u + (a 5)*s*u + (a 5)*t*w), -4*((a 0)*s*w - (a 0)*t*u + (a 4)*s*u + (a 4)*t*w)],
    ![2*((a 2)*s*u - (a 2)*t*w - (a 6)*s*w - (a 6)*t*u), -4*((a 3)*s*u - (a 3)*t*w - (a 7)*s*w - (a 7)*t*u), 2*((a 0)*s*u + (a 0)*t*w - (a 4)*s*w + (a 4)*t*u), -4*((a 1)*s*u + (a 1)*t*w - (a 5)*s*w + (a 5)*t*u), 2*((a 2)*s*w + (a 2)*t*u + (a 6)*s*u - (a 6)*t*w), -4*((a 3)*s*w + (a 3)*t*u + (a 7)*s*u - (a 7)*t*w), 2*((a 0)*s*w - (a 0)*t*u + (a 4)*s*u + (a 4)*t*w), -4*((a 1)*s*w - (a 1)*t*u + (a 5)*s*u + (a 5)*t*w)]]

private def kernelSym (s u t w : R) (a : Fin 8 → R) : Fin 8 → Fin 8 → R :=
  ![![-8*((identityF s u t w a 4) + (identityF s u t w a 5)), 0, -24*(identityF s u t w a 2), -24*(identityF s u t w a 0), 8*((identityF s u t w a 6) - (identityF s u t w a 7)), 0, 24*(identityF s u t w a 3), -24*(identityF s u t w a 1)],
    ![0, 16*((identityF s u t w a 4) + (identityF s u t w a 5)), 24*(identityF s u t w a 0), 48*(identityF s u t w a 2), 0, -16*((identityF s u t w a 6) - (identityF s u t w a 7)), 24*(identityF s u t w a 1), -48*(identityF s u t w a 3)],
    ![-24*(identityF s u t w a 2), 24*(identityF s u t w a 0), -24*((identityF s u t w a 4) - (identityF s u t w a 5)), 0, 24*(identityF s u t w a 3), 24*(identityF s u t w a 1), 24*((identityF s u t w a 6) + (identityF s u t w a 7)), 0],
    ![-24*(identityF s u t w a 0), 48*(identityF s u t w a 2), 0, 48*((identityF s u t w a 4) - (identityF s u t w a 5)), -24*(identityF s u t w a 1), -48*(identityF s u t w a 3), 0, -48*((identityF s u t w a 6) + (identityF s u t w a 7))],
    ![8*((identityF s u t w a 6) - (identityF s u t w a 7)), 0, 24*(identityF s u t w a 3), -24*(identityF s u t w a 1), 8*((identityF s u t w a 4) + (identityF s u t w a 5)), 0, 24*(identityF s u t w a 2), 24*(identityF s u t w a 0)],
    ![0, -16*((identityF s u t w a 6) - (identityF s u t w a 7)), 24*(identityF s u t w a 1), -48*(identityF s u t w a 3), 0, -16*((identityF s u t w a 4) + (identityF s u t w a 5)), -24*(identityF s u t w a 0), -48*(identityF s u t w a 2)],
    ![24*(identityF s u t w a 3), 24*(identityF s u t w a 1), 24*((identityF s u t w a 6) + (identityF s u t w a 7)), 0, 24*(identityF s u t w a 2), -24*(identityF s u t w a 0), 24*((identityF s u t w a 4) - (identityF s u t w a 5)), 0],
    ![-24*(identityF s u t w a 1), -48*(identityF s u t w a 3), 0, -48*((identityF s u t w a 6) + (identityF s u t w a 7)), 24*(identityF s u t w a 0), -48*(identityF s u t w a 2), 0, -48*((identityF s u t w a 4) - (identityF s u t w a 5))]]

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
    (-fieldMul a (kernelOuter s u t w v)) 0 = kernelCore s u t w a v 0 := by
  simp only [kernelOuter,kernelCore,kernelMatrix,quaternion,star,h,fieldMul,
    Pi.neg_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,fin8_sum,zero_mul,mul_zero,add_zero,zero_add,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue,
    add_zero]
  ring

private theorem core_matrix_1 (s u t w : R) (a v : Fin 8 → R) :
    (-fieldMul a (kernelOuter s u t w v)) 1 = kernelCore s u t w a v 1 := by
  simp only [kernelOuter,kernelCore,kernelMatrix,quaternion,star,h,fieldMul,
    Pi.neg_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,fin8_sum,zero_mul,mul_zero,add_zero,zero_add,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue,
    add_zero]
  ring

private theorem core_matrix_2 (s u t w : R) (a v : Fin 8 → R) :
    (-fieldMul a (kernelOuter s u t w v)) 2 = kernelCore s u t w a v 2 := by
  simp only [kernelOuter,kernelCore,kernelMatrix,quaternion,star,h,fieldMul,
    Pi.neg_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,fin8_sum,zero_mul,mul_zero,add_zero,zero_add,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue,
    add_zero]
  ring

private theorem core_matrix_3 (s u t w : R) (a v : Fin 8 → R) :
    (-fieldMul a (kernelOuter s u t w v)) 3 = kernelCore s u t w a v 3 := by
  simp only [kernelOuter,kernelCore,kernelMatrix,quaternion,star,h,fieldMul,
    Pi.neg_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,fin8_sum,zero_mul,mul_zero,add_zero,zero_add,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue,
    add_zero]
  ring

private theorem core_matrix_4 (s u t w : R) (a v : Fin 8 → R) :
    (-fieldMul a (kernelOuter s u t w v)) 4 = kernelCore s u t w a v 4 := by
  simp only [kernelOuter,kernelCore,kernelMatrix,quaternion,star,h,fieldMul,
    Pi.neg_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,fin8_sum,zero_mul,mul_zero,add_zero,zero_add,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue,
    add_zero]
  ring

private theorem core_matrix_5 (s u t w : R) (a v : Fin 8 → R) :
    (-fieldMul a (kernelOuter s u t w v)) 5 = kernelCore s u t w a v 5 := by
  simp only [kernelOuter,kernelCore,kernelMatrix,quaternion,star,h,fieldMul,
    Pi.neg_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,fin8_sum,zero_mul,mul_zero,add_zero,zero_add,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue,
    add_zero]
  ring

private theorem core_matrix_6 (s u t w : R) (a v : Fin 8 → R) :
    (-fieldMul a (kernelOuter s u t w v)) 6 = kernelCore s u t w a v 6 := by
  simp only [kernelOuter,kernelCore,kernelMatrix,quaternion,star,h,fieldMul,
    Pi.neg_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,fin8_sum,zero_mul,mul_zero,add_zero,zero_add,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue,
    add_zero]
  ring

private theorem core_matrix_7 (s u t w : R) (a v : Fin 8 → R) :
    (-fieldMul a (kernelOuter s u t w v)) 7 = kernelCore s u t w a v 7 := by
  simp only [kernelOuter,kernelCore,kernelMatrix,quaternion,star,h,fieldMul,
    Pi.neg_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,fin8_sum,zero_mul,mul_zero,add_zero,zero_add,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue,
    add_zero]
  ring

theorem rawIdentityOperator_balanced (s u t w : R) (a v : Fin 8 → R)
    (hb : s^2+t^2=2*(u^2+w^2)) :
    rawIdentityOperator (quaternion s u t w) a v = kernelCore s u t w a v := by
  unfold rawIdentityOperator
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
    simp only [kernelWeight,kernelMatrix,kernelSym,identityF,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val,Fin.reduceFinMk,Fin.isValue] <;> ring

private theorem matrix_sym_1 (s u t w : R) (a : Fin 8 → R) (j : Fin 8) :
    kernelWeight 1 * kernelMatrix s u t w a 1 j +
      kernelWeight j * kernelMatrix s u t w a j 1 = kernelSym s u t w a 1 j := by
  fin_cases j <;>
    simp only [kernelWeight,kernelMatrix,kernelSym,identityF,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val,Fin.reduceFinMk,Fin.isValue] <;> ring

private theorem matrix_sym_2 (s u t w : R) (a : Fin 8 → R) (j : Fin 8) :
    kernelWeight 2 * kernelMatrix s u t w a 2 j +
      kernelWeight j * kernelMatrix s u t w a j 2 = kernelSym s u t w a 2 j := by
  fin_cases j <;>
    simp only [kernelWeight,kernelMatrix,kernelSym,identityF,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val,Fin.reduceFinMk,Fin.isValue] <;> ring

private theorem matrix_sym_3 (s u t w : R) (a : Fin 8 → R) (j : Fin 8) :
    kernelWeight 3 * kernelMatrix s u t w a 3 j +
      kernelWeight j * kernelMatrix s u t w a j 3 = kernelSym s u t w a 3 j := by
  fin_cases j <;>
    simp only [kernelWeight,kernelMatrix,kernelSym,identityF,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val,Fin.reduceFinMk,Fin.isValue] <;> ring

private theorem matrix_sym_4 (s u t w : R) (a : Fin 8 → R) (j : Fin 8) :
    kernelWeight 4 * kernelMatrix s u t w a 4 j +
      kernelWeight j * kernelMatrix s u t w a j 4 = kernelSym s u t w a 4 j := by
  fin_cases j <;>
    simp only [kernelWeight,kernelMatrix,kernelSym,identityF,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val,Fin.reduceFinMk,Fin.isValue] <;> ring

private theorem matrix_sym_5 (s u t w : R) (a : Fin 8 → R) (j : Fin 8) :
    kernelWeight 5 * kernelMatrix s u t w a 5 j +
      kernelWeight j * kernelMatrix s u t w a j 5 = kernelSym s u t w a 5 j := by
  fin_cases j <;>
    simp only [kernelWeight,kernelMatrix,kernelSym,identityF,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val,Fin.reduceFinMk,Fin.isValue] <;> ring

private theorem matrix_sym_6 (s u t w : R) (a : Fin 8 → R) (j : Fin 8) :
    kernelWeight 6 * kernelMatrix s u t w a 6 j +
      kernelWeight j * kernelMatrix s u t w a j 6 = kernelSym s u t w a 6 j := by
  fin_cases j <;>
    simp only [kernelWeight,kernelMatrix,kernelSym,identityF,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val,Fin.reduceFinMk,Fin.isValue] <;> ring

private theorem matrix_sym_7 (s u t w : R) (a : Fin 8 → R) (j : Fin 8) :
    kernelWeight 7 * kernelMatrix s u t w a 7 j +
      kernelWeight j * kernelMatrix s u t w a j 7 = kernelSym s u t w a 7 j := by
  fin_cases j <;>
    simp only [kernelWeight,kernelMatrix,kernelSym,identityF,Matrix.cons_val_zero,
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
    (hf : identityConstraints s u t w a) (i j : Fin 8) : kernelSym s u t w a i j = 0 := by
  change ∀ n, identityF s u t w a n = 0 at hf
  simp only [kernelSym,hf]
  fin_cases i <;> fin_cases j <;> norm_num

section Field
variable {K : Type*} [Field K] [CharZero K]

private theorem core_scalar_iff (s u t w : K) (a : Fin 8 → K) :
    ScalarSymmetric (kernelCore s u t w a) ↔ identityConstraints s u t w a := by
  constructor
  · rintro ⟨c,hc⟩
    have h00 := hc (kernelBasis 0) (kernelBasis 0)
    have h11 := hc (kernelBasis 1) (kernelBasis 1)
    have h22 := hc (kernelBasis 2) (kernelBasis 2)
    have h04 := hc (kernelBasis 0) (kernelBasis 4)
    have h26 := hc (kernelBasis 2) (kernelBasis 6)
    have h02 := hc (kernelBasis 0) (kernelBasis 2)
    have h03 := hc (kernelBasis 0) (kernelBasis 3)
    have h06 := hc (kernelBasis 0) (kernelBasis 6)
    have h07 := hc (kernelBasis 0) (kernelBasis 7)
    rw [core_basis] at h00 h11 h22 h04 h26 h02 h03 h06 h07
    norm_num [kernelSym,weightedInner,kernelBasis,Fin.ext_iff,Matrix.cons_val,Fin.reduceFinMk] at h00 h11 h22 h04 h26 h02 h03 h06 h07
    change -(8*(identityF s u t w a 4+identityF s u t w a 5)) = c at h00
    change 16*(identityF s u t w a 4+identityF s u t w a 5) = c*2 at h11
    change -(24*(identityF s u t w a 4-identityF s u t w a 5)) = c*3 at h22
    change 8*(identityF s u t w a 6-identityF s u t w a 7) = 0 at h04
    change 24*(identityF s u t w a 6+identityF s u t w a 7) = 0 at h26
    change -(24*identityF s u t w a 2) = 0 at h02
    change -(24*identityF s u t w a 0) = 0 at h03
    change 24*identityF s u t w a 3 = 0 at h06
    change -(24*identityF s u t w a 1) = 0 at h07
    have hz : c = 0 := by linear_combination (-1/2:K)*h00 + (-1/4:K)*h11
    simp only [hz,zero_mul] at h00 h11 h22
    intro n
    fin_cases n
    · change identityF s u t w a 0 = 0
      linear_combination (-1/24:K)*h03
    · change identityF s u t w a 1 = 0
      linear_combination (-1/24:K)*h07
    · change identityF s u t w a 2 = 0
      linear_combination (-1/24:K)*h02
    · change identityF s u t w a 3 = 0
      linear_combination (1/24:K)*h06
    · change identityF s u t w a 4 = 0
      linear_combination (-1/16:K)*h00 + (-1/48:K)*h22
    · change identityF s u t w a 5 = 0
      linear_combination (-1/16:K)*h00 + (1/48:K)*h22
    · change identityF s u t w a 6 = 0
      linear_combination (1/16:K)*h04 + (1/48:K)*h26
    · change identityF s u t w a 7 = 0
      linear_combination (-1/16:K)*h04 + (1/48:K)*h26
  · intro hf
    refine ⟨0,?_⟩
    intro v z
    rw [core_symmetric_formula]
    simp [kernelSym_zero s u t w a hf]

/-- Complete actual-table kernel criterion. No nonzero-coordinate assumptions are needed. -/
theorem raw_identity_scalar_iff_constraints (s u t w : K) (a : Fin 8 → K)
    (hb : s^2+t^2=2*(u^2+w^2)) :
    ScalarSymmetric (rawIdentityOperator (quaternion s u t w) a) ↔
      identityConstraints s u t w a := by
  have he : rawIdentityOperator (quaternion s u t w) a = kernelCore s u t w a := by
    funext v
    exact rawIdentityOperator_balanced s u t w a v hb
  rw [he]
  exact core_scalar_iff s u t w a

omit [CharZero K] in
/-- The full kernel is skew-adjoint, including its zero multiplier. -/
theorem raw_identity_kernel_skew (s u t w : K) (a v z : Fin 8 → K)
    (hb : s^2+t^2=2*(u^2+w^2)) (hf : identityConstraints s u t w a) :
    weightedInner (rawIdentityOperator (quaternion s u t w) a v) z +
      weightedInner v (rawIdentityOperator (quaternion s u t w) a z) = 0 := by
  rw [rawIdentityOperator_balanced s u t w a v hb,
    rawIdentityOperator_balanced s u t w a z hb,core_symmetric_formula]
  simp [kernelSym_zero s u t w a hf]

noncomputable def identityOperator (b a v : Fin 8 → K) : Fin 8 → K :=
  (normSq b)⁻¹ • rawIdentityOperator b a v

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
theorem identity_scalar_iff_constraints (s u t w : K) (a : Fin 8 → K)
    (hb : s^2+t^2=2*(u^2+w^2)) (hU : u^2+w^2 ≠ 0) :
    ScalarSymmetric (identityOperator (quaternion s u t w) a) ↔
      identityConstraints s u t w a := by
  have hq : normSq (quaternion s u t w) ≠ 0 := by
    rw [normSq_quaternion,hb]
    have hn : 2*(u^2+w^2)+2*(u^2+w^2)=4*(u^2+w^2) := by ring
    rw [hn]
    exact mul_ne_zero (by norm_num) hU
  exact (scalar_smul_iff _ (inv_ne_zero hq) _).trans (raw_identity_scalar_iff_constraints s u t w a hb)


omit [CharZero K] in
theorem identity_kernel_skew (s u t w : K) (a v z : Fin 8 → K)
    (hb : s^2+t^2=2*(u^2+w^2)) (hf : identityConstraints s u t w a) :
    weightedInner (identityOperator (quaternion s u t w) a v) z +
      weightedInner v (identityOperator (quaternion s u t w) a z) = 0 := by
  unfold identityOperator
  rw [weightedInner_smul_left,weightedInner_smul_right,← mul_add,raw_identity_kernel_skew s u t w a v z hb hf,mul_zero]

omit [CharZero K] in
private theorem pair_zero (u w p q : K) (hU : u^2+w^2 ≠ 0)
    (h1 : u*p-w*q=0) (h2 : w*p+u*q=0) : p=0 ∧ q=0 := by
  constructor
  · apply (mul_eq_zero.mp (show (u^2+w^2)*p=0 by
      linear_combination u*h1+w*h2)).resolve_left hU
  · apply (mul_eq_zero.mp (show (u^2+w^2)*q=0 by
      linear_combination (-w)*h1+u*h2)).resolve_left hU

omit [CharZero K] in
/-- Generic elimination divides by neither u nor w; both zero-coordinate cases remain. -/
theorem identity_constraints_iff_circle (s u t w : K) (a : Fin 8 → K)
    (hs : s ≠ 0) (ht : t ≠ 0) (hU : u^2+w^2 ≠ 0) :
    identityConstraints s u t w a ↔ a = circle (a 0) (a 4) := by
  constructor
  · intro hf
    have h0 := (mul_eq_zero.mp (hf 0)).resolve_left ht
    have h1 := (mul_eq_zero.mp (hf 1)).resolve_left ht
    have h2 := (mul_eq_zero.mp (hf 2)).resolve_left hs
    have h3 := (mul_eq_zero.mp (hf 3)).resolve_left hs
    have h4 := (mul_eq_zero.mp (hf 4)).resolve_left hs
    have h6 := (mul_eq_zero.mp (hf 6)).resolve_left hs
    obtain ⟨ha2,ha6⟩ := pair_zero u w (a 2) (a 6) hU h0 h1
    obtain ⟨ha3,ha7⟩ := pair_zero u w (a 3) (a 7) hU h3 h2
    obtain ⟨ha1,ha5⟩ := pair_zero u w (a 1) (a 5) hU h6 h4
    funext n
    fin_cases n <;> simp [circle,ha1,ha2,ha3,ha5,ha6,ha7]
  · intro ha n
    rw [ha]
    fin_cases n <;> simp [identityF,circle]

/-- Generic identity-Galois completeness over any characteristic-zero field. -/
theorem identity_scalar_iff_circle_field (s u t w : K) (a : Fin 8 → K)
    (hb : s^2+t^2=2*(u^2+w^2)) (hs : s ≠ 0) (ht : t ≠ 0)
    (hU : u^2+w^2 ≠ 0) :
    ScalarSymmetric (identityOperator (quaternion s u t w) a) ↔
      a = circle (a 0) (a 4) := by
  rw [identity_scalar_iff_constraints s u t w a hb hU]
  exact identity_constraints_iff_circle s u t w a hs ht hU

omit [CharZero K] in
/-- Full eight-coordinate field unit, rather than only physical norm one. -/
theorem fieldUnit_circle_iff (x y : K) :
    FieldUnit (circle x y) ↔ x^2+y^2=1 := by
  have hp : fieldMul (circle x y) (fieldConj (circle x y)) =
      ![x^2+y^2,0,0,0,0,0,0,0] := by
    funext n
    fin_cases n <;> simp [circle,fieldMul,fieldConj] <;> ring
  unfold FieldUnit
  rw [hp]
  constructor
  · intro hh
    exact congrFun hh 0
  · intro hh
    rw [hh]

end Field

/-- Intended real objects supply nonzero U from balance and nonzero s. -/
theorem identity_scalar_iff_circle (s u t w : ℝ) (a : VecR)
    (hb : s^2+t^2=2*(u^2+w^2)) (hs : s ≠ 0) (ht : t ≠ 0) :
    ScalarSymmetric (identityOperator (quaternion s u t w) a) ↔
      a = circle (a 0) (a 4) := by
  have hU : u^2+w^2 ≠ 0 := by
    have hs2 : 0 < s^2 := sq_pos_of_ne_zero hs
    nlinarith [sq_nonneg t]
  exact identity_scalar_iff_circle_field s u t w a hb hs ht hU

/-- Every actual admissible generic identity multiplier is exactly a unit circle. -/
theorem identity_admissible_iff (s u t w : ℝ) (a : VecR)
    (hb : s^2+t^2=2*(u^2+w^2)) (hs : s ≠ 0) (ht : t ≠ 0) :
    (ScalarSymmetric (identityOperator (quaternion s u t w) a) ∧ FieldUnit a) ↔
      ∃ x y : ℝ, a = circle x y ∧ x^2+y^2=1 := by
  constructor
  · rintro ⟨hscalar,hunit⟩
    have ha := (identity_scalar_iff_circle s u t w a hb hs ht).mp hscalar
    refine ⟨a 0,a 4,ha,?_⟩
    rw [ha] at hunit
    exact (fieldUnit_circle_iff _ _).mp hunit
  · rintro ⟨x,y,rfl,hxy⟩
    constructor
    · apply (identity_scalar_iff_circle s u t w (circle x y) hb hs ht).mpr
      rfl
    · exact (fieldUnit_circle_iff x y).mpr hxy

/-- The literal negative operator uses both negated labels in the positive V134 interface. -/
theorem identity_circle_apply (b v : VecR) (x y : ℝ) :
    identityOperator b (circle x y) v = normalizedOuter b (-x) (-y) v := by
  rw [normalizedOuter_apply]
  unfold identityOperator rawIdentityOperator
  congr 1
  funext n
  fin_cases n <;> simp [circle,fieldMul] <;> ring

end DesertOctavian.V143
