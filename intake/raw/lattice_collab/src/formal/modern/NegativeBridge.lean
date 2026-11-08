import NegativeKernel
import NegativeUnit

namespace DesertOctavian.V146
open V134 V138 V133
variable {R : Type*} [CommRing R]

private def negativeOuter (s u t w : R) (v : Fin 8 → R) : Fin 8 → R :=
  (2*t) • star (quaternion 0 u 0 w) v - (2*s) • star h (star (quaternion 0 u 0 w) v)

private theorem outer_balance_0 (s u t w : R) (v : Fin 8 → R)
    (hb : s^2+t^2=2*(u^2+w^2)) :
    outer (quaternion s u t w) v 0 = negativeOuter s u t w v 0 := by
  simp only [negativeOuter,outer,quaternion,star,octConj,h,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  linear_combination (-(v 4)) * hb

private theorem outer_balance_1 (s u t w : R) (v : Fin 8 → R)
    (hb : s^2+t^2=2*(u^2+w^2)) :
    outer (quaternion s u t w) v 1 = negativeOuter s u t w v 1 := by
  simp only [negativeOuter,outer,quaternion,star,octConj,h,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  linear_combination (-(v 5)) * hb

private theorem outer_balance_2 (s u t w : R) (v : Fin 8 → R)
    (hb : s^2+t^2=2*(u^2+w^2)) :
    outer (quaternion s u t w) v 2 = negativeOuter s u t w v 2 := by
  simp only [negativeOuter,outer,quaternion,star,octConj,h,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  linear_combination ((v 6)) * hb

private theorem outer_balance_3 (s u t w : R) (v : Fin 8 → R)
    (hb : s^2+t^2=2*(u^2+w^2)) :
    outer (quaternion s u t w) v 3 = negativeOuter s u t w v 3 := by
  simp only [negativeOuter,outer,quaternion,star,octConj,h,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  linear_combination ((v 7)) * hb

private theorem outer_balance_4 (s u t w : R) (v : Fin 8 → R)
    (hb : s^2+t^2=2*(u^2+w^2)) :
    outer (quaternion s u t w) v 4 = negativeOuter s u t w v 4 := by
  simp only [negativeOuter,outer,quaternion,star,octConj,h,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  linear_combination ((v 0)) * hb

private theorem outer_balance_5 (s u t w : R) (v : Fin 8 → R)
    (hb : s^2+t^2=2*(u^2+w^2)) :
    outer (quaternion s u t w) v 5 = negativeOuter s u t w v 5 := by
  simp only [negativeOuter,outer,quaternion,star,octConj,h,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  linear_combination ((v 1)) * hb

private theorem outer_balance_6 (s u t w : R) (v : Fin 8 → R)
    (hb : s^2+t^2=2*(u^2+w^2)) :
    outer (quaternion s u t w) v 6 = negativeOuter s u t w v 6 := by
  simp only [negativeOuter,outer,quaternion,star,octConj,h,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  linear_combination (-(v 2)) * hb

private theorem outer_balance_7 (s u t w : R) (v : Fin 8 → R)
    (hb : s^2+t^2=2*(u^2+w^2)) :
    outer (quaternion s u t w) v 7 = negativeOuter s u t w v 7 := by
  simp only [negativeOuter,outer,quaternion,star,octConj,h,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  linear_combination (-(v 3)) * hb

private theorem outer_balanced (s u t w : R) (v : Fin 8 → R)
    (hb : s^2+t^2=2*(u^2+w^2)) : outer (quaternion s u t w) v = negativeOuter s u t w v := by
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


private theorem alpha_bridge_0_false_false (s u t w : R) (a v : Fin 8 → R) :
    (-fieldMul a (galoisMap false false false (negativeOuter s u t w v))) 0 =
      alphaOperator false false s t (alphaCoordinates false false u w a) v 0 := by
  simp only [negativeOuter, alphaOperator, alpha_coordinates, galoisMap, galoisSign, fieldMul, quaternion, star, h, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Bool.false_eq_true, ite_false, ite_true, Bool.not_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one]
  ring

private theorem alpha_bridge_0_false_true (s u t w : R) (a v : Fin 8 → R) :
    (-fieldMul a (galoisMap false false true (negativeOuter s u t w v))) 0 =
      alphaOperator false true s t (alphaCoordinates false true u w a) v 0 := by
  simp only [negativeOuter, alphaOperator, alpha_coordinates, galoisMap, galoisSign, fieldMul, quaternion, star, h, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Bool.false_eq_true, ite_false, ite_true, Bool.not_true, Bool.not_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one]
  ring

private theorem alpha_bridge_0_true_false (s u t w : R) (a v : Fin 8 → R) :
    (-fieldMul a (galoisMap false true false (negativeOuter s u t w v))) 0 =
      alphaOperator true false s t (alphaCoordinates true false u w a) v 0 := by
  simp only [negativeOuter, alphaOperator, alpha_coordinates, galoisMap, galoisSign, fieldMul, quaternion, star, h, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Bool.false_eq_true, ite_false, ite_true, Bool.not_true, Bool.not_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one]
  ring

private theorem alpha_bridge_0_true_true (s u t w : R) (a v : Fin 8 → R) :
    (-fieldMul a (galoisMap false true true (negativeOuter s u t w v))) 0 =
      alphaOperator true true s t (alphaCoordinates true true u w a) v 0 := by
  simp only [negativeOuter, alphaOperator, alpha_coordinates, galoisMap, galoisSign, fieldMul, quaternion, star, h, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Bool.false_eq_true, ite_false, ite_true, Bool.not_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one]
  ring

private theorem alpha_bridge_0 (d k : Bool) (s u t w : R) (a v : Fin 8 → R) :
    (-fieldMul a (galoisMap false d k (negativeOuter s u t w v))) 0 =
      alphaOperator d k s t (alphaCoordinates d k u w a) v 0 := by
  cases d <;> cases k
  · exact alpha_bridge_0_false_false s u t w a v
  · exact alpha_bridge_0_false_true s u t w a v
  · exact alpha_bridge_0_true_false s u t w a v
  · exact alpha_bridge_0_true_true s u t w a v

private theorem alpha_bridge_1_false_false (s u t w : R) (a v : Fin 8 → R) :
    (-fieldMul a (galoisMap false false false (negativeOuter s u t w v))) 1 =
      alphaOperator false false s t (alphaCoordinates false false u w a) v 1 := by
  simp only [negativeOuter, alphaOperator, alpha_coordinates, galoisMap, galoisSign, fieldMul, quaternion, star, h, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Bool.false_eq_true, ite_false, ite_true, Bool.not_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one]
  ring

private theorem alpha_bridge_1_false_true (s u t w : R) (a v : Fin 8 → R) :
    (-fieldMul a (galoisMap false false true (negativeOuter s u t w v))) 1 =
      alphaOperator false true s t (alphaCoordinates false true u w a) v 1 := by
  simp only [negativeOuter, alphaOperator, alpha_coordinates, galoisMap, galoisSign, fieldMul, quaternion, star, h, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Bool.false_eq_true, ite_false, ite_true, Bool.not_true, Bool.not_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one]
  ring

private theorem alpha_bridge_1_true_false (s u t w : R) (a v : Fin 8 → R) :
    (-fieldMul a (galoisMap false true false (negativeOuter s u t w v))) 1 =
      alphaOperator true false s t (alphaCoordinates true false u w a) v 1 := by
  simp only [negativeOuter, alphaOperator, alpha_coordinates, galoisMap, galoisSign, fieldMul, quaternion, star, h, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Bool.false_eq_true, ite_false, ite_true, Bool.not_true, Bool.not_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one]
  ring

private theorem alpha_bridge_1_true_true (s u t w : R) (a v : Fin 8 → R) :
    (-fieldMul a (galoisMap false true true (negativeOuter s u t w v))) 1 =
      alphaOperator true true s t (alphaCoordinates true true u w a) v 1 := by
  simp only [negativeOuter, alphaOperator, alpha_coordinates, galoisMap, galoisSign, fieldMul, quaternion, star, h, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Bool.false_eq_true, ite_false, ite_true, Bool.not_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one]
  ring

private theorem alpha_bridge_1 (d k : Bool) (s u t w : R) (a v : Fin 8 → R) :
    (-fieldMul a (galoisMap false d k (negativeOuter s u t w v))) 1 =
      alphaOperator d k s t (alphaCoordinates d k u w a) v 1 := by
  cases d <;> cases k
  · exact alpha_bridge_1_false_false s u t w a v
  · exact alpha_bridge_1_false_true s u t w a v
  · exact alpha_bridge_1_true_false s u t w a v
  · exact alpha_bridge_1_true_true s u t w a v

private theorem alpha_bridge_2_false_false (s u t w : R) (a v : Fin 8 → R) :
    (-fieldMul a (galoisMap false false false (negativeOuter s u t w v))) 2 =
      alphaOperator false false s t (alphaCoordinates false false u w a) v 2 := by
  simp only [negativeOuter, alphaOperator, alpha_coordinates, galoisMap, galoisSign, fieldMul, quaternion, star, h, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Bool.false_eq_true, ite_false, ite_true, Bool.not_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one]
  ring

private theorem alpha_bridge_2_false_true (s u t w : R) (a v : Fin 8 → R) :
    (-fieldMul a (galoisMap false false true (negativeOuter s u t w v))) 2 =
      alphaOperator false true s t (alphaCoordinates false true u w a) v 2 := by
  simp only [negativeOuter, alphaOperator, alpha_coordinates, galoisMap, galoisSign, fieldMul, quaternion, star, h, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Bool.false_eq_true, ite_false, ite_true, Bool.not_true, Bool.not_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one]
  ring

private theorem alpha_bridge_2_true_false (s u t w : R) (a v : Fin 8 → R) :
    (-fieldMul a (galoisMap false true false (negativeOuter s u t w v))) 2 =
      alphaOperator true false s t (alphaCoordinates true false u w a) v 2 := by
  simp only [negativeOuter, alphaOperator, alpha_coordinates, galoisMap, galoisSign, fieldMul, quaternion, star, h, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Bool.false_eq_true, ite_false, ite_true, Bool.not_true, Bool.not_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one]
  ring

private theorem alpha_bridge_2_true_true (s u t w : R) (a v : Fin 8 → R) :
    (-fieldMul a (galoisMap false true true (negativeOuter s u t w v))) 2 =
      alphaOperator true true s t (alphaCoordinates true true u w a) v 2 := by
  simp only [negativeOuter, alphaOperator, alpha_coordinates, galoisMap, galoisSign, fieldMul, quaternion, star, h, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Bool.false_eq_true, ite_false, ite_true, Bool.not_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one]
  ring

private theorem alpha_bridge_2 (d k : Bool) (s u t w : R) (a v : Fin 8 → R) :
    (-fieldMul a (galoisMap false d k (negativeOuter s u t w v))) 2 =
      alphaOperator d k s t (alphaCoordinates d k u w a) v 2 := by
  cases d <;> cases k
  · exact alpha_bridge_2_false_false s u t w a v
  · exact alpha_bridge_2_false_true s u t w a v
  · exact alpha_bridge_2_true_false s u t w a v
  · exact alpha_bridge_2_true_true s u t w a v

private theorem alpha_bridge_3_false_false (s u t w : R) (a v : Fin 8 → R) :
    (-fieldMul a (galoisMap false false false (negativeOuter s u t w v))) 3 =
      alphaOperator false false s t (alphaCoordinates false false u w a) v 3 := by
  simp only [negativeOuter, alphaOperator, alpha_coordinates, galoisMap, galoisSign, fieldMul, quaternion, star, h, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Bool.false_eq_true, ite_false, ite_true, Bool.not_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one]
  ring

private theorem alpha_bridge_3_false_true (s u t w : R) (a v : Fin 8 → R) :
    (-fieldMul a (galoisMap false false true (negativeOuter s u t w v))) 3 =
      alphaOperator false true s t (alphaCoordinates false true u w a) v 3 := by
  simp only [negativeOuter, alphaOperator, alpha_coordinates, galoisMap, galoisSign, fieldMul, quaternion, star, h, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Bool.false_eq_true, ite_false, ite_true, Bool.not_true, Bool.not_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one]
  ring

private theorem alpha_bridge_3_true_false (s u t w : R) (a v : Fin 8 → R) :
    (-fieldMul a (galoisMap false true false (negativeOuter s u t w v))) 3 =
      alphaOperator true false s t (alphaCoordinates true false u w a) v 3 := by
  simp only [negativeOuter, alphaOperator, alpha_coordinates, galoisMap, galoisSign, fieldMul, quaternion, star, h, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Bool.false_eq_true, ite_false, ite_true, Bool.not_true, Bool.not_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one]
  ring

private theorem alpha_bridge_3_true_true (s u t w : R) (a v : Fin 8 → R) :
    (-fieldMul a (galoisMap false true true (negativeOuter s u t w v))) 3 =
      alphaOperator true true s t (alphaCoordinates true true u w a) v 3 := by
  simp only [negativeOuter, alphaOperator, alpha_coordinates, galoisMap, galoisSign, fieldMul, quaternion, star, h, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Bool.false_eq_true, ite_false, ite_true, Bool.not_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one]
  ring

private theorem alpha_bridge_3 (d k : Bool) (s u t w : R) (a v : Fin 8 → R) :
    (-fieldMul a (galoisMap false d k (negativeOuter s u t w v))) 3 =
      alphaOperator d k s t (alphaCoordinates d k u w a) v 3 := by
  cases d <;> cases k
  · exact alpha_bridge_3_false_false s u t w a v
  · exact alpha_bridge_3_false_true s u t w a v
  · exact alpha_bridge_3_true_false s u t w a v
  · exact alpha_bridge_3_true_true s u t w a v

private theorem alpha_bridge_4_false_false (s u t w : R) (a v : Fin 8 → R) :
    (-fieldMul a (galoisMap false false false (negativeOuter s u t w v))) 4 =
      alphaOperator false false s t (alphaCoordinates false false u w a) v 4 := by
  simp only [negativeOuter, alphaOperator, alpha_coordinates, galoisMap, galoisSign, fieldMul, quaternion, star, h, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Bool.false_eq_true, ite_false, ite_true, Bool.not_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one]
  ring

private theorem alpha_bridge_4_false_true (s u t w : R) (a v : Fin 8 → R) :
    (-fieldMul a (galoisMap false false true (negativeOuter s u t w v))) 4 =
      alphaOperator false true s t (alphaCoordinates false true u w a) v 4 := by
  simp only [negativeOuter, alphaOperator, alpha_coordinates, galoisMap, galoisSign, fieldMul, quaternion, star, h, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Bool.false_eq_true, ite_false, ite_true, Bool.not_true, Bool.not_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one]
  ring

private theorem alpha_bridge_4_true_false (s u t w : R) (a v : Fin 8 → R) :
    (-fieldMul a (galoisMap false true false (negativeOuter s u t w v))) 4 =
      alphaOperator true false s t (alphaCoordinates true false u w a) v 4 := by
  simp only [negativeOuter, alphaOperator, alpha_coordinates, galoisMap, galoisSign, fieldMul, quaternion, star, h, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Bool.false_eq_true, ite_false, ite_true, Bool.not_true, Bool.not_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one]
  ring

private theorem alpha_bridge_4_true_true (s u t w : R) (a v : Fin 8 → R) :
    (-fieldMul a (galoisMap false true true (negativeOuter s u t w v))) 4 =
      alphaOperator true true s t (alphaCoordinates true true u w a) v 4 := by
  simp only [negativeOuter, alphaOperator, alpha_coordinates, galoisMap, galoisSign, fieldMul, quaternion, star, h, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Bool.false_eq_true, ite_false, ite_true, Bool.not_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one]
  ring

private theorem alpha_bridge_4 (d k : Bool) (s u t w : R) (a v : Fin 8 → R) :
    (-fieldMul a (galoisMap false d k (negativeOuter s u t w v))) 4 =
      alphaOperator d k s t (alphaCoordinates d k u w a) v 4 := by
  cases d <;> cases k
  · exact alpha_bridge_4_false_false s u t w a v
  · exact alpha_bridge_4_false_true s u t w a v
  · exact alpha_bridge_4_true_false s u t w a v
  · exact alpha_bridge_4_true_true s u t w a v

private theorem alpha_bridge_5_false_false (s u t w : R) (a v : Fin 8 → R) :
    (-fieldMul a (galoisMap false false false (negativeOuter s u t w v))) 5 =
      alphaOperator false false s t (alphaCoordinates false false u w a) v 5 := by
  simp only [negativeOuter, alphaOperator, alpha_coordinates, galoisMap, galoisSign, fieldMul, quaternion, star, h, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Bool.false_eq_true, ite_false, ite_true, Bool.not_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one]
  ring

private theorem alpha_bridge_5_false_true (s u t w : R) (a v : Fin 8 → R) :
    (-fieldMul a (galoisMap false false true (negativeOuter s u t w v))) 5 =
      alphaOperator false true s t (alphaCoordinates false true u w a) v 5 := by
  simp only [negativeOuter, alphaOperator, alpha_coordinates, galoisMap, galoisSign, fieldMul, quaternion, star, h, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Bool.false_eq_true, ite_false, ite_true, Bool.not_true, Bool.not_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one]
  ring

private theorem alpha_bridge_5_true_false (s u t w : R) (a v : Fin 8 → R) :
    (-fieldMul a (galoisMap false true false (negativeOuter s u t w v))) 5 =
      alphaOperator true false s t (alphaCoordinates true false u w a) v 5 := by
  simp only [negativeOuter, alphaOperator, alpha_coordinates, galoisMap, galoisSign, fieldMul, quaternion, star, h, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Bool.false_eq_true, ite_false, ite_true, Bool.not_true, Bool.not_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one]
  ring

private theorem alpha_bridge_5_true_true (s u t w : R) (a v : Fin 8 → R) :
    (-fieldMul a (galoisMap false true true (negativeOuter s u t w v))) 5 =
      alphaOperator true true s t (alphaCoordinates true true u w a) v 5 := by
  simp only [negativeOuter, alphaOperator, alpha_coordinates, galoisMap, galoisSign, fieldMul, quaternion, star, h, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Bool.false_eq_true, ite_false, ite_true, Bool.not_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one]
  ring

private theorem alpha_bridge_5 (d k : Bool) (s u t w : R) (a v : Fin 8 → R) :
    (-fieldMul a (galoisMap false d k (negativeOuter s u t w v))) 5 =
      alphaOperator d k s t (alphaCoordinates d k u w a) v 5 := by
  cases d <;> cases k
  · exact alpha_bridge_5_false_false s u t w a v
  · exact alpha_bridge_5_false_true s u t w a v
  · exact alpha_bridge_5_true_false s u t w a v
  · exact alpha_bridge_5_true_true s u t w a v

private theorem alpha_bridge_6_false_false (s u t w : R) (a v : Fin 8 → R) :
    (-fieldMul a (galoisMap false false false (negativeOuter s u t w v))) 6 =
      alphaOperator false false s t (alphaCoordinates false false u w a) v 6 := by
  simp only [negativeOuter, alphaOperator, alpha_coordinates, galoisMap, galoisSign, fieldMul, quaternion, star, h, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Bool.false_eq_true, ite_false, ite_true, Bool.not_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one]
  ring

private theorem alpha_bridge_6_false_true (s u t w : R) (a v : Fin 8 → R) :
    (-fieldMul a (galoisMap false false true (negativeOuter s u t w v))) 6 =
      alphaOperator false true s t (alphaCoordinates false true u w a) v 6 := by
  simp only [negativeOuter, alphaOperator, alpha_coordinates, galoisMap, galoisSign, fieldMul, quaternion, star, h, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Bool.false_eq_true, ite_false, ite_true, Bool.not_true, Bool.not_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one]
  ring

private theorem alpha_bridge_6_true_false (s u t w : R) (a v : Fin 8 → R) :
    (-fieldMul a (galoisMap false true false (negativeOuter s u t w v))) 6 =
      alphaOperator true false s t (alphaCoordinates true false u w a) v 6 := by
  simp only [negativeOuter, alphaOperator, alpha_coordinates, galoisMap, galoisSign, fieldMul, quaternion, star, h, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Bool.false_eq_true, ite_false, ite_true, Bool.not_true, Bool.not_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one]
  ring

private theorem alpha_bridge_6_true_true (s u t w : R) (a v : Fin 8 → R) :
    (-fieldMul a (galoisMap false true true (negativeOuter s u t w v))) 6 =
      alphaOperator true true s t (alphaCoordinates true true u w a) v 6 := by
  simp only [negativeOuter, alphaOperator, alpha_coordinates, galoisMap, galoisSign, fieldMul, quaternion, star, h, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Bool.false_eq_true, ite_false, ite_true, Bool.not_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one]
  ring

private theorem alpha_bridge_6 (d k : Bool) (s u t w : R) (a v : Fin 8 → R) :
    (-fieldMul a (galoisMap false d k (negativeOuter s u t w v))) 6 =
      alphaOperator d k s t (alphaCoordinates d k u w a) v 6 := by
  cases d <;> cases k
  · exact alpha_bridge_6_false_false s u t w a v
  · exact alpha_bridge_6_false_true s u t w a v
  · exact alpha_bridge_6_true_false s u t w a v
  · exact alpha_bridge_6_true_true s u t w a v

private theorem alpha_bridge_7_false_false (s u t w : R) (a v : Fin 8 → R) :
    (-fieldMul a (galoisMap false false false (negativeOuter s u t w v))) 7 =
      alphaOperator false false s t (alphaCoordinates false false u w a) v 7 := by
  simp only [negativeOuter, alphaOperator, alpha_coordinates, galoisMap, galoisSign, fieldMul, quaternion, star, h, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Bool.false_eq_true, ite_false, ite_true, Bool.not_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one]
  ring

private theorem alpha_bridge_7_false_true (s u t w : R) (a v : Fin 8 → R) :
    (-fieldMul a (galoisMap false false true (negativeOuter s u t w v))) 7 =
      alphaOperator false true s t (alphaCoordinates false true u w a) v 7 := by
  simp only [negativeOuter, alphaOperator, alpha_coordinates, galoisMap, galoisSign, fieldMul, quaternion, star, h, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Bool.false_eq_true, ite_false, ite_true, Bool.not_true, Bool.not_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one]
  ring

private theorem alpha_bridge_7_true_false (s u t w : R) (a v : Fin 8 → R) :
    (-fieldMul a (galoisMap false true false (negativeOuter s u t w v))) 7 =
      alphaOperator true false s t (alphaCoordinates true false u w a) v 7 := by
  simp only [negativeOuter, alphaOperator, alpha_coordinates, galoisMap, galoisSign, fieldMul, quaternion, star, h, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Bool.false_eq_true, ite_false, ite_true, Bool.not_true, Bool.not_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one]
  ring

private theorem alpha_bridge_7_true_true (s u t w : R) (a v : Fin 8 → R) :
    (-fieldMul a (galoisMap false true true (negativeOuter s u t w v))) 7 =
      alphaOperator true true s t (alphaCoordinates true true u w a) v 7 := by
  simp only [negativeOuter, alphaOperator, alpha_coordinates, galoisMap, galoisSign, fieldMul, quaternion, star, h, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Bool.false_eq_true, ite_false, ite_true, Bool.not_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one]
  ring

private theorem alpha_bridge_7 (d k : Bool) (s u t w : R) (a v : Fin 8 → R) :
    (-fieldMul a (galoisMap false d k (negativeOuter s u t w v))) 7 =
      alphaOperator d k s t (alphaCoordinates d k u w a) v 7 := by
  cases d <;> cases k
  · exact alpha_bridge_7_false_false s u t w a v
  · exact alpha_bridge_7_false_true s u t w a v
  · exact alpha_bridge_7_true_false s u t w a v
  · exact alpha_bridge_7_true_true s u t w a v

/-- Actual balanced operator numerator with original multiplication order and tables. -/
theorem rawNegativeOperator_balanced (d k : Bool) (s u t w : R) (a v : Fin 8 → R)
    (hb : s^2+t^2=2*(u^2+w^2)) :
    rawNegativeOperator d k (quaternion s u t w) a v =
      alphaOperator d k s t (alphaCoordinates d k u w a) v := by
  unfold rawNegativeOperator
  rw [outer_balanced s u t w v hb]
  funext n
  fin_cases n

  · exact alpha_bridge_0 d k s u t w a v

  · exact alpha_bridge_1 d k s u t w a v

  · exact alpha_bridge_2 d k s u t w a v

  · exact alpha_bridge_3 d k s u t w a v

  · exact alpha_bridge_4 d k s u t w a v

  · exact alpha_bridge_5 d k s u t w a v

  · exact alpha_bridge_6 d k s u t w a v

  · exact alpha_bridge_7 d k s u t w a v

section Field
variable {K : Type*} [Field K] [CharZero K]

/-- The raw actual criterion retains both s/t boundary strata. -/
theorem raw_negative_scalar_iff_constraints (d k : Bool) (s u t w : K) (a : Fin 8 → K)
    (hb : s^2+t^2=2*(u^2+w^2)) :
    ScalarSymmetric (rawNegativeOperator d k (quaternion s u t w) a) ↔
      negativeConstraints d k s t (alphaCoordinates d k u w a) := by
  have he : rawNegativeOperator d k (quaternion s u t w) a =
      alphaOperator d k s t (alphaCoordinates d k u w a) := by
    funext v
    exact rawNegativeOperator_balanced d k s u t w a v hb
  rw [he]
  exact alpha_scalar_iff_constraints d k s t _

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

/-- Full physical normalization is harmless exactly when U is nonzero. -/
theorem negative_scalar_iff_constraints (d k : Bool) (s u t w : K) (a : Fin 8 → K)
    (hb : s^2+t^2=2*(u^2+w^2)) (hU : u^2+w^2 ≠ 0) :
    ScalarSymmetric (negativeOperator d k (quaternion s u t w) a) ↔
      negativeConstraints d k s t (alphaCoordinates d k u w a) := by
  have hq : normSq (quaternion s u t w) ≠ 0 := by
    rw [normSq_quaternion,hb]
    have hn : 2*(u^2+w^2)+2*(u^2+w^2)=4*(u^2+w^2) := by ring
    rw [hn]
    exact mul_ne_zero (by norm_num) hU
  exact (scalar_smul_iff _ (inv_ne_zero hq) _).trans
    (raw_negative_scalar_iff_constraints d k s u t w a hb)

omit [CharZero K] in
/-- Exact scalar readout of the actual normalized negative-epsilon operator. -/
theorem negative_scalar_formula (d k : Bool) (s u t w : K) (a v z : Fin 8 → K)
    (hb : s^2+t^2=2*(u^2+w^2))
    (hf : negativeConstraints d k s t (alphaCoordinates d k u w a)) :
    weightedInner (negativeOperator d k (quaternion s u t w) a v) z +
      weightedInner v (negativeOperator d k (quaternion s u t w) a z) =
      ((-4*t*(alphaCoordinates d k u w a) 0 -
        4*s*galoisSign k*(alphaCoordinates d k u w a) 4) /
          normSq (quaternion s u t w)) * weightedInner v z := by
  simp only [negativeOperator]
  rw [weightedInner_smul_left,weightedInner_smul_right,← mul_add,
    rawNegativeOperator_balanced d k s u t w a v hb,
    rawNegativeOperator_balanced d k s u t w a z hb,
    alpha_scalar_formula d k s t (alphaCoordinates d k u w a) v z hf]
  simp only [div_eq_mul_inv]
  ring

end Field
end DesertOctavian.V146
