import CircularBoundaryKernel

namespace DesertOctavian.V144
open V133 V134 V138 V143
variable {R : Type*} [CommRing R]

/-- Same-field factors; no choice of a square root or nonzero pivot. -/
def boundaryPS (p0 p1 : R) : Fin 8 → R := ![p0,0,0,0,0,0,0,p1]
def boundaryPT (p0 p1 : R) : Fin 8 → R := ![0,0,-p1,0,p0,0,0,0]
def boundaryAS (p0 p1 q0 q1 : R) : Fin 8 → R :=
  identityBoundaryS (p0*q0) (p0*q1) (-p1*q1) (p1*q0)
def boundaryAT (p0 p1 q0 q1 : R) : Fin 8 → R :=
  identityBoundaryT (p0*q0) (p0*q1) (-p1*q1) (p1*q0)

private theorem rawS_0 (u t w p0 p1 q0 q1 : R) (v : Fin 8 → R) :
    (rawIdentityOperator (quaternion 0 u t w) (boundaryAS p0 p1 q0 q1) v) 0 = ((-2*t) • star (boundaryPS p0 p1) (star (rightFactor u w q0 q1) v) -
      (t^2-2*(u^2+w^2)) • fieldMul (boundaryAS p0 p1 q0 q1) (star h v)) 0 := by
  simp only [rawIdentityOperator,boundaryAS,identityBoundaryS,boundaryPS,
    outer,quaternion,rightFactor,fieldMul,star,octConj,h,
    Pi.neg_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  ring

private theorem rawS_1 (u t w p0 p1 q0 q1 : R) (v : Fin 8 → R) :
    (rawIdentityOperator (quaternion 0 u t w) (boundaryAS p0 p1 q0 q1) v) 1 = ((-2*t) • star (boundaryPS p0 p1) (star (rightFactor u w q0 q1) v) -
      (t^2-2*(u^2+w^2)) • fieldMul (boundaryAS p0 p1 q0 q1) (star h v)) 1 := by
  simp only [rawIdentityOperator,boundaryAS,identityBoundaryS,boundaryPS,
    outer,quaternion,rightFactor,fieldMul,star,octConj,h,
    Pi.neg_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  ring

private theorem rawS_2 (u t w p0 p1 q0 q1 : R) (v : Fin 8 → R) :
    (rawIdentityOperator (quaternion 0 u t w) (boundaryAS p0 p1 q0 q1) v) 2 = ((-2*t) • star (boundaryPS p0 p1) (star (rightFactor u w q0 q1) v) -
      (t^2-2*(u^2+w^2)) • fieldMul (boundaryAS p0 p1 q0 q1) (star h v)) 2 := by
  simp only [rawIdentityOperator,boundaryAS,identityBoundaryS,boundaryPS,
    outer,quaternion,rightFactor,fieldMul,star,octConj,h,
    Pi.neg_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  ring

private theorem rawS_3 (u t w p0 p1 q0 q1 : R) (v : Fin 8 → R) :
    (rawIdentityOperator (quaternion 0 u t w) (boundaryAS p0 p1 q0 q1) v) 3 = ((-2*t) • star (boundaryPS p0 p1) (star (rightFactor u w q0 q1) v) -
      (t^2-2*(u^2+w^2)) • fieldMul (boundaryAS p0 p1 q0 q1) (star h v)) 3 := by
  simp only [rawIdentityOperator,boundaryAS,identityBoundaryS,boundaryPS,
    outer,quaternion,rightFactor,fieldMul,star,octConj,h,
    Pi.neg_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  ring

private theorem rawS_4 (u t w p0 p1 q0 q1 : R) (v : Fin 8 → R) :
    (rawIdentityOperator (quaternion 0 u t w) (boundaryAS p0 p1 q0 q1) v) 4 = ((-2*t) • star (boundaryPS p0 p1) (star (rightFactor u w q0 q1) v) -
      (t^2-2*(u^2+w^2)) • fieldMul (boundaryAS p0 p1 q0 q1) (star h v)) 4 := by
  simp only [rawIdentityOperator,boundaryAS,identityBoundaryS,boundaryPS,
    outer,quaternion,rightFactor,fieldMul,star,octConj,h,
    Pi.neg_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  ring

private theorem rawS_5 (u t w p0 p1 q0 q1 : R) (v : Fin 8 → R) :
    (rawIdentityOperator (quaternion 0 u t w) (boundaryAS p0 p1 q0 q1) v) 5 = ((-2*t) • star (boundaryPS p0 p1) (star (rightFactor u w q0 q1) v) -
      (t^2-2*(u^2+w^2)) • fieldMul (boundaryAS p0 p1 q0 q1) (star h v)) 5 := by
  simp only [rawIdentityOperator,boundaryAS,identityBoundaryS,boundaryPS,
    outer,quaternion,rightFactor,fieldMul,star,octConj,h,
    Pi.neg_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  ring

private theorem rawS_6 (u t w p0 p1 q0 q1 : R) (v : Fin 8 → R) :
    (rawIdentityOperator (quaternion 0 u t w) (boundaryAS p0 p1 q0 q1) v) 6 = ((-2*t) • star (boundaryPS p0 p1) (star (rightFactor u w q0 q1) v) -
      (t^2-2*(u^2+w^2)) • fieldMul (boundaryAS p0 p1 q0 q1) (star h v)) 6 := by
  simp only [rawIdentityOperator,boundaryAS,identityBoundaryS,boundaryPS,
    outer,quaternion,rightFactor,fieldMul,star,octConj,h,
    Pi.neg_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  ring

private theorem rawS_7 (u t w p0 p1 q0 q1 : R) (v : Fin 8 → R) :
    (rawIdentityOperator (quaternion 0 u t w) (boundaryAS p0 p1 q0 q1) v) 7 = ((-2*t) • star (boundaryPS p0 p1) (star (rightFactor u w q0 q1) v) -
      (t^2-2*(u^2+w^2)) • fieldMul (boundaryAS p0 p1 q0 q1) (star h v)) 7 := by
  simp only [rawIdentityOperator,boundaryAS,identityBoundaryS,boundaryPS,
    outer,quaternion,rightFactor,fieldMul,star,octConj,h,
    Pi.neg_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  ring

/-- Unreduced law retains the imbalance term, over every commutative ring. -/
theorem boundaryS_raw (u t w p0 p1 q0 q1 : R) (v : Fin 8 → R) :
    rawIdentityOperator (quaternion 0 u t w) (boundaryAS p0 p1 q0 q1) v = (-2*t) • star (boundaryPS p0 p1) (star (rightFactor u w q0 q1) v) -
      (t^2-2*(u^2+w^2)) • fieldMul (boundaryAS p0 p1 q0 q1) (star h v) := by
  funext n
  fin_cases n
  · exact rawS_0 u t w p0 p1 q0 q1 v
  · exact rawS_1 u t w p0 p1 q0 q1 v
  · exact rawS_2 u t w p0 p1 q0 q1 v
  · exact rawS_3 u t w p0 p1 q0 q1 v
  · exact rawS_4 u t w p0 p1 q0 q1 v
  · exact rawS_5 u t w p0 p1 q0 q1 v
  · exact rawS_6 u t w p0 p1 q0 q1 v
  · exact rawS_7 u t w p0 p1 q0 q1 v

theorem boundaryS_raw_balanced (u t w p0 p1 q0 q1 : R) (v : Fin 8 → R)
    (hb : t^2=2*(u^2+w^2)) :
    rawIdentityOperator (quaternion 0 u t w) (boundaryAS p0 p1 q0 q1) v =
      (-2*t) • star (boundaryPS p0 p1) (star (rightFactor u w q0 q1) v) := by
  rw [boundaryS_raw,hb,sub_self,zero_smul,sub_zero]

theorem boundaryPS_norm (p0 p1 : R) :
    normSq (boundaryPS p0 p1) = p0^2+6*p1^2 := by
  simp only [boundaryPS,normSq,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  ring

theorem boundaryS_orthogonal (u w p0 p1 q0 q1 : R) :
    weightedInner (boundaryPS p0 p1) (octConj (rightFactor u w q0 q1))=0 := by
  simp [boundaryPS,rightFactor,octConj,weightedInner]

private theorem outputS_0 (u w p0 p1 q0 q1 l k : R) :
    star (boundaryPS p0 p1) (star (rightFactor u w q0 q1)
      (octConj (l • octConj (boundaryPS p0 p1)+k • rightFactor u w q0 q1))) 0 =
    (l • (normSq (boundaryPS p0 p1) • rightFactor u w q0 q1) +
      k • (normSq (rightFactor u w q0 q1) • boundaryPS p0 p1)) 0 := by
  simp only [boundaryPS,rightFactor,star,octConj,normSq,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  ring

private theorem outputS_1 (u w p0 p1 q0 q1 l k : R) :
    star (boundaryPS p0 p1) (star (rightFactor u w q0 q1)
      (octConj (l • octConj (boundaryPS p0 p1)+k • rightFactor u w q0 q1))) 1 =
    (l • (normSq (boundaryPS p0 p1) • rightFactor u w q0 q1) +
      k • (normSq (rightFactor u w q0 q1) • boundaryPS p0 p1)) 1 := by
  simp only [boundaryPS,rightFactor,star,octConj,normSq,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  ring

private theorem outputS_2 (u w p0 p1 q0 q1 l k : R) :
    star (boundaryPS p0 p1) (star (rightFactor u w q0 q1)
      (octConj (l • octConj (boundaryPS p0 p1)+k • rightFactor u w q0 q1))) 2 =
    (l • (normSq (boundaryPS p0 p1) • rightFactor u w q0 q1) +
      k • (normSq (rightFactor u w q0 q1) • boundaryPS p0 p1)) 2 := by
  simp only [boundaryPS,rightFactor,star,octConj,normSq,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  ring

private theorem outputS_3 (u w p0 p1 q0 q1 l k : R) :
    star (boundaryPS p0 p1) (star (rightFactor u w q0 q1)
      (octConj (l • octConj (boundaryPS p0 p1)+k • rightFactor u w q0 q1))) 3 =
    (l • (normSq (boundaryPS p0 p1) • rightFactor u w q0 q1) +
      k • (normSq (rightFactor u w q0 q1) • boundaryPS p0 p1)) 3 := by
  simp only [boundaryPS,rightFactor,star,octConj,normSq,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  ring

private theorem outputS_4 (u w p0 p1 q0 q1 l k : R) :
    star (boundaryPS p0 p1) (star (rightFactor u w q0 q1)
      (octConj (l • octConj (boundaryPS p0 p1)+k • rightFactor u w q0 q1))) 4 =
    (l • (normSq (boundaryPS p0 p1) • rightFactor u w q0 q1) +
      k • (normSq (rightFactor u w q0 q1) • boundaryPS p0 p1)) 4 := by
  simp only [boundaryPS,rightFactor,star,octConj,normSq,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  ring

private theorem outputS_5 (u w p0 p1 q0 q1 l k : R) :
    star (boundaryPS p0 p1) (star (rightFactor u w q0 q1)
      (octConj (l • octConj (boundaryPS p0 p1)+k • rightFactor u w q0 q1))) 5 =
    (l • (normSq (boundaryPS p0 p1) • rightFactor u w q0 q1) +
      k • (normSq (rightFactor u w q0 q1) • boundaryPS p0 p1)) 5 := by
  simp only [boundaryPS,rightFactor,star,octConj,normSq,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  ring

private theorem outputS_6 (u w p0 p1 q0 q1 l k : R) :
    star (boundaryPS p0 p1) (star (rightFactor u w q0 q1)
      (octConj (l • octConj (boundaryPS p0 p1)+k • rightFactor u w q0 q1))) 6 =
    (l • (normSq (boundaryPS p0 p1) • rightFactor u w q0 q1) +
      k • (normSq (rightFactor u w q0 q1) • boundaryPS p0 p1)) 6 := by
  simp only [boundaryPS,rightFactor,star,octConj,normSq,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  ring

private theorem outputS_7 (u w p0 p1 q0 q1 l k : R) :
    star (boundaryPS p0 p1) (star (rightFactor u w q0 q1)
      (octConj (l • octConj (boundaryPS p0 p1)+k • rightFactor u w q0 q1))) 7 =
    (l • (normSq (boundaryPS p0 p1) • rightFactor u w q0 q1) +
      k • (normSq (rightFactor u w q0 q1) • boundaryPS p0 p1)) 7 := by
  simp only [boundaryPS,rightFactor,star,octConj,normSq,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  ring

theorem boundaryS_output (u w p0 p1 q0 q1 l k : R) :
    star (boundaryPS p0 p1) (star (rightFactor u w q0 q1)
      (octConj (l • octConj (boundaryPS p0 p1)+k • rightFactor u w q0 q1))) =
    l • (normSq (boundaryPS p0 p1) • rightFactor u w q0 q1) +
      k • (normSq (rightFactor u w q0 q1) • boundaryPS p0 p1) := by
  funext n
  fin_cases n
  · exact outputS_0 u w p0 p1 q0 q1 l k
  · exact outputS_1 u w p0 p1 q0 q1 l k
  · exact outputS_2 u w p0 p1 q0 q1 l k
  · exact outputS_3 u w p0 p1 q0 q1 l k
  · exact outputS_4 u w p0 p1 q0 q1 l k
  · exact outputS_5 u w p0 p1 q0 q1 l k
  · exact outputS_6 u w p0 p1 q0 q1 l k
  · exact outputS_7 u w p0 p1 q0 q1 l k

private theorem rawT_0 (s u w p0 p1 q0 q1 : R) (v : Fin 8 → R) :
    (rawIdentityOperator (quaternion s u 0 w) (boundaryAT p0 p1 q0 q1) v) 0 = ((2*s) • star (boundaryPT p0 p1) (star (rightFactor u w q0 q1) v) -
      (s^2-2*(u^2+w^2)) • fieldMul (boundaryAT p0 p1 q0 q1) (star h v)) 0 := by
  simp only [rawIdentityOperator,boundaryAT,identityBoundaryT,boundaryPT,
    outer,quaternion,rightFactor,fieldMul,star,octConj,h,
    Pi.neg_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  ring

private theorem rawT_1 (s u w p0 p1 q0 q1 : R) (v : Fin 8 → R) :
    (rawIdentityOperator (quaternion s u 0 w) (boundaryAT p0 p1 q0 q1) v) 1 = ((2*s) • star (boundaryPT p0 p1) (star (rightFactor u w q0 q1) v) -
      (s^2-2*(u^2+w^2)) • fieldMul (boundaryAT p0 p1 q0 q1) (star h v)) 1 := by
  simp only [rawIdentityOperator,boundaryAT,identityBoundaryT,boundaryPT,
    outer,quaternion,rightFactor,fieldMul,star,octConj,h,
    Pi.neg_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  ring

private theorem rawT_2 (s u w p0 p1 q0 q1 : R) (v : Fin 8 → R) :
    (rawIdentityOperator (quaternion s u 0 w) (boundaryAT p0 p1 q0 q1) v) 2 = ((2*s) • star (boundaryPT p0 p1) (star (rightFactor u w q0 q1) v) -
      (s^2-2*(u^2+w^2)) • fieldMul (boundaryAT p0 p1 q0 q1) (star h v)) 2 := by
  simp only [rawIdentityOperator,boundaryAT,identityBoundaryT,boundaryPT,
    outer,quaternion,rightFactor,fieldMul,star,octConj,h,
    Pi.neg_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  ring

private theorem rawT_3 (s u w p0 p1 q0 q1 : R) (v : Fin 8 → R) :
    (rawIdentityOperator (quaternion s u 0 w) (boundaryAT p0 p1 q0 q1) v) 3 = ((2*s) • star (boundaryPT p0 p1) (star (rightFactor u w q0 q1) v) -
      (s^2-2*(u^2+w^2)) • fieldMul (boundaryAT p0 p1 q0 q1) (star h v)) 3 := by
  simp only [rawIdentityOperator,boundaryAT,identityBoundaryT,boundaryPT,
    outer,quaternion,rightFactor,fieldMul,star,octConj,h,
    Pi.neg_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  ring

private theorem rawT_4 (s u w p0 p1 q0 q1 : R) (v : Fin 8 → R) :
    (rawIdentityOperator (quaternion s u 0 w) (boundaryAT p0 p1 q0 q1) v) 4 = ((2*s) • star (boundaryPT p0 p1) (star (rightFactor u w q0 q1) v) -
      (s^2-2*(u^2+w^2)) • fieldMul (boundaryAT p0 p1 q0 q1) (star h v)) 4 := by
  simp only [rawIdentityOperator,boundaryAT,identityBoundaryT,boundaryPT,
    outer,quaternion,rightFactor,fieldMul,star,octConj,h,
    Pi.neg_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  ring

private theorem rawT_5 (s u w p0 p1 q0 q1 : R) (v : Fin 8 → R) :
    (rawIdentityOperator (quaternion s u 0 w) (boundaryAT p0 p1 q0 q1) v) 5 = ((2*s) • star (boundaryPT p0 p1) (star (rightFactor u w q0 q1) v) -
      (s^2-2*(u^2+w^2)) • fieldMul (boundaryAT p0 p1 q0 q1) (star h v)) 5 := by
  simp only [rawIdentityOperator,boundaryAT,identityBoundaryT,boundaryPT,
    outer,quaternion,rightFactor,fieldMul,star,octConj,h,
    Pi.neg_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  ring

private theorem rawT_6 (s u w p0 p1 q0 q1 : R) (v : Fin 8 → R) :
    (rawIdentityOperator (quaternion s u 0 w) (boundaryAT p0 p1 q0 q1) v) 6 = ((2*s) • star (boundaryPT p0 p1) (star (rightFactor u w q0 q1) v) -
      (s^2-2*(u^2+w^2)) • fieldMul (boundaryAT p0 p1 q0 q1) (star h v)) 6 := by
  simp only [rawIdentityOperator,boundaryAT,identityBoundaryT,boundaryPT,
    outer,quaternion,rightFactor,fieldMul,star,octConj,h,
    Pi.neg_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  ring

private theorem rawT_7 (s u w p0 p1 q0 q1 : R) (v : Fin 8 → R) :
    (rawIdentityOperator (quaternion s u 0 w) (boundaryAT p0 p1 q0 q1) v) 7 = ((2*s) • star (boundaryPT p0 p1) (star (rightFactor u w q0 q1) v) -
      (s^2-2*(u^2+w^2)) • fieldMul (boundaryAT p0 p1 q0 q1) (star h v)) 7 := by
  simp only [rawIdentityOperator,boundaryAT,identityBoundaryT,boundaryPT,
    outer,quaternion,rightFactor,fieldMul,star,octConj,h,
    Pi.neg_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  ring

/-- Unreduced law retains the imbalance term, over every commutative ring. -/
theorem boundaryT_raw (s u w p0 p1 q0 q1 : R) (v : Fin 8 → R) :
    rawIdentityOperator (quaternion s u 0 w) (boundaryAT p0 p1 q0 q1) v = (2*s) • star (boundaryPT p0 p1) (star (rightFactor u w q0 q1) v) -
      (s^2-2*(u^2+w^2)) • fieldMul (boundaryAT p0 p1 q0 q1) (star h v) := by
  funext n
  fin_cases n
  · exact rawT_0 s u w p0 p1 q0 q1 v
  · exact rawT_1 s u w p0 p1 q0 q1 v
  · exact rawT_2 s u w p0 p1 q0 q1 v
  · exact rawT_3 s u w p0 p1 q0 q1 v
  · exact rawT_4 s u w p0 p1 q0 q1 v
  · exact rawT_5 s u w p0 p1 q0 q1 v
  · exact rawT_6 s u w p0 p1 q0 q1 v
  · exact rawT_7 s u w p0 p1 q0 q1 v

theorem boundaryT_raw_balanced (s u w p0 p1 q0 q1 : R) (v : Fin 8 → R)
    (hb : s^2=2*(u^2+w^2)) :
    rawIdentityOperator (quaternion s u 0 w) (boundaryAT p0 p1 q0 q1) v =
      (2*s) • star (boundaryPT p0 p1) (star (rightFactor u w q0 q1) v) := by
  rw [boundaryT_raw,hb,sub_self,zero_smul,sub_zero]

theorem boundaryPT_norm (p0 p1 : R) :
    normSq (boundaryPT p0 p1) = p0^2+3*p1^2 := by
  simp only [boundaryPT,normSq,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  ring

theorem boundaryT_orthogonal (u w p0 p1 q0 q1 : R) :
    weightedInner (boundaryPT p0 p1) (octConj (rightFactor u w q0 q1))=0 := by
  simp [boundaryPT,rightFactor,octConj,weightedInner]

private theorem outputT_0 (u w p0 p1 q0 q1 l k : R) :
    star (boundaryPT p0 p1) (star (rightFactor u w q0 q1)
      (octConj (l • octConj (boundaryPT p0 p1)+k • rightFactor u w q0 q1))) 0 =
    (l • (normSq (boundaryPT p0 p1) • rightFactor u w q0 q1) +
      k • (normSq (rightFactor u w q0 q1) • boundaryPT p0 p1)) 0 := by
  simp only [boundaryPT,rightFactor,star,octConj,normSq,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  ring

private theorem outputT_1 (u w p0 p1 q0 q1 l k : R) :
    star (boundaryPT p0 p1) (star (rightFactor u w q0 q1)
      (octConj (l • octConj (boundaryPT p0 p1)+k • rightFactor u w q0 q1))) 1 =
    (l • (normSq (boundaryPT p0 p1) • rightFactor u w q0 q1) +
      k • (normSq (rightFactor u w q0 q1) • boundaryPT p0 p1)) 1 := by
  simp only [boundaryPT,rightFactor,star,octConj,normSq,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  ring

private theorem outputT_2 (u w p0 p1 q0 q1 l k : R) :
    star (boundaryPT p0 p1) (star (rightFactor u w q0 q1)
      (octConj (l • octConj (boundaryPT p0 p1)+k • rightFactor u w q0 q1))) 2 =
    (l • (normSq (boundaryPT p0 p1) • rightFactor u w q0 q1) +
      k • (normSq (rightFactor u w q0 q1) • boundaryPT p0 p1)) 2 := by
  simp only [boundaryPT,rightFactor,star,octConj,normSq,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  ring

private theorem outputT_3 (u w p0 p1 q0 q1 l k : R) :
    star (boundaryPT p0 p1) (star (rightFactor u w q0 q1)
      (octConj (l • octConj (boundaryPT p0 p1)+k • rightFactor u w q0 q1))) 3 =
    (l • (normSq (boundaryPT p0 p1) • rightFactor u w q0 q1) +
      k • (normSq (rightFactor u w q0 q1) • boundaryPT p0 p1)) 3 := by
  simp only [boundaryPT,rightFactor,star,octConj,normSq,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  ring

private theorem outputT_4 (u w p0 p1 q0 q1 l k : R) :
    star (boundaryPT p0 p1) (star (rightFactor u w q0 q1)
      (octConj (l • octConj (boundaryPT p0 p1)+k • rightFactor u w q0 q1))) 4 =
    (l • (normSq (boundaryPT p0 p1) • rightFactor u w q0 q1) +
      k • (normSq (rightFactor u w q0 q1) • boundaryPT p0 p1)) 4 := by
  simp only [boundaryPT,rightFactor,star,octConj,normSq,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  ring

private theorem outputT_5 (u w p0 p1 q0 q1 l k : R) :
    star (boundaryPT p0 p1) (star (rightFactor u w q0 q1)
      (octConj (l • octConj (boundaryPT p0 p1)+k • rightFactor u w q0 q1))) 5 =
    (l • (normSq (boundaryPT p0 p1) • rightFactor u w q0 q1) +
      k • (normSq (rightFactor u w q0 q1) • boundaryPT p0 p1)) 5 := by
  simp only [boundaryPT,rightFactor,star,octConj,normSq,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  ring

private theorem outputT_6 (u w p0 p1 q0 q1 l k : R) :
    star (boundaryPT p0 p1) (star (rightFactor u w q0 q1)
      (octConj (l • octConj (boundaryPT p0 p1)+k • rightFactor u w q0 q1))) 6 =
    (l • (normSq (boundaryPT p0 p1) • rightFactor u w q0 q1) +
      k • (normSq (rightFactor u w q0 q1) • boundaryPT p0 p1)) 6 := by
  simp only [boundaryPT,rightFactor,star,octConj,normSq,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  ring

private theorem outputT_7 (u w p0 p1 q0 q1 l k : R) :
    star (boundaryPT p0 p1) (star (rightFactor u w q0 q1)
      (octConj (l • octConj (boundaryPT p0 p1)+k • rightFactor u w q0 q1))) 7 =
    (l • (normSq (boundaryPT p0 p1) • rightFactor u w q0 q1) +
      k • (normSq (rightFactor u w q0 q1) • boundaryPT p0 p1)) 7 := by
  simp only [boundaryPT,rightFactor,star,octConj,normSq,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  ring

theorem boundaryT_output (u w p0 p1 q0 q1 l k : R) :
    star (boundaryPT p0 p1) (star (rightFactor u w q0 q1)
      (octConj (l • octConj (boundaryPT p0 p1)+k • rightFactor u w q0 q1))) =
    l • (normSq (boundaryPT p0 p1) • rightFactor u w q0 q1) +
      k • (normSq (rightFactor u w q0 q1) • boundaryPT p0 p1) := by
  funext n
  fin_cases n
  · exact outputT_0 u w p0 p1 q0 q1 l k
  · exact outputT_1 u w p0 p1 q0 q1 l k
  · exact outputT_2 u w p0 p1 q0 q1 l k
  · exact outputT_3 u w p0 p1 q0 q1 l k
  · exact outputT_4 u w p0 p1 q0 q1 l k
  · exact outputT_5 u w p0 p1 q0 q1 l k
  · exact outputT_6 u w p0 p1 q0 q1 l k
  · exact outputT_7 u w p0 p1 q0 q1 l k

variable {K : Type*} [Field K] [CharZero K]

/-- Literal negative identity operator, including its signed normalization. -/
theorem boundaryS_operator (u t w p0 p1 q0 q1 : K) (v : Fin 8 → K)
    (hb : t^2=2*(u^2+w^2)) (ha : t≠0) :
    identityOperator (quaternion 0 u t w) (boundaryAS p0 p1 q0 q1) v =
      (-t⁻¹) • star (boundaryPS p0 p1) (star (rightFactor u w q0 q1) v) := by
  have hn : normSq (quaternion 0 u t w)=2*t^2 := by
    rw [normSq_quaternion,← hb]
    ring
  rw [identityOperator,boundaryS_raw_balanced u t w p0 p1 q0 q1 v hb,hn,smul_smul]
  congr 1
  field_simp

omit [CharZero K] in
theorem boundaryS_norm_product (u t w p0 p1 q0 q1 : K)
    (hb : t^2=2*(u^2+w^2))
    (hu : (p0^2+6*p1^2)*(q0^2+q1^2)=1) :
    normSq (boundaryPS p0 p1)*normSq (rightFactor u w q0 q1)=t^2 := by
  rw [boundaryPS_norm,normSq_rightFactor]
  calc
    _ = ((p0^2+6*p1^2)*(q0^2+q1^2))*(2*(u^2+w^2)) := by ring
    _ = _ := by rw [hu,one_mul,← hb]

omit [CharZero K] in
theorem boundaryS_isometry_factor (u t w p0 p1 q0 q1 : K)
    (hb : t^2=2*(u^2+w^2)) (ha : t≠0)
    (hu : (p0^2+6*p1^2)*(q0^2+q1^2)=1) :
    (-t⁻¹)^2*normSq (boundaryPS p0 p1)*normSq (rightFactor u w q0 q1)=1 := by
  rw [mul_assoc, boundaryS_norm_product u t w p0 p1 q0 q1 hb hu]
  field_simp

theorem boundaryS_gram (u t w p0 p1 q0 q1 : ℝ)
    (hb : t^2=2*(u^2+w^2)) (ha : t≠0)
    (hu : (p0^2+6*p1^2)*(q0^2+q1^2)=1) :
    0 < gram2 (boundaryPS p0 p1) (octConj (rightFactor u w q0 q1)) := by
  rw [gram2,boundaryS_orthogonal,normSq_octConj,
    boundaryS_norm_product u t w p0 p1 q0 q1 hb hu]
  simpa using sq_pos_of_ne_zero ha

/-- Literal negative identity operator, including its signed normalization. -/
theorem boundaryT_operator (s u w p0 p1 q0 q1 : K) (v : Fin 8 → K)
    (hb : s^2=2*(u^2+w^2)) (ha : s≠0) :
    identityOperator (quaternion s u 0 w) (boundaryAT p0 p1 q0 q1) v =
      (s⁻¹) • star (boundaryPT p0 p1) (star (rightFactor u w q0 q1) v) := by
  have hn : normSq (quaternion s u 0 w)=2*s^2 := by
    rw [normSq_quaternion,← hb]
    ring
  rw [identityOperator,boundaryT_raw_balanced s u w p0 p1 q0 q1 v hb,hn,smul_smul]
  congr 1
  field_simp

omit [CharZero K] in
theorem boundaryT_norm_product (s u w p0 p1 q0 q1 : K)
    (hb : s^2=2*(u^2+w^2))
    (hu : (p0^2+3*p1^2)*(q0^2+q1^2)=1) :
    normSq (boundaryPT p0 p1)*normSq (rightFactor u w q0 q1)=s^2 := by
  rw [boundaryPT_norm,normSq_rightFactor]
  calc
    _ = ((p0^2+3*p1^2)*(q0^2+q1^2))*(2*(u^2+w^2)) := by ring
    _ = _ := by rw [hu,one_mul,← hb]

omit [CharZero K] in
theorem boundaryT_isometry_factor (s u w p0 p1 q0 q1 : K)
    (hb : s^2=2*(u^2+w^2)) (ha : s≠0)
    (hu : (p0^2+3*p1^2)*(q0^2+q1^2)=1) :
    (s⁻¹)^2*normSq (boundaryPT p0 p1)*normSq (rightFactor u w q0 q1)=1 := by
  rw [mul_assoc, boundaryT_norm_product s u w p0 p1 q0 q1 hb hu]
  field_simp

theorem boundaryT_gram (s u w p0 p1 q0 q1 : ℝ)
    (hb : s^2=2*(u^2+w^2)) (ha : s≠0)
    (hu : (p0^2+3*p1^2)*(q0^2+q1^2)=1) :
    0 < gram2 (boundaryPT p0 p1) (octConj (rightFactor u w q0 q1)) := by
  rw [gram2,boundaryT_orthogonal,normSq_octConj,
    boundaryT_norm_product s u w p0 p1 q0 q1 hb hu]
  simpa using sq_pos_of_ne_zero ha

end DesertOctavian.V144

