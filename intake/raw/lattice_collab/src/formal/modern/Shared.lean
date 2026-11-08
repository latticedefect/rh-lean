import DefectKernel

namespace DesertOctavian.V134

variable {R : Type*} [CommRing R]

def h : Fin 8 → R := ![0,0,0,0,1,0,0,0]

def outer (b v : Fin 8 → R) : Fin 8 → R :=
  star b (star h (star (octConj b) v))

def quaternion (s u t w : R) : Fin 8 → R := ![s,u,0,0,t,w,0,0]

def circle (x y : R) : Fin 8 → R := ![x,0,0,0,y,0,0,0]

def leftFactor (s t : R) : Fin 8 → R := circle (2*t) (-2*s)

def rightFactor (u w x y : R) : Fin 8 → R :=
  ![0,u*x-w*y,0,0,0,u*y+w*x,0,0]

def imbalance (s u t w : R) : R := s^2+t^2-2*u^2-2*w^2

private theorem decomposition_0 (s u t w x y : R) (v : Fin 8 → R) :
    fieldMul (circle x y) (outer (quaternion s u t w) v) 0 =
      (star (leftFactor s t) (star (rightFactor u w x y) v) +
        imbalance s u t w • fieldMul (circle x y) (star h v)) 0 := by
  simp only [circle, outer, quaternion, leftFactor, rightFactor, imbalance, h,
    fieldMul, star, octConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private theorem decomposition_1 (s u t w x y : R) (v : Fin 8 → R) :
    fieldMul (circle x y) (outer (quaternion s u t w) v) 1 =
      (star (leftFactor s t) (star (rightFactor u w x y) v) +
        imbalance s u t w • fieldMul (circle x y) (star h v)) 1 := by
  simp only [circle, outer, quaternion, leftFactor, rightFactor, imbalance, h,
    fieldMul, star, octConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private theorem decomposition_2 (s u t w x y : R) (v : Fin 8 → R) :
    fieldMul (circle x y) (outer (quaternion s u t w) v) 2 =
      (star (leftFactor s t) (star (rightFactor u w x y) v) +
        imbalance s u t w • fieldMul (circle x y) (star h v)) 2 := by
  simp only [circle, outer, quaternion, leftFactor, rightFactor, imbalance, h,
    fieldMul, star, octConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private theorem decomposition_3 (s u t w x y : R) (v : Fin 8 → R) :
    fieldMul (circle x y) (outer (quaternion s u t w) v) 3 =
      (star (leftFactor s t) (star (rightFactor u w x y) v) +
        imbalance s u t w • fieldMul (circle x y) (star h v)) 3 := by
  simp only [circle, outer, quaternion, leftFactor, rightFactor, imbalance, h,
    fieldMul, star, octConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private theorem decomposition_4 (s u t w x y : R) (v : Fin 8 → R) :
    fieldMul (circle x y) (outer (quaternion s u t w) v) 4 =
      (star (leftFactor s t) (star (rightFactor u w x y) v) +
        imbalance s u t w • fieldMul (circle x y) (star h v)) 4 := by
  simp only [circle, outer, quaternion, leftFactor, rightFactor, imbalance, h,
    fieldMul, star, octConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private theorem decomposition_5 (s u t w x y : R) (v : Fin 8 → R) :
    fieldMul (circle x y) (outer (quaternion s u t w) v) 5 =
      (star (leftFactor s t) (star (rightFactor u w x y) v) +
        imbalance s u t w • fieldMul (circle x y) (star h v)) 5 := by
  simp only [circle, outer, quaternion, leftFactor, rightFactor, imbalance, h,
    fieldMul, star, octConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private theorem decomposition_6 (s u t w x y : R) (v : Fin 8 → R) :
    fieldMul (circle x y) (outer (quaternion s u t w) v) 6 =
      (star (leftFactor s t) (star (rightFactor u w x y) v) +
        imbalance s u t w • fieldMul (circle x y) (star h v)) 6 := by
  simp only [circle, outer, quaternion, leftFactor, rightFactor, imbalance, h,
    fieldMul, star, octConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private theorem decomposition_7 (s u t w x y : R) (v : Fin 8 → R) :
    fieldMul (circle x y) (outer (quaternion s u t w) v) 7 =
      (star (leftFactor s t) (star (rightFactor u w x y) v) +
        imbalance s u t w • fieldMul (circle x y) (star h v)) 7 := by
  simp only [circle, outer, quaternion, leftFactor, rightFactor, imbalance, h,
    fieldMul, star, octConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- The unreduced universal polynomial law, including all parameter degeneracies. -/
theorem circle_outer_decomposition (s u t w x y : R) (v : Fin 8 → R) :
    fieldMul (circle x y) (outer (quaternion s u t w) v) =
      star (leftFactor s t) (star (rightFactor u w x y) v) +
        imbalance s u t w • fieldMul (circle x y) (star h v) := by
  funext i
  fin_cases i
  · exact decomposition_0 s u t w x y v
  · exact decomposition_1 s u t w x y v
  · exact decomposition_2 s u t w x y v
  · exact decomposition_3 s u t w x y v
  · exact decomposition_4 s u t w x y v
  · exact decomposition_5 s u t w x y v
  · exact decomposition_6 s u t w x y v
  · exact decomposition_7 s u t w x y v

theorem balanced_circle_outer (s u t w x y : R) (v : Fin 8 → R)
    (hb : s^2+t^2=2*(u^2+w^2)) :
    fieldMul (circle x y) (outer (quaternion s u t w) v) =
      star (leftFactor s t) (star (rightFactor u w x y) v) := by
  have hz : imbalance s u t w = 0 := by dsimp [imbalance]; linear_combination hb
  rw [circle_outer_decomposition, hz, zero_smul, add_zero]

theorem normSq_quaternion (s u t w : R) :
    normSq (quaternion s u t w) = s^2+t^2+2*(u^2+w^2) := by
  simp only [quaternion, normSq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem normSq_leftFactor (s t : R) :
    normSq (leftFactor s t) = 4*(s^2+t^2) := by
  simp only [leftFactor, circle, normSq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem normSq_rightFactor (u w x y : R) :
    normSq (rightFactor u w x y) = (x^2+y^2)*2*(u^2+w^2) := by
  simp only [rightFactor, normSq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem factor_orthogonal (s t u w x y : R) :
    V133.weightedInner (leftFactor s t) (octConj (rightFactor u w x y)) = 0 := by
  simp [leftFactor, circle, rightFactor, octConj, V133.weightedInner]

theorem octConj_combination (a b : Fin 8 → R) (r s : R) :
    octConj (r • a + s • b) = r • octConj a + s • octConj b := by
  funext i
  fin_cases i <;>
    simp only [octConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

theorem circle_norm (x y : R) (v : Fin 8 → R) :
    normSq (fieldMul (circle x y) v) = (x^2+y^2)*normSq v := by
  simp only [normSq, fieldMul, circle, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem outer_norm (b v : Fin 8 → R) :
    normSq (outer b v) = normSq b^2 * normSq v := by
  simp only [outer, normSq_star, normSq_octConj]
  have hh : normSq (h : Fin 8 → R) = 1 := by simp [h, normSq, Matrix.cons_val]
  rw [hh]
  ring

end DesertOctavian.V134
