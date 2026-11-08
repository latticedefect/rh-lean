import ContinuationObstruction

/-! Quadratic states for the actual radical-coordinate octavian multiplication.
The state retains size and all coordinate cross-products, modulo one global
sign. Its laws cover multiplication and the stated even readout, not addition
or recovery of an arbitrary history from its endpoint. -/
namespace DesertOctavian.V130

abbrev QuadraticState := Fin 8 → Fin 8 → ℝ

def quadraticState (x : VecR) : QuadraticState := fun i j => x i * x j

def coordinateBasis (a : Fin 8) : VecR := fun i => if a = i then 1 else 0

def starCoefficient (i a b : Fin 8) : ℝ :=
  star (coordinateBasis a) (coordinateBasis b) i

theorem star_add_left (x y z : VecR) : star (x + y) z = star x z + star y z := by
  funext i
  fin_cases i <;>
    simp only [star, Pi.add_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk] <;> ring

def rightLinear (y : VecR) : VecR →ₗ[ℝ] VecR where
  toFun := fun x => star x y
  map_add' := fun x z => star_add_left x z y
  map_smul' := fun a x => star_smul_left a x y

theorem coordinate_expansion (x : VecR) :
    (∑ a : Fin 8, x a • coordinateBasis a) = x := by
  funext i
  simp [coordinateBasis, Finset.sum_apply]

theorem star_coordinate_expansion (x y : VecR) (i : Fin 8) :
    star x y i = ∑ a : Fin 8, ∑ b : Fin 8, starCoefficient i a b * x a * y b := by
  calc
    star x y i = rightLinear y (∑ a : Fin 8, x a • coordinateBasis a) i := by
      rw [coordinate_expansion]; rfl
    _ = ∑ a : Fin 8, x a * star (coordinateBasis a) y i := by
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, rightLinear, LinearMap.coe_mk, AddHom.coe_mk]
    _ = ∑ a : Fin 8, ∑ b : Fin 8, starCoefficient i a b * x a * y b := by
      apply Finset.sum_congr rfl
      intro a _
      have h : star (coordinateBasis a) y i =
          ∑ b : Fin 8, y b * star (coordinateBasis a) (coordinateBasis b) i := by
        calc
          _ = leftLinear (coordinateBasis a) (∑ b : Fin 8, y b • coordinateBasis b) i := by
            rw [coordinate_expansion]; rfl
          _ = _ := by
            simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
              smul_eq_mul, leftLinear, LinearMap.coe_mk, AddHom.coe_mk]
      rw [h, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      dsimp [starCoefficient]
      ring

/-- Explicit finite bilinear update; coefficients are evaluations of actual star. -/
def liftedStar (P Q : QuadraticState) : QuadraticState := fun i j =>
  ∑ a : Fin 8, ∑ b : Fin 8, ∑ c : Fin 8, ∑ d : Fin 8,
    starCoefficient i a b * starCoefficient j c d * P a c * Q b d

theorem liftedStar_add_left (P Q R : QuadraticState) :
    liftedStar (P + Q) R = liftedStar P R + liftedStar Q R := by
  funext i j
  simp only [liftedStar, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem liftedStar_add_right (P Q R : QuadraticState) :
    liftedStar P (Q + R) = liftedStar P Q + liftedStar P R := by
  funext i j
  simp only [liftedStar, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem liftedStar_smul_left (r : ℝ) (P Q : QuadraticState) :
    liftedStar (r • P) Q = r • liftedStar P Q := by
  funext i j
  simp only [liftedStar, Pi.smul_apply, smul_eq_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  ring

theorem liftedStar_smul_right (r : ℝ) (P Q : QuadraticState) :
    liftedStar P (r • Q) = r • liftedStar P Q := by
  funext i j
  simp only [liftedStar, Pi.smul_apply, smul_eq_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  ring

theorem quadraticState_star (x y : VecR) :
    quadraticState (star x y) = liftedStar (quadraticState x) (quadraticState y) := by
  funext i j
  simp only [quadraticState, liftedStar, star_coordinate_expansion]
  simp_rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  ring

def stateNorm (P : QuadraticState) : ℝ :=
  P 0 0 + 2 * P 1 1 + 3 * P 2 2 + 6 * P 3 3 +
  P 4 4 + 2 * P 5 5 + 3 * P 6 6 + 6 * P 7 7

def stateCm2 (P : QuadraticState) : ℝ :=
  2 * P 0 1 + 6 * P 2 3 + 2 * P 4 5 + 6 * P 6 7

def stateCm3 (P : QuadraticState) : ℝ :=
  2 * P 0 2 + 4 * P 1 3 + 2 * P 4 6 + 4 * P 5 7

def stateCm6 (P : QuadraticState) : ℝ :=
  2 * P 0 3 + 2 * P 1 2 + 2 * P 4 7 + 2 * P 5 6

theorem state_modulus (x : VecR) :
    stateNorm (quadraticState x) = normSq x ∧
    stateCm2 (quadraticState x) = cm2 x ∧
    stateCm3 (quadraticState x) = cm3 x ∧
    stateCm6 (quadraticState x) = cm6 x := by
  simp only [stateNorm, stateCm2, stateCm3, stateCm6, quadraticState,
    normSq, cm2, cm3, cm6]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

/-- Quartic polynomial in P, equal to nine times the actual field-norm polynomial. -/
def stateInteger (P : QuadraticState) : ℝ :=
  9 * ((stateNorm P ^ 2 + 2 * stateCm2 P ^ 2 - 3 * stateCm3 P ^ 2 -
    6 * stateCm6 P ^ 2) ^ 2 -
    8 * (stateNorm P * stateCm2 P - 3 * stateCm3 P * stateCm6 P) ^ 2)

theorem stateInteger_eq (x : VecR) :
    stateInteger (quadraticState x) = 9 * fieldNormPoly x := by
  rcases state_modulus x with ⟨hN, h2, h3, h6⟩
  simp only [stateInteger, fieldNormPoly, hN, h2, h3, h6]

/-- Same total real-log convention as the imported coordinate phase, including zero. -/
noncomputable def statePhase (t : ℝ) (P : QuadraticState) : ℂ :=
  Complex.exp (Complex.I * ((-(t / 8) * Real.log (stateInteger P / 9) : ℝ) : ℂ))

theorem statePhase_eq (t : ℝ) (x : VecR) :
    statePhase t (quadraticState x) = coordinatePhase t x := by
  have h : stateInteger (quadraticState x) / 9 = fieldNormPoly x := by
    rw [stateInteger_eq]
    ring
  simp only [statePhase, coordinatePhase, h]

theorem stateInteger_lattice (c : VecZ) :
    stateInteger (quadraticState (physicalVec (latticeVec c))) =
      (latticeFieldInteger c : ℝ) := by
  rw [stateInteger_eq, latticeFieldInteger_eval]

theorem stateInteger_physical_integral {k : VecZ} (hk : IsOctavian k) :
    ∃ a : ℤ, stateInteger (quadraticState (physicalVec k)) = (a : ℝ) := by
  rw [stateInteger_eq]
  exact physical_fieldNorm_integral hk

theorem quadraticState_neg (x : VecR) : quadraticState (-x) = quadraticState x := by
  funext i j
  simp [quadraticState]

theorem quadraticState_eq_iff (x y : VecR) :
    quadraticState x = quadraticState y ↔ y = x ∨ y = -x := by
  constructor
  · intro h
    by_cases hx : x = 0
    · left
      rw [hx]
      funext i
      have hi := congrFun (congrFun h i) i
      simp only [quadraticState, hx, Pi.zero_apply, zero_mul] at hi
      exact (mul_self_eq_zero.mp hi.symm)
    · have hex : ∃ k, x k ≠ 0 := by
        by_contra hn
        push_neg at hn
        exact hx (funext hn)
      obtain ⟨k, hk⟩ := hex
      have hkk := congrFun (congrFun h k) k
      change x k * x k = y k * y k at hkk
      have hs : y k = x k ∨ y k = -x k := by
        have hf : (y k - x k) * (y k + x k) = 0 := by nlinarith [hkk]
        rcases mul_eq_zero.mp hf with hminus | hplus
        · left; linarith
        · right; linarith
      rcases hs with hs | hs
      · left
        funext i
        have hi := congrFun (congrFun h i) k
        change x i * x k = y i * y k at hi
        rw [hs] at hi
        exact (mul_right_cancel₀ hk hi).symm
      · right
        funext i
        have hi := congrFun (congrFun h i) k
        change x i * x k = y i * y k at hi
        rw [hs] at hi
        have he : (-x i) * x k = y i * x k := by nlinarith [hi]
        exact (mul_right_cancel₀ hk he).symm
  · rintro (rfl | rfl)
    · rfl
    · exact (quadraticState_neg x).symm

theorem quadraticState_smul (a : ℝ) (x : VecR) :
    quadraticState (a • x) = a ^ 2 • quadraticState x := by
  funext i j
  simp only [quadraticState, Pi.smul_apply, smul_eq_mul]
  ring

/-- The denominator is the norm, because P is quadratic in vector coordinates. -/
noncomputable def liftedRotate (P Q : QuadraticState) : QuadraticState :=
  (stateNorm P)⁻¹ • liftedStar P Q

theorem quadraticState_leftRotate (x y : VecR) (hx : 0 < normSq x) :
    quadraticState (leftRotate x y) =
      liftedRotate (quadraticState x) (quadraticState y) := by
  rw [leftRotate, quadraticState_smul, quadraticState_star]
  simp only [liftedRotate, (state_modulus x).1, inv_pow, Real.sq_sqrt hx.le]

end DesertOctavian.V130
