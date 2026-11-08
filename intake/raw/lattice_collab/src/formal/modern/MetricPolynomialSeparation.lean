import CrossGradientRigidity

noncomputable section
open scoped BigOperators
open MvPolynomial

namespace DesertOctavian

/-- Fixed diagonal substitution in the original real coordinate polynomials. -/
def diagonalPolynomialScale (a : Fin 8 → ℝ) : ClockPolyR →ₐ[ℝ] ClockPolyR :=
  MvPolynomial.aeval (fun i => C (a i) * X i)

@[simp] theorem diagonalPolynomialScale_C (a : Fin 8 → ℝ) (r : ℝ) :
    diagonalPolynomialScale a (C r) = C r := by
  simp [diagonalPolynomialScale]

@[simp] theorem diagonalPolynomialScale_X (a : Fin 8 → ℝ) (i : Fin 8) :
    diagonalPolynomialScale a (X i) = C (a i) * X i := by
  simp [diagonalPolynomialScale]

theorem diagonalPolynomialScale_monomial (a : Fin 8 → ℝ) (d : Fin 8 →₀ ℕ) (r : ℝ) :
    diagonalPolynomialScale a (monomial d r) =
      monomial d (r * d.prod (fun i m => a i ^ m)) := by
  simp only [monomial_eq, map_mul, diagonalPolynomialScale_C,
    Finsupp.prod, map_prod, map_pow, diagonalPolynomialScale_X,
    mul_pow, Finset.prod_mul_distrib]
  ring

theorem diagonalPolynomialScale_coeff (a : Fin 8 → ℝ) (P : ClockPolyR)
    (d : Fin 8 →₀ ℕ) :
    coeff d (diagonalPolynomialScale a P) =
      coeff d P * d.prod (fun i m => a i ^ m) := by
  classical
  conv_lhs => rw [P.as_sum]
  simp only [map_sum, diagonalPolynomialScale_monomial, coeff_sum, coeff_monomial]
  by_cases hd : d ∈ P.support
  · simp [hd]
  · simp [hd, notMem_support_iff.mp hd]

theorem diagonalPolynomialScale_eval (a y : Fin 8 → ℝ) (P : ClockPolyR) :
    eval y (diagonalPolynomialScale a P) = eval (fun i => a i * y i) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem diagonalPolynomialScale_pderiv (a : Fin 8 → ℝ) (P : ClockPolyR)
    (i : Fin 8) :
    pderiv i (diagonalPolynomialScale a P) =
      C (a i) * diagonalPolynomialScale a (pderiv i P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq, mul_add]
  | mul_X p j hp =>
    by_cases hij : j = i
    · subst j
      simp [hp]
      ring
    · simp [hp, hij]
      ring

theorem diagonalPolynomialScale_homogeneous (a : Fin 8 → ℝ) (P : ClockPolyR)
    (d : ℕ) (hP : P.IsHomogeneous d) :
    (diagonalPolynomialScale a P).IsHomogeneous d := by
  intro m hm
  apply hP
  intro hz
  apply hm
  rw [diagonalPolynomialScale_coeff, hz, zero_mul]

/-- Reciprocal metric weights: `unweigh` sends orthonormal coordinates to these
scaled original coordinates. -/
def clockCoordinateScale (i : Fin 8) : ℝ := (Real.sqrt (clockWeight i))⁻¹

theorem clockCoordinateScale_pos (i : Fin 8) : 0 < clockCoordinateScale i := by
  exact inv_pos.mpr (Real.sqrt_pos.mpr (clockWeight_pos i))

theorem clockCoordinateScale_lower (i : Fin 8) : (1 / 6 : ℝ) ≤ clockCoordinateScale i := by
  have hw : clockWeight i ≤ 36 := by fin_cases i <;> norm_num [clockWeight]
  have hs : Real.sqrt (clockWeight i) ≤ 6 := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by norm_num, by norm_num at hw ⊢; exact hw⟩
  simpa only [clockCoordinateScale, one_div] using
    (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (clockWeight_pos i)) hs)

theorem clockCoordinateScale_unweigh (v : ClockEuclidean) :
    (fun i => clockCoordinateScale i * v i) = unweigh v := by
  funext i
  simp only [clockCoordinateScale, unweigh_apply, div_eq_mul_inv, mul_comm]

/-- The actual normalized field profile in orthonormal coordinates. -/
def orthonormalClockPolynomial (n : ℕ) (k : VecZ) : ClockPolyR :=
  diagonalPolynomialScale clockCoordinateScale (normalizedClockPolynomial n k)

/-- Polynomial cross-gradient of the actual profiles, now in the Euclidean metric. -/
def orthonormalClockCrossGradient (n : ℕ) (k l : VecZ) (i : Fin 8) : ClockPolyR :=
  orthonormalClockPolynomial n l * pderiv i (orthonormalClockPolynomial n k) -
    orthonormalClockPolynomial n k * pderiv i (orthonormalClockPolynomial n l)

theorem orthonormalClockPolynomial_eval (n : ℕ) (k : VecZ) (v : ClockEuclidean) :
    eval (fun i => v i) (orthonormalClockPolynomial n k) =
      eval (unweigh v) (normalizedClockPolynomial n k) := by
  rw [orthonormalClockPolynomial, diagonalPolynomialScale_eval,
    clockCoordinateScale_unweigh]

theorem orthonormalClockPolynomial_eval_physical {n : ℕ} (hn : 1 ≤ n)
    {k : VecZ} (hk : k ∈ shell n) (v : ClockEuclidean) :
    eval (fun i => v i) (orthonormalClockPolynomial n k) =
      fieldNormPoly (leftRotate (physicalVec k) (unweigh v)) := by
  rw [orthonormalClockPolynomial_eval, normalizedClockPolynomial_eval_physical hn hk]

theorem orthonormalClockPolynomial_eval_sphereProfile {n : ℕ} (hn : 1 ≤ n)
    {k : VecZ} (hk : k ∈ shell n) (y : ClockSphere) :
    eval (fun i => (y : ClockEuclidean) i) (orthonormalClockPolynomial n k) =
      sphereRotationProfile (clockRotation (physicalVec k) (physicalVec_norm_pos hn hk)) y := by
  rw [orthonormalClockPolynomial_eval,
    normalizedClockPolynomial_eval_sphereProfile hn hk]

theorem orthonormalClockCrossGradient_covector (n : ℕ) (k l : VecZ) (i : Fin 8) :
    orthonormalClockCrossGradient n k l i =
      C (clockCoordinateScale i) *
        diagonalPolynomialScale clockCoordinateScale (clockCrossGradient n k l i) := by
  simp only [orthonormalClockCrossGradient, orthonormalClockPolynomial,
    diagonalPolynomialScale_pderiv, clockCrossGradient, map_sub, map_mul]
  ring

theorem orthonormalClockPolynomial_homogeneous (n : ℕ) (k : VecZ) :
    (orthonormalClockPolynomial n k).IsHomogeneous 8 :=
  diagonalPolynomialScale_homogeneous _ _ _ (normalizedClockPolynomial_homogeneous n k)

theorem orthonormalClockCrossGradient_homogeneous (n : ℕ) (k l : VecZ) (i : Fin 8) :
    (orthonormalClockCrossGradient n k l i).IsHomogeneous 15 := by
  rw [orthonormalClockCrossGradient_covector]
  exact (diagonalPolynomialScale_homogeneous _ _ _
    (clockCrossGradient_homogeneous n k l i)).C_mul _

theorem orthonormalClockCrossGradient_totalDegree (n : ℕ) (k l : VecZ) (i : Fin 8) :
    (orthonormalClockCrossGradient n k l i).totalDegree ≤ 15 :=
  (orthonormalClockCrossGradient_homogeneous n k l i).totalDegree_le

theorem orthonormalClockCrossGradient_coeff (n : ℕ) (k l : VecZ) (i : Fin 8)
    (d : Fin 8 →₀ ℕ) :
    coeff d (orthonormalClockCrossGradient n k l i) =
      clockCoordinateScale i * (coeff d (clockCrossGradient n k l i) *
        d.prod (fun j m => clockCoordinateScale j ^ m)) := by
  rw [orthonormalClockCrossGradient_covector, coeff_C_mul,
    diagonalPolynomialScale_coeff]

theorem clockCoordinateScale_monomial_lower (d : Fin 8 →₀ ℕ) :
    (1 / 6 : ℝ) ^ d.degree ≤ d.prod (fun j m => clockCoordinateScale j ^ m) := by
  classical
  rw [Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod
  · intro i hi
    positivity
  · intro i hi
    exact pow_le_pow_left₀ (by norm_num) (clockCoordinateScale_lower i) _

/-- The metric conversion loses at most the explicit constant `6^16`:
15 factors from the monomial and one from the covector component. -/
theorem orthonormalClockCrossGradient_coeff_lower (n : ℕ) (k l : VecZ)
    (i : Fin 8) (d : Fin 8 →₀ ℕ) (hd : coeff d (clockCrossGradient n k l i) ≠ 0) :
    (1 / 6 : ℝ)^16 * |coeff d (clockCrossGradient n k l i)| ≤
      |coeff d (orthonormalClockCrossGradient n k l i)| := by
  have hdeg : d.degree = 15 := by
    exact Classical.byContradiction fun h => hd
      ((clockCrossGradient_homogeneous n k l i).coeff_eq_zero h)
  have hm := clockCoordinateScale_monomial_lower d
  rw [hdeg] at hm
  have hmpos : 0 ≤ d.prod (fun j m => clockCoordinateScale j ^ m) :=
    le_trans (by positivity) hm
  rw [orthonormalClockCrossGradient_coeff, abs_mul, abs_mul,
    abs_of_pos (clockCoordinateScale_pos i), abs_of_nonneg hmpos]
  calc
    (1 / 6 : ℝ)^16 * |coeff d (clockCrossGradient n k l i)| =
        (1/6:ℝ) * (|coeff d (clockCrossGradient n k l i)| * (1/6:ℝ)^15) := by ring
    _ ≤ clockCoordinateScale i *
        (|coeff d (clockCrossGradient n k l i)| *
          d.prod (fun j m => clockCoordinateScale j ^ m)) := by
      apply mul_le_mul (clockCoordinateScale_lower i)
      · exact mul_le_mul_of_nonneg_left hm (abs_nonneg _)
      · positivity
      · exact (clockCoordinateScale_pos i).le

/-- An absolute metric-adjusted coefficient gap for every actual noncollision.
No sphere supremum or oscillatory estimate is assumed. -/
theorem orthonormal_clock_noncollision_coefficient_separation {n : ℕ} (hn : 1 ≤ n)
    {k l : VecZ} (hk : k ∈ shell n) (hl : l ∈ shell n) (hkl : ¬ clockCollision k l) :
    ∃ i : Fin 8, ∃ d : Fin 8 →₀ ℕ,
      (6^16 * 12^16 : ℝ)⁻¹ * (n : ℝ)⁻¹ ^ 8 ≤
        |coeff d (orthonormalClockCrossGradient n k l i)| := by
  obtain ⟨i, d, hd⟩ := clock_noncollision_coefficient_separation hn hk hl hkl
  have hnpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hgap : 0 < (12^16 * (n:ℝ)^8)⁻¹ := by positivity
  have hd0 : coeff d (clockCrossGradient n k l i) ≠ 0 :=
    abs_pos.mp (lt_of_lt_of_le hgap hd)
  refine ⟨i, d, ?_⟩
  calc
    (6^16 * 12^16 : ℝ)⁻¹ * (n : ℝ)⁻¹ ^ 8 =
        (1/6:ℝ)^16 * (12^16 * (n:ℝ)^8)⁻¹ := by
      simp only [mul_inv_rev, inv_pow, one_div]
      ring
    _ ≤ (1/6:ℝ)^16 * |coeff d (clockCrossGradient n k l i)| :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    _ ≤ |coeff d (orthonormalClockCrossGradient n k l i)| :=
      orthonormalClockCrossGradient_coeff_lower n k l i d hd0

/-- Euler's identity after the correct covector transformation. -/
theorem orthonormalClockCrossGradient_radial_zero (n : ℕ) (k l : VecZ) :
    ∑ i : Fin 8, X i * orthonormalClockCrossGradient n k l i = 0 := by
  have h := congrArg (diagonalPolynomialScale clockCoordinateScale)
    (clockCrossGradient_radial_zero n k l)
  simpa only [map_sum, map_mul, diagonalPolynomialScale_X, map_zero,
    orthonormalClockCrossGradient_covector, mul_assoc, mul_left_comm] using h

/-- The polynomial vector of cross-gradient components in the Euclidean metric. -/
def orthonormalClockCrossGradientVector (n : ℕ) (k l : VecZ)
    (v : ClockEuclidean) : ClockEuclidean :=
  WithLp.toLp 2 (fun i => eval (fun j => v j) (orthonormalClockCrossGradient n k l i))

@[simp] theorem orthonormalClockCrossGradientVector_apply (n : ℕ) (k l : VecZ)
    (v : ClockEuclidean) (i : Fin 8) :
    orthonormalClockCrossGradientVector n k l v i =
      eval (fun j => v j) (orthonormalClockCrossGradient n k l i) := rfl

theorem orthonormalClockCrossGradient_inner_radial (n : ℕ) (k l : VecZ)
    (v : ClockEuclidean) :
    inner ℝ v (orthonormalClockCrossGradientVector n k l v) = 0 := by
  have h := congrArg (eval (fun j => v j)) (orthonormalClockCrossGradient_radial_zero n k l)
  simpa only [eval_sum, eval_mul, eval_X, eval_zero, PiLp.inner_apply,
    orthonormalClockCrossGradientVector_apply, RCLike.inner_apply,
    conj_trivial, mul_comm] using h

end DesertOctavian
