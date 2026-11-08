import ClockAlgebra
import PhysicalLifts
import CollisionNormalization
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! Exact integer polynomial models of the actual octavian clock profiles.
The coefficients are those of the original multiplication and field norm;
no finite sampling or chosen replacement profile is used. -/
noncomputable section
namespace DesertOctavian
open MvPolynomial

abbrev ClockPolyZ := MvPolynomial (Fin 8) ℤ
abbrev ClockPolyR := MvPolynomial (Fin 8) ℝ

def rawClockPolynomial (k : VecZ) : ClockPolyZ :=
  fieldNormPoly (star (fun i => C (k i)) (fun i => X i))

def clockDenominator (n : ℕ) : ℝ := 12 ^ 8 * (n : ℝ) ^ 4

def normalizedClockPolynomial (n : ℕ) (k : VecZ) : ClockPolyR :=
  C (clockDenominator n)⁻¹ * map (Int.castRingHom ℝ) (rawClockPolynomial k)

def rawClockCrossGradient (k l : VecZ) (i : Fin 8) : ClockPolyZ :=
  rawClockPolynomial l * pderiv i (rawClockPolynomial k) -
    rawClockPolynomial k * pderiv i (rawClockPolynomial l)

def clockCrossGradient (n : ℕ) (k l : VecZ) (i : Fin 8) : ClockPolyR :=
  normalizedClockPolynomial n l * pderiv i (normalizedClockPolynomial n k) -
    normalizedClockPolynomial n k * pderiv i (normalizedClockPolynomial n l)

theorem rawClockPolynomial_eval (k : VecZ) (y : VecR) :
    eval₂ (Int.castRingHom ℝ) y (rawClockPolynomial k) =
      fieldNormPoly (star (castZ k) y) := by
  let f := eval₂Hom (Int.castRingHom ℝ) y
  have hs := star_map f (fun i => C (k i)) (fun i => X i)
  have hn := fieldNormPoly_map f (star (fun i => C (k i)) (fun i => X i))
  simpa only [rawClockPolynomial, castZ, f, eval₂Hom_C, eval₂Hom_X'] using
    hn.symm.trans (congrArg fieldNormPoly hs.symm)

private theorem homogeneous_nat_mul {R : Type*} [CommRing R]
    {p : MvPolynomial (Fin 8) R} {d : ℕ} (a : ℕ) (hp : p.IsHomogeneous d) :
    ((a : MvPolynomial (Fin 8) R) * p).IsHomogeneous d := by
  simpa only [map_natCast] using hp.C_mul (a : R)

private theorem homogeneous_int_mul {p : ClockPolyZ} {d : ℕ}
    (a : ℤ) (hp : p.IsHomogeneous d) : ((a : ClockPolyZ) * p).IsHomogeneous d := by
  simpa only [map_intCast] using hp.C_mul a

private theorem star_polynomial_homogeneous (k : VecZ) (i : Fin 8) :
    (star (fun j => C (k j)) (fun j => X j) i : ClockPolyZ).IsHomogeneous 1 := by
  have hp (a : ℕ) (j h : Fin 8) :
      ((a : ClockPolyZ) * C (k j) * X h).IsHomogeneous 1 := by
    simpa only [mul_assoc] using
      homogeneous_nat_mul a (isHomogeneous_C_mul_X (k j) h)
  have hn (a : ℕ) (j h : Fin 8) :
      (-(a : ClockPolyZ) * C (k j) * X h).IsHomogeneous 1 := by
    simpa only [neg_mul] using (hp a j h).neg
  fin_cases i <;>
    simp only [star, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  all_goals repeat' apply IsHomogeneous.add
  all_goals first | exact hp _ _ _ | exact hn _ _ _

private theorem normSq_polynomial_homogeneous {R : Type*} [CommRing R]
    (u : Fin 8 → MvPolynomial (Fin 8) R) (hu : ∀ i, (u i).IsHomogeneous 1) :
    (normSq u).IsHomogeneous 2 := by
  have hp (i : Fin 8) : (u i ^ 2).IsHomogeneous 2 := (hu i).pow 2
  unfold normSq
  repeat' apply IsHomogeneous.add
  all_goals first | exact hp _ | exact homogeneous_nat_mul _ (hp _)

private theorem cm2_polynomial_homogeneous {R : Type*} [CommRing R]
    (u : Fin 8 → MvPolynomial (Fin 8) R) (hu : ∀ i, (u i).IsHomogeneous 1) :
    (cm2 u).IsHomogeneous 2 := by
  have hp (a : ℕ) (i j : Fin 8) :
      ((a : MvPolynomial (Fin 8) R) * u i * u j).IsHomogeneous 2 := by
    simpa only [mul_assoc] using homogeneous_nat_mul a ((hu i).mul (hu j))
  unfold cm2
  repeat' apply IsHomogeneous.add
  all_goals exact hp _ _ _

private theorem cm3_polynomial_homogeneous {R : Type*} [CommRing R]
    (u : Fin 8 → MvPolynomial (Fin 8) R) (hu : ∀ i, (u i).IsHomogeneous 1) :
    (cm3 u).IsHomogeneous 2 := by
  have hp (a : ℕ) (i j : Fin 8) :
      ((a : MvPolynomial (Fin 8) R) * u i * u j).IsHomogeneous 2 := by
    simpa only [mul_assoc] using homogeneous_nat_mul a ((hu i).mul (hu j))
  unfold cm3
  repeat' apply IsHomogeneous.add
  all_goals exact hp _ _ _

private theorem cm6_polynomial_homogeneous {R : Type*} [CommRing R]
    (u : Fin 8 → MvPolynomial (Fin 8) R) (hu : ∀ i, (u i).IsHomogeneous 1) :
    (cm6 u).IsHomogeneous 2 := by
  have hp (a : ℕ) (i j : Fin 8) :
      ((a : MvPolynomial (Fin 8) R) * u i * u j).IsHomogeneous 2 := by
    simpa only [mul_assoc] using homogeneous_nat_mul a ((hu i).mul (hu j))
  unfold cm6
  repeat' apply IsHomogeneous.add
  all_goals exact hp _ _ _

private theorem fieldNorm_polynomial_homogeneous {R : Type*} [CommRing R]
    (u : Fin 8 → MvPolynomial (Fin 8) R) (hu : ∀ i, (u i).IsHomogeneous 1) :
    (fieldNormPoly u).IsHomogeneous 8 := by
  have hn := normSq_polynomial_homogeneous u hu
  have hb := cm2_polynomial_homogeneous u hu
  have hc := cm3_polynomial_homogeneous u hu
  have hd := cm6_polynomial_homogeneous u hu
  simpa [fieldNormPoly, mul_assoc] using (((hn.pow 2).add (homogeneous_nat_mul 2 (hb.pow 2))).sub
    (homogeneous_nat_mul 3 (hc.pow 2)) |>.sub
    (homogeneous_nat_mul 6 (hd.pow 2)) |>.pow 2).sub
    (homogeneous_nat_mul 8 (((hn.mul hb).sub
      (homogeneous_nat_mul 3 (hc.mul hd))).pow 2))

theorem rawClockPolynomial_homogeneous (k : VecZ) :
    (rawClockPolynomial k).IsHomogeneous 8 :=
  fieldNorm_polynomial_homogeneous _ (star_polynomial_homogeneous k)

theorem rawClockPolynomial_totalDegree (k : VecZ) :
    (rawClockPolynomial k).totalDegree ≤ 8 :=
  (rawClockPolynomial_homogeneous k).totalDegree_le

theorem rawClockCrossGradient_homogeneous (k l : VecZ) (i : Fin 8) :
    (rawClockCrossGradient k l i).IsHomogeneous 15 :=
  ((rawClockPolynomial_homogeneous l).mul
    (rawClockPolynomial_homogeneous k).pderiv).sub
    ((rawClockPolynomial_homogeneous k).mul
    (rawClockPolynomial_homogeneous l).pderiv)

theorem rawClockCrossGradient_totalDegree (k l : VecZ) (i : Fin 8) :
    (rawClockCrossGradient k l i).totalDegree ≤ 15 :=
  (rawClockCrossGradient_homogeneous k l i).totalDegree_le


theorem clockDenominator_pos {n : ℕ} (hn : 1 ≤ n) : 0 < clockDenominator n := by
  unfold clockDenominator
  have h : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  positivity

theorem normalizedClockPolynomial_eval (n : ℕ) (k : VecZ) (y : VecR) :
    eval y (normalizedClockPolynomial n k) =
      fieldNormPoly (star (castZ k) y) / clockDenominator n := by
  simp only [normalizedClockPolynomial, eval_mul, eval_C, eval_map,
    rawClockPolynomial_eval]
  exact mul_comm _ _

theorem normalizedClockPolynomial_eval_physical {n : ℕ} (hn : 1 ≤ n)
    {k : VecZ} (hk : k ∈ shell n) (y : VecR) :
    eval y (normalizedClockPolynomial n k) =
      fieldNormPoly (leftRotate (physicalVec k) y) := by
  rw [normalizedClockPolynomial_eval,
    fieldNormPoly_leftRotate _ _ (physicalVec_norm_pos hn hk),
    physicalVec_norm_shell hk, physicalVec, star_smul_left, fieldNormPoly_smul]
  simp only [clockDenominator]
  ring

theorem normalizedClockPolynomial_homogeneous (n : ℕ) (k : VecZ) :
    (normalizedClockPolynomial n k).IsHomogeneous 8 :=
  ((rawClockPolynomial_homogeneous k).map (Int.castRingHom ℝ)).C_mul _

theorem normalizedClockPolynomial_totalDegree (n : ℕ) (k : VecZ) :
    (normalizedClockPolynomial n k).totalDegree ≤ 8 :=
  (normalizedClockPolynomial_homogeneous n k).totalDegree_le

/-- The entire normalized cross-gradient has one exact common denominator. -/
theorem clockCrossGradient_integer_form (n : ℕ) (k l : VecZ) (i : Fin 8) :
    clockCrossGradient n k l i =
      C ((clockDenominator n ^ 2)⁻¹) *
        map (Int.castRingHom ℝ) (rawClockCrossGradient k l i) := by
  simp only [clockCrossGradient, normalizedClockPolynomial, pderiv_C_mul,
    pderiv_map, rawClockCrossGradient, map_sub, map_mul]
  rw [← inv_pow, C_pow]
  ring

theorem clockCrossGradient_homogeneous (n : ℕ) (k l : VecZ) (i : Fin 8) :
    (clockCrossGradient n k l i).IsHomogeneous 15 := by
  rw [clockCrossGradient_integer_form]
  exact ((rawClockCrossGradient_homogeneous k l i).map (Int.castRingHom ℝ)).C_mul _

theorem clockCrossGradient_totalDegree (n : ℕ) (k l : VecZ) (i : Fin 8) :
    (clockCrossGradient n k l i).totalDegree ≤ 15 :=
  (clockCrossGradient_homogeneous n k l i).totalDegree_le

theorem normalizedClockPolynomial_coeff (n : ℕ) (k : VecZ) (d : Fin 8 →₀ ℕ) :
    coeff d (normalizedClockPolynomial n k) =
      ((coeff d (rawClockPolynomial k) : ℤ) : ℝ) / clockDenominator n := by
  simp only [normalizedClockPolynomial, coeff_C_mul, coeff_map, Int.coe_castRingHom]
  exact mul_comm _ _

theorem clockCrossGradient_coeff (n : ℕ) (k l : VecZ) (i : Fin 8)
    (d : Fin 8 →₀ ℕ) :
    coeff d (clockCrossGradient n k l i) =
      ((coeff d (rawClockCrossGradient k l i) : ℤ) : ℝ) / clockDenominator n ^ 2 := by
  rw [clockCrossGradient_integer_form, coeff_C_mul, coeff_map]
  exact mul_comm _ _

/-- Arithmetic separation at a nonzero coefficient of the actual cross-gradient. -/
theorem clockCrossGradient_coeff_gap {n : ℕ} (hn : 1 ≤ n)
    (k l : VecZ) (i : Fin 8) (d : Fin 8 →₀ ℕ)
    (hd : coeff d (rawClockCrossGradient k l i) ≠ 0) :
    (12 ^ 16 * (n : ℝ) ^ 8)⁻¹ ≤ |coeff d (clockCrossGradient n k l i)| := by
  have hz : (1 : ℤ) ≤ |coeff d (rawClockCrossGradient k l i)| := by
    have h₁ := abs_nonneg (coeff d (rawClockCrossGradient k l i))
    have h₂ := abs_ne_zero.mpr hd
    omega
  have hzR : (1 : ℝ) ≤ |((coeff d (rawClockCrossGradient k l i) : ℤ) : ℝ)| := by
    exact_mod_cast hz
  rw [clockCrossGradient_coeff, abs_div, abs_of_nonneg (sq_nonneg (clockDenominator n))]
  have hgap := div_le_div_of_nonneg_right hzR
    (le_of_lt (pow_pos (clockDenominator_pos hn) 2))
  convert hgap using 1
  simp only [clockDenominator, one_div]
  ring

/-- A nonzero actual integer cross-gradient supplies a separated real coefficient. -/
theorem clockCrossGradient_exists_coeff_gap {n : ℕ} (hn : 1 ≤ n)
    (k l : VecZ) (i : Fin 8) (hi : rawClockCrossGradient k l i ≠ 0) :
    ∃ d : Fin 8 →₀ ℕ,
      (12 ^ 16 * (n : ℝ) ^ 8)⁻¹ ≤ |coeff d (clockCrossGradient n k l i)| := by
  obtain ⟨d, hd⟩ := exists_coeff_ne_zero hi
  exact ⟨d, clockCrossGradient_coeff_gap hn k l i d hd⟩

/-- Collision of the literal norm profiles is exactly equality in the polynomial model. -/
theorem normalizedClockPolynomial_eq_iff_collision {n : ℕ} (hn : 1 ≤ n)
    (k l : VecZ) :
    normalizedClockPolynomial n k = normalizedClockPolynomial n l ↔
      clockCollision k l := by
  have hD : clockDenominator n ≠ 0 := ne_of_gt (clockDenominator_pos hn)
  constructor
  · intro h
    change clockProfile k = clockProfile l
    funext y
    have he := congrArg (eval y) h
    rw [normalizedClockPolynomial_eval, normalizedClockPolynomial_eval] at he
    exact (div_left_inj' hD).mp he
  · intro h
    apply MvPolynomial.funext
    intro y
    rw [normalizedClockPolynomial_eval, normalizedClockPolynomial_eval]
    exact congrArg (fun a : ℝ => a / clockDenominator n) (congrFun h y)

/-- The gap applies directly to a nonzero component of the normalized polynomial. -/
theorem clockCrossGradient_nonzero_coeff_gap {n : ℕ} (hn : 1 ≤ n)
    (k l : VecZ) (i : Fin 8) (hi : clockCrossGradient n k l i ≠ 0) :
    ∃ d : Fin 8 →₀ ℕ,
      (12 ^ 16 * (n : ℝ) ^ 8)⁻¹ ≤ |coeff d (clockCrossGradient n k l i)| := by
  apply clockCrossGradient_exists_coeff_gap hn
  intro h
  apply hi
  rw [clockCrossGradient_integer_form, h, map_zero, mul_zero]

/-- The cross-gradient is tangent to radial dilations, by the exact Euler identity. -/
theorem clockCrossGradient_radial_zero (n : ℕ) (k l : VecZ) :
    ∑ i : Fin 8, X i * clockCrossGradient n k l i = 0 := by
  have hk := (normalizedClockPolynomial_homogeneous n k).sum_X_mul_pderiv
  have hl := (normalizedClockPolynomial_homogeneous n l).sum_X_mul_pderiv
  calc
    (∑ i : Fin 8, X i * clockCrossGradient n k l i) =
        normalizedClockPolynomial n l *
          (∑ i : Fin 8, X i * pderiv i (normalizedClockPolynomial n k)) -
        normalizedClockPolynomial n k *
          (∑ i : Fin 8, X i * pderiv i (normalizedClockPolynomial n l)) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      unfold clockCrossGradient
      ring
    _ = 0 := by rw [hk, hl]; simp only [nsmul_eq_mul]; ring

#print axioms DesertOctavian.rawClockPolynomial_eval
#print axioms DesertOctavian.normalizedClockPolynomial_eval_physical
#print axioms DesertOctavian.rawClockPolynomial_homogeneous
#print axioms DesertOctavian.clockCrossGradient_totalDegree
#print axioms DesertOctavian.clockCrossGradient_exists_coeff_gap
#print axioms DesertOctavian.normalizedClockPolynomial_eq_iff_collision
#print axioms DesertOctavian.clockCrossGradient_nonzero_coeff_gap
#print axioms DesertOctavian.clockCrossGradient_radial_zero

end DesertOctavian
