import CutCoefficients

open Finset

namespace DesertRoot

theorem sqrt_two_gt_one : (1 : ℝ) < Real.sqrt 2 := by
  have hs := Real.sqrt_nonneg (2 : ℝ)
  have he := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  nlinarith

/-- A finite geometric bound; no convergence or infinite-series input. -/
theorem geometric_window_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (J : ℕ) :
    (∑ j ∈ Finset.Icc 1 J, r ^ j) ≤ r / (1 - r) := by
  have hset : Finset.Icc 1 J = Finset.Ico 1 (J + 1) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  apply (le_div_iff₀ (sub_pos.mpr hr1)).mpr
  rw [hset, geom_sum_Ico_mul_neg r (by omega), pow_one]
  exact sub_le_self _ (pow_nonneg hr0 _)

theorem dyadic_rpow (j : ℕ) :
    ((2 : ℝ) ^ j) ^ (-(1 / 2 : ℝ)) = (Real.sqrt 2)⁻¹ ^ j := by
  rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
    mul_comm (j : ℝ), Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_eq_rpow]

/-- Uniform control for the entire finite dyadic correction with arbitrary
bounded real multipliers, retaining every exponent from 1 through J. -/
theorem dyadic_weighted_correction_bound (q : ℝ) (hq : |q| ≤ 1)
    (J : ℕ) (w : ℕ → ℝ) (hw : ∀ j ∈ Finset.Icc 1 J, |w j| ≤ 1) :
    |∑ j ∈ Finset.Icc 1 J,
      (-1 : ℝ) ^ (j - 1) * q ^ j * Real.log 2 * (Real.sqrt 2)⁻¹ ^ j * w j| ≤
      Real.log 2 / (Real.sqrt 2 - 1) := by
  have hs0 : (0 : ℝ) < Real.sqrt 2 := lt_trans zero_lt_one sqrt_two_gt_one
  have hr0 : (0 : ℝ) ≤ (Real.sqrt 2)⁻¹ := le_of_lt (inv_pos.mpr hs0)
  have hr1 : (Real.sqrt 2)⁻¹ < (1 : ℝ) := inv_lt_one_of_one_lt₀ sqrt_two_gt_one
  have hl : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hterm (j : ℕ) (hj : j ∈ Finset.Icc 1 J) :
      |(-1 : ℝ) ^ (j - 1) * q ^ j * Real.log 2 * (Real.sqrt 2)⁻¹ ^ j * w j| ≤
        Real.log 2 * (Real.sqrt 2)⁻¹ ^ j := by
    simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos hl, abs_of_nonneg hr0]
    have hqw : |q| ^ j * |w j| ≤ 1 :=
      mul_le_one₀ (pow_le_one₀ (abs_nonneg q) hq) (abs_nonneg _) (hw j hj)
    calc
      _ = (|q| ^ j * |w j|) * (Real.log 2 * (Real.sqrt 2)⁻¹ ^ j) := by ring
      _ ≤ 1 * (Real.log 2 * (Real.sqrt 2)⁻¹ ^ j) :=
        mul_le_mul_of_nonneg_right hqw (mul_nonneg hl.le (pow_nonneg hr0 j))
      _ = _ := one_mul _
  have hratio : (Real.sqrt 2)⁻¹ / (1 - (Real.sqrt 2)⁻¹) =
      1 / (Real.sqrt 2 - 1) := by
    have hsne : Real.sqrt 2 ≠ 0 := hs0.ne'
    have hsm : Real.sqrt 2 - 1 ≠ 0 := (sub_pos.mpr sqrt_two_gt_one).ne'
    have hrne : 1 - (Real.sqrt 2)⁻¹ ≠ 0 := (sub_pos.mpr hr1).ne'
    field_simp
  calc
    _ ≤ ∑ j ∈ Finset.Icc 1 J,
        |(-1 : ℝ) ^ (j - 1) * q ^ j * Real.log 2 * (Real.sqrt 2)⁻¹ ^ j * w j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.Icc 1 J, Real.log 2 * (Real.sqrt 2)⁻¹ ^ j :=
      Finset.sum_le_sum hterm
    _ = Real.log 2 * ∑ j ∈ Finset.Icc 1 J, (Real.sqrt 2)⁻¹ ^ j := by rw [Finset.mul_sum]
    _ ≤ Real.log 2 * ((Real.sqrt 2)⁻¹ / (1 - (Real.sqrt 2)⁻¹)) :=
      mul_le_mul_of_nonneg_left (geometric_window_le hr0 hr1 J) hl.le
    _ = _ := by rw [hratio]; ring

/-- The original logarithmic taper stays between zero and one at all
dyadic frequencies covered by the finite exponent cutoff. -/
theorem dyadic_taper_bounds {X : ℝ} {J j : ℕ} (hX : 2 ≤ X)
    (hcut : (2 : ℝ) ^ J ≤ X) (hj : j ≤ J) :
    0 ≤ 1 - Real.log ((2 : ℝ) ^ j) / Real.log X ∧
      1 - Real.log ((2 : ℝ) ^ j) / Real.log X ≤ 1 := by
  have hlogX : 0 < Real.log X := Real.log_pos (lt_of_lt_of_le (by norm_num) hX)
  have hpow : (2 : ℝ) ^ j ≤ X :=
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj).trans hcut
  have hl0 : 0 ≤ Real.log ((2 : ℝ) ^ j) :=
    Real.log_nonneg (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hl1 : Real.log ((2 : ℝ) ^ j) ≤ Real.log X :=
    Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) j) hpow
  have hdiv0 := div_nonneg hl0 hlogX.le
  have hdiv1 := (div_le_one hlogX).mpr hl1
  constructor <;> linarith

/-- The complete finite tapered cosine correction at the original height.
This definition is a finite sum and makes no analytic quotient assertion. -/
noncomputable def dyadicCorrection (q X t : ℝ) (J : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 J, (-1 : ℝ) ^ (j - 1) * q ^ j * Real.log 2 *
    ((2 : ℝ) ^ j) ^ (-(1 / 2 : ℝ)) *
    (1 - Real.log ((2 : ℝ) ^ j) / Real.log X) * Real.cos (t * Real.log ((2 : ℝ) ^ j))

theorem dyadicCorrection_bound {q X : ℝ} (hq : |q| ≤ 1) (hX : 2 ≤ X)
    (J : ℕ) (hcut : (2 : ℝ) ^ J ≤ X) (t : ℝ) :
    |dyadicCorrection q X t J| ≤ Real.log 2 / (Real.sqrt 2 - 1) := by
  let w : ℕ → ℝ := fun j =>
    (1 - Real.log ((2 : ℝ) ^ j) / Real.log X) * Real.cos (t * Real.log ((2 : ℝ) ^ j))
  have hw : ∀ j ∈ Finset.Icc 1 J, |w j| ≤ 1 := by
    intro j hj
    have hb := dyadic_taper_bounds hX hcut (Finset.mem_Icc.mp hj).2
    dsimp [w]
    rw [abs_mul, abs_of_nonneg hb.1]
    exact mul_le_one₀ hb.2 (abs_nonneg _) (Real.abs_cos_le_one _)
  have he : dyadicCorrection q X t J =
      ∑ j ∈ Finset.Icc 1 J,
        (-1 : ℝ) ^ (j - 1) * q ^ j * Real.log 2 * (Real.sqrt 2)⁻¹ ^ j * w j := by
    unfold dyadicCorrection
    apply Finset.sum_congr rfl
    intro j _
    rw [dyadic_rpow]
    dsimp [w]
    ring
  rw [he]
  exact dyadic_weighted_correction_bound q hq J w hw

/-- The actual real root color satisfies the multiplier hypothesis at every
degree; no bound on that color is left as an external premise. -/
theorem root_dyadicCorrection_bound (d : ℕ) {X : ℝ} (hX : 2 ≤ X)
    (J : ℕ) (hcut : (2 : ℝ) ^ J ≤ X) (t : ℝ) :
    |dyadicCorrection (Generations.rootOf d).re X t J| ≤
      Real.log 2 / (Real.sqrt 2 - 1) := by
  apply dyadicCorrection_bound _ hX J hcut t
  calc
    |(Generations.rootOf d).re| ≤ ‖Generations.rootOf d‖ := Complex.abs_re_le_norm _
    _ = 1 := rootOf_norm d

end DesertRoot
