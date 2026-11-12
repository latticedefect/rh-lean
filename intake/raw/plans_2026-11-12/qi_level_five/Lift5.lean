-- rh-lean's own. The `lift` inequality of a `MagicKW5` certificate for `PFLevelK 5`: closed forms, the rational
-- certificate of `certificate_rational.json` (from `gen_cert.py`), and its tail `τ ≥ 25`. Builds on the intake modules
-- `Lift` (level 4) and `LevelFive`.
import Theorems.Thm_RH_Plans_DigammaFix_ArchLogSharp_archKernel_ge_log_sharp
import Lift
import LevelFive

/-!
# The level-5 certificate's inequality

* `log_five_bounds`: `1.60943791 < log 5 < 1.609437914` (`log 5 = 2 log 2 − log(4/5)` and the log series).
* `photonK_five`: `Π_{log 5}(τ) = (2/√5)(cos(τ log 5) + 3τ sin(τ log 5))/(τ² + ¼)` (`sinh(log 5/2) = 2/√5`,
  `cosh(log 5/2) = 3/√5`); with the photon coefficient `c = c′√5/2`, `c Π = c′ P₅` (`certC_photon`).
* `KQ5_eq`: `K₅(τ) = 2k(τ) + π/cosh(πτ) + log 4 − √2 log 2 cos(τ log 2) − log 2 cos(τ log 4)`.
* `certCp`, `certS`, `certD`: the rational certificate (14 frequencies `> log 5`, `certS_far`; `Σ|d_j| ≤ 678`;
  `|c′| ≤ 0.136`).
* `lift_tail5`, `cert_lift_tail5`: the certificate's inequality on `τ ≥ 25`, from the sealed `archKernel_ge_log_sharp`.
-/

set_option autoImplicit false
noncomputable section

namespace RH.QiLift5

open RH.Thesis RH.QiLevelFour RH.QiLevelFive RH.QiLift RH.Plans.DedekindGaussian RH.Hammer.WeilCohnElkies

/-! ## Constants -/

theorem log_five_eq : Real.log 5 = 2 * Real.log 2 - Real.log (4 / 5) := by
  rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring

/-- `1.60943791 < log 5 < 1.609437914`. -/
theorem log_five_bounds : (160943791 / 10 ^ 8 : ℝ) < Real.log 5 ∧ Real.log 5 < 1609437914 / 10 ^ 9 := by
  have h2 := Real.log_two_gt_d9
  have h2' := Real.log_two_lt_d9
  have hs := Real.abs_log_sub_add_sum_range_le (x := (1 / 5 : ℝ)) (by norm_num [abs_of_pos]) 12
  rw [abs_le] at hs
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hs
  norm_num [abs_of_pos] at hs
  rw [log_five_eq]
  constructor <;> nlinarith [hs.1, hs.2]

theorem sqrt_five_mul_self : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)

theorem sqrt_five_pos : 0 < Real.sqrt 5 := by positivity

/-! ## Closed forms -/

/-- `P₅(τ) = (cos(τ log 5) + 3τ sin(τ log 5))/(τ² + ¼)`. -/
def P5 (τ : ℝ) : ℝ := (Real.cos (τ * Real.log 5) + 3 * τ * Real.sin (τ * Real.log 5)) / (τ ^ 2 + 1 / 4)

/-- **The photon kernel at level 5**: `Π_{log 5} = (2/√5) P₅`. -/
theorem photonK_five (τ : ℝ) : photonK (Real.log 5) τ = 2 / Real.sqrt 5 * P5 τ := by
  have hpos := sqrt_five_pos
  have h55 := sqrt_five_mul_self
  have hL : Real.log 5 / 2 = Real.log (Real.sqrt 5) := by rw [Real.log_sqrt (by norm_num)]
  have he : Real.exp (Real.log (Real.sqrt 5)) = Real.sqrt 5 := Real.exp_log hpos
  have hs : Real.sinh (Real.log 5 / 2) = 2 / Real.sqrt 5 := by
    rw [hL, Real.sinh_eq, Real.exp_neg, he, eq_div_iff hpos.ne']
    field_simp
    linarith
  have hc : Real.cosh (Real.log 5 / 2) = 3 / Real.sqrt 5 := by
    rw [hL, Real.cosh_eq, Real.exp_neg, he, eq_div_iff hpos.ne']
    field_simp
    linarith
  rw [photonK_closed _ _ (Real.log_nonneg (by norm_num)), hs, hc]
  unfold P5
  field_simp

/-- **The level-5 kernel, explicitly.** -/
theorem KQ5_eq (τ : ℝ) :
    KQ5 τ = 2 * archKernel τ + Real.pi / Real.cosh (Real.pi * τ) + Real.log 4
      - Real.sqrt 2 * Real.log 2 * Real.cos (τ * Real.log 2) - Real.log 2 * Real.cos (τ * Real.log 4) := by
  unfold KQ5; rw [KQ_eq]

/-! ## The rational certificate -/

/-- The photon coefficient in rational form: `c = c′ √5/2`. -/
def certCp : ℝ := -135981 / 1000000

/-- The photon coefficient. -/
def certC : ℝ := certCp * Real.sqrt 5 / 2

/-- The frequencies (all `> log 5`). -/
def certS : Fin 14 → ℝ :=
  ![829719 / 500000, 904719 / 500000, 1104719 / 500000, 1354719 / 500000, 1579719 / 500000, 1779719 / 500000,
    2279719 / 500000, 2779719 / 500000, 2979719 / 500000, 3479719 / 500000, 3704719 / 500000, 4179719 / 500000,
    4404719 / 500000, 4804719 / 500000]

/-- The cosine coefficients. -/
def certD : Fin 14 → ℝ :=
  ![55422023 / 250000, -306609841 / 1000000, 11976457 / 125000, 631219 / 1000000, -6066697 / 250000,
    15535153 / 1000000, -871749 / 250000, 3616073 / 1000000, -370181 / 125000, 1347817 / 1000000, -184497 / 200000,
    39847 / 125000, -6639 / 40000, 9627 / 500000]

/-- `c Π_{log 5} = c′ P₅`. -/
theorem certC_photon (τ : ℝ) : certC * photonK (Real.log 5) τ = certCp * P5 τ := by
  have hpos := sqrt_five_pos
  rw [photonK_five]; unfold certC
  field_simp

/-- Every frequency lies beyond `log 5`. -/
theorem certS_far : ∀ j, Real.log 5 < certS j := by
  have h5 := log_five_bounds.2
  intro j
  fin_cases j <;> simp [certS] <;> norm_num at h5 ⊢ <;> linarith

theorem certD_sum_abs : ∑ j, |certD j| ≤ 678 := by
  simp [Fin.sum_univ_succ, certD]
  norm_num [abs_of_pos, abs_of_neg]

theorem certCp_abs : |certCp| ≤ 136 / 1000 := by
  unfold certCp; norm_num [abs_of_neg]

/-! ## The tail `τ ≥ 25` -/

/-- **The tail.** For any data with `|c′| ≤ 0.136` and `Σ|d_j| ≤ 678`, the weighted inequality holds at every `τ ≥ 25`:
there `K₅(τ) ≥ 0.35` (sealed `archKernel_ge_log_sharp`), `|c′ P₅(τ)| ≤ 0.017`, `(τ² + ¼)² ≥ 390000`. -/
theorem lift_tail5 {M : ℕ} (d s : Fin M → ℝ) (cp : ℝ) (hc : |cp| ≤ 136 / 1000) (hd : ∑ j, |d j| ≤ 678)
    (τ : ℝ) (hτ : 25 ≤ τ) :
    0 ≤ (τ ^ 2 + 1 / 4) ^ 2 * (KQ5 τ + cp * P5 τ) + ∑ j, d j * Real.cos (τ * s j) := by
  have hk := RH.Plans.DigammaFix.ArchLogSharp.archKernel_ge_log_sharp (show (3 : ℝ) ≤ τ by linarith)
  have hpi := Real.pi_lt_d6
  have hpi0 := Real.pi_pos
  have h3 : (3 : ℝ) ≤ τ / (2 * Real.pi) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hlog3 : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have hlog : 1 ≤ Real.log (τ / (2 * Real.pi)) :=
    le_trans hlog3.le (Real.log_le_log (by norm_num) h3)
  have h17 : 17 / τ ≤ 17 / 25 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hsech : 0 ≤ Real.pi / Real.cosh (Real.pi * τ) := div_nonneg hpi0.le (Real.cosh_pos _).le
  have hl2 := log_two_bounds
  have hs2 := sqrt_two_lt
  have hcos2 : Real.cos (τ * Real.log 2) ≤ 1 := Real.cos_le_one _
  have hsl : 0 ≤ Real.sqrt 2 * Real.log 2 := by positivity
  have hprime : Real.sqrt 2 * Real.log 2 * Real.cos (τ * Real.log 2) ≤ 0.98030 := by
    have h1 : Real.sqrt 2 * Real.log 2 * Real.cos (τ * Real.log 2) ≤ Real.sqrt 2 * Real.log 2 :=
      by nlinarith
    have h2 : Real.sqrt 2 * Real.log 2 ≤ 1.41422 * 0.6931471808 := by
      have := Real.sqrt_nonneg 2
      nlinarith
    linarith
  have hcos4 : Real.log 2 * Real.cos (τ * Real.log 4) ≤ 0.6931471808 := by
    have := Real.cos_le_one (τ * Real.log 4)
    have : 0 ≤ Real.log 2 := by linarith
    nlinarith
  have hK : 0.35 ≤ KQ5 τ := by
    rw [KQ5_eq]
    linarith [log_four_eq]
  have hden : 0 < τ ^ 2 + 1 / 4 := by positivity
  have hP : |P5 τ| ≤ (1 + 3 * τ) / (τ ^ 2 + 1 / 4) := by
    unfold P5
    rw [abs_div, abs_of_pos hden]
    apply div_le_div_of_nonneg_right _ hden.le
    have hc1 := Real.abs_cos_le_one (τ * Real.log 5)
    have hs1 := Real.abs_sin_le_one (τ * Real.log 5)
    calc |Real.cos (τ * Real.log 5) + 3 * τ * Real.sin (τ * Real.log 5)|
        ≤ |Real.cos (τ * Real.log 5)| + |3 * τ * Real.sin (τ * Real.log 5)| := abs_add_le _ _
      _ = |Real.cos (τ * Real.log 5)| + 3 * τ * |Real.sin (τ * Real.log 5)| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos (by linarith : (0 : ℝ) < τ)]
      _ ≤ 1 + 3 * τ := by nlinarith
  have hPb : (1 + 3 * τ) / (τ ^ 2 + 1 / 4) ≤ 1 / 8 := by
    rw [div_le_iff₀ hden]; nlinarith [sq_nonneg (τ - 25)]
  have hcP : |cp * P5 τ| ≤ 0.017 := by
    rw [abs_mul]
    have := abs_nonneg cp
    have := abs_nonneg (P5 τ)
    nlinarith
  have hKP : 0.333 ≤ KQ5 τ + cp * P5 τ := by
    have := neg_abs_le (cp * P5 τ)
    linarith
  have hS : -678 ≤ ∑ j, d j * Real.cos (τ * s j) := by
    have h1 : |∑ j, d j * Real.cos (τ * s j)| ≤ ∑ j, |d j| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      have := Real.abs_cos_le_one (τ * s j)
      have := abs_nonneg (d j)
      nlinarith
    have := neg_abs_le (∑ j, d j * Real.cos (τ * s j))
    linarith
  have hτ2 : 625 ≤ τ ^ 2 := by nlinarith
  have hw : 390000 ≤ (τ ^ 2 + 1 / 4) ^ 2 := by nlinarith [hτ2]
  nlinarith

/-- **The certificate's inequality on the tail `τ ≥ 25`.** -/
theorem cert_lift_tail5 (τ : ℝ) (hτ : 25 ≤ τ) :
    0 ≤ (τ ^ 2 + 1 / 4) ^ 2 * (KQ5 τ + certC * photonK (Real.log 5) τ) + ∑ j, certD j * Real.cos (τ * certS j) := by
  rw [certC_photon]
  exact lift_tail5 certD certS certCp certCp_abs certD_sum_abs τ hτ

end RH.QiLift5

#print axioms RH.QiLift5.log_five_bounds
#print axioms RH.QiLift5.photonK_five
#print axioms RH.QiLift5.KQ5_eq
#print axioms RH.QiLift5.certC_photon
#print axioms RH.QiLift5.certS_far
#print axioms RH.QiLift5.certD_sum_abs
#print axioms RH.QiLift5.certCp_abs
#print axioms RH.QiLift5.lift_tail5
#print axioms RH.QiLift5.cert_lift_tail5
