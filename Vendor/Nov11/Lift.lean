-- VENDORED from intake/raw/plans_2026-11-11/qi_level_four/Lift.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-11/qi level four: Lift): the module laid out at Gate A as Plans.Nov11.Lift, minus the
-- declarations frozen in ['Def_U63_Lift'], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit63. Do not edit; regenerate.
import Theorems.Thm_RH_Plans_DigammaFix_ArchLogSharp_archKernel_ge_log_sharp
import Vendor.Nov11.LevelFour
import Definitions.Def_U63_LevelFour
import Definitions.Def_U63_Lift

-- rh-lean's own. The `lift` inequality of a `MagicKW` certificate for `PFLevelK 4`: closed forms, the rational certificate
-- of `certificate_rational.json` (from `gen_cert.py`, rounding `certificate.json` to 6 decimals), and its tail `τ ≥ 20`.
-- Builds on `LevelFour.lean` (compiled as a module by `build.sh`).
/-!
# The certificate's inequality

* `photonK_closed`, `photonK_four`: `Π_{log 4}(τ) = ((3/4) cos(τ log 4) + (5/2) τ sin(τ log 4))/(τ² + ¼)` (`cosh(log 2) = 5/4`,
  `sinh(log 2) = 3/4`).
* `KQ_eq`: `K(τ) = 2k(τ) + π/cosh(πτ) + log 4 − √2 log 2 cos(τ log 2)`.
* `certC`, `certS`, `certD`: the rational certificate (7 frequencies `s_j > log 4`, `certS_far`; `Σ|d_j| ≤ 322`;
  `|c| ≤ 2.776`).
* `lift_tail`, `cert_lift_tail`: the certificate's inequality on `τ ≥ 20`, from the sealed `archKernel_ge_log_sharp`.
The interval `0 < τ < 20` is not done here.
-/

set_option autoImplicit false
noncomputable section

namespace RH.QiLift

open RH.Thesis RH.QiLevelFour RH.Plans.DedekindGaussian RH.Hammer.WeilCohnElkies

/-! ## Closed forms -/

/-- `Π_L(τ) = ∫_{−L}^{L} cosh(t/2) cos(τt) dt = 2((1/2) sinh(L/2) cos(τL) + τ cosh(L/2) sin(τL))/(τ² + ¼)`. -/
theorem photonK_closed_vendored (L τ : ℝ) (hL : 0 ≤ L) :
    photonK L τ = 2 * ((1 / 2) * Real.sinh (L / 2) * Real.cos (τ * L) + τ * Real.cosh (L / 2) * Real.sin (τ * L))
      / (τ ^ 2 + 1 / 4) := by
  set F : ℝ → ℝ := fun t => ((1 / 2) * Real.sinh (t / 2) * Real.cos (τ * t) + τ * Real.cosh (t / 2) * Real.sin (τ * t))
    / (τ ^ 2 + 1 / 4) with hF
  have hD : (τ ^ 2 + 1 / 4) ≠ 0 := by positivity
  have hd : ∀ t, HasDerivAt F (Real.cosh (t / 2) * Real.cos (τ * t)) t := by
    intro t
    have hs := ((hasDerivAt_id' t).div_const 2).sinh
    have hc := ((hasDerivAt_id' t).div_const 2).cosh
    have hcos := ((hasDerivAt_id' t).const_mul τ).cos
    have hsin := ((hasDerivAt_id' t).const_mul τ).sin
    have h := ((((hs.const_mul (1 / 2)).mul hcos).add ((hc.const_mul τ).mul hsin))).div_const (τ ^ 2 + 1 / 4)
    refine (h.congr_deriv ?_)
    field_simp
    ring
  have hcont : Continuous (fun t : ℝ => Real.cosh (t / 2) * Real.cos (τ * t)) := by fun_prop
  have hI : ∫ t in Set.Icc (-L) L, Real.cosh (t / 2) * Real.cos (τ * t) = F L - F (-L) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hcont.intervalIntegrable _ _)
  unfold photonK
  rw [hI]
  simp only [hF, neg_div, Real.sinh_neg, Real.cosh_neg, mul_neg, Real.cos_neg, Real.sin_neg]
  field_simp
  ring

/-- **The photon kernel at level 4**: `Π(τ) = ((3/4) cos(τ log 4) + (5/2) τ sin(τ log 4))/(τ² + ¼)`. -/
theorem photonK_four_vendored (τ : ℝ) :
    photonK (Real.log 4) τ = ((3 / 4) * Real.cos (τ * Real.log 4) + (5 / 2) * τ * Real.sin (τ * Real.log 4))
      / (τ ^ 2 + 1 / 4) := by
  have hL : Real.log 4 / 2 = Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have hs : Real.sinh (Real.log 2) = 3 / 4 := by
    rw [Real.sinh_eq, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hc : Real.cosh (Real.log 2) = 5 / 4 := by
    rw [Real.cosh_eq, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  rw [photonK_closed_vendored _ _ (Real.log_nonneg (by norm_num)), hL, hs, hc]
  ring

/-- **The level-4 kernel, explicitly**: `K(τ) = 2k(τ) + π/cosh(πτ) + log 4 − √2 log 2 cos(τ log 2)`. -/
theorem KQ_eq_vendored (τ : ℝ) :
    KQ τ = 2 * archKernel τ + Real.pi / Real.cosh (Real.pi * τ) + Real.log 4
      - Real.sqrt 2 * Real.log 2 * Real.cos (τ * Real.log 2) := by
  have := archKernelChi_sub_archKernel_vendored τ
  unfold KQ
  linarith

/-! ## Numerical constants -/

theorem log_two_bounds_vendored : 0.6931471803 < Real.log 2 ∧ Real.log 2 < 0.6931471808 :=
  ⟨Real.log_two_gt_d9, Real.log_two_lt_d9⟩

theorem log_four_eq_vendored : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring

theorem sqrt_two_lt_vendored : Real.sqrt 2 < 1.41422 := by
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

/-! ## The rational certificate -/










/-- Every frequency lies beyond `log 4`. -/
theorem certS_far_vendored : ∀ j, Real.log 4 < certS j := by
  have h4 : Real.log 4 < 1.3862943616 := by rw [log_four_eq_vendored]; linarith [log_two_bounds_vendored.2]
  intro j
  fin_cases j <;> simp [certS] <;> norm_num at h4 ⊢ <;> linarith

theorem certD_sum_abs_vendored : ∑ j, |certD j| ≤ 322 := by
  simp [Fin.sum_univ_seven, certD]
  norm_num [abs_of_pos, abs_of_neg]

theorem certC_abs_vendored : |certC| ≤ 2776 / 1000 := by
  unfold certC; norm_num [abs_of_neg]

/-! ## The tail `τ ≥ 20` -/

/-- **The tail.** For any data with `|c| ≤ 2.776` and `Σ|d_j| ≤ 322`, the weighted certificate inequality holds at every
`τ ≥ 20`: there `K(τ) ≥ 0.7` (`archKernel_ge_log_sharp`), `|c Π(τ)| ≤ 0.361`, `(τ² + ¼)² ≥ 160000`. -/
theorem lift_tail_vendored {M : ℕ} (d s : Fin M → ℝ) (c : ℝ) (hc : |c| ≤ 2776 / 1000) (hd : ∑ j, |d j| ≤ 322)
    (τ : ℝ) (hτ : 20 ≤ τ) :
    0 ≤ (τ ^ 2 + 1 / 4) ^ 2 * (KQ τ + c * photonK (Real.log 4) τ) + ∑ j, d j * Real.cos (τ * s j) := by
  -- the kernel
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
  have h17 : 17 / τ ≤ 17 / 20 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hsech : 0 ≤ Real.pi / Real.cosh (Real.pi * τ) := div_nonneg hpi0.le (Real.cosh_pos _).le
  have hl2 := log_two_bounds_vendored
  have hs2 := sqrt_two_lt_vendored
  have hcos2 : Real.cos (τ * Real.log 2) ≤ 1 := Real.cos_le_one _
  have hsl : 0 ≤ Real.sqrt 2 * Real.log 2 := by positivity
  have hprime : Real.sqrt 2 * Real.log 2 * Real.cos (τ * Real.log 2) ≤ 0.98030 := by
    have h1 : Real.sqrt 2 * Real.log 2 * Real.cos (τ * Real.log 2) ≤ Real.sqrt 2 * Real.log 2 :=
      by nlinarith
    have h2 : Real.sqrt 2 * Real.log 2 ≤ 1.41422 * 0.6931471808 := by
      have := Real.sqrt_nonneg 2
      nlinarith
    linarith
  have hK : 0.7 ≤ KQ τ := by
    rw [KQ_eq_vendored, log_four_eq_vendored]
    linarith
  -- the photon term
  have hden : 0 < τ ^ 2 + 1 / 4 := by positivity
  have hP : |photonK (Real.log 4) τ| ≤ 0.13 := by
    rw [photonK_four_vendored, abs_div, abs_of_pos hden, div_le_iff₀ hden]
    have hc1 := Real.abs_cos_le_one (τ * Real.log 4)
    have hs1 := Real.abs_sin_le_one (τ * Real.log 4)
    have : |(3 / 4) * Real.cos (τ * Real.log 4) + (5 / 2) * τ * Real.sin (τ * Real.log 4)| ≤ 3 / 4 + (5 / 2) * τ := by
      calc |(3 / 4) * Real.cos (τ * Real.log 4) + (5 / 2) * τ * Real.sin (τ * Real.log 4)|
          ≤ |(3 / 4) * Real.cos (τ * Real.log 4)| + |(5 / 2) * τ * Real.sin (τ * Real.log 4)| := abs_add_le _ _
        _ = (3 / 4) * |Real.cos (τ * Real.log 4)| + (5 / 2) * τ * |Real.sin (τ * Real.log 4)| := by
            rw [abs_mul, abs_mul, abs_mul]
            rw [abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4), abs_of_pos (by norm_num : (0 : ℝ) < 5 / 2),
              abs_of_pos (by linarith : (0 : ℝ) < τ)]
        _ ≤ 3 / 4 + (5 / 2) * τ := by nlinarith
    nlinarith [sq_nonneg (τ - 20)]
  have hcP : |c * photonK (Real.log 4) τ| ≤ 0.361 := by
    rw [abs_mul]
    have := abs_nonneg c
    have := abs_nonneg (photonK (Real.log 4) τ)
    nlinarith
  have hKP : 0.339 ≤ KQ τ + c * photonK (Real.log 4) τ := by
    have := neg_abs_le (c * photonK (Real.log 4) τ)
    linarith
  -- the cosine sum
  have hS : -322 ≤ ∑ j, d j * Real.cos (τ * s j) := by
    have h1 : |∑ j, d j * Real.cos (τ * s j)| ≤ ∑ j, |d j| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      have := Real.abs_cos_le_one (τ * s j)
      have := abs_nonneg (d j)
      nlinarith
    have := neg_abs_le (∑ j, d j * Real.cos (τ * s j))
    linarith
  have hτ2 : 400 ≤ τ ^ 2 := by nlinarith
  have hw : 160000 ≤ (τ ^ 2 + 1 / 4) ^ 2 := by nlinarith [hτ2]
  nlinarith

/-- **The certificate's inequality on the tail `τ ≥ 20`.** -/
theorem cert_lift_tail_vendored (τ : ℝ) (hτ : 20 ≤ τ) :
    0 ≤ (τ ^ 2 + 1 / 4) ^ 2 * (KQ τ + certC * photonK (Real.log 4) τ) + ∑ j, certD j * Real.cos (τ * certS j) :=
  lift_tail_vendored certD certS certC certC_abs_vendored certD_sum_abs_vendored τ hτ

end RH.QiLift

#print axioms RH.QiLift.photonK_closed_vendored
#print axioms RH.QiLift.photonK_four_vendored
#print axioms RH.QiLift.KQ_eq_vendored
#print axioms RH.QiLift.certS_far_vendored
#print axioms RH.QiLift.certD_sum_abs_vendored
#print axioms RH.QiLift.certC_abs_vendored
#print axioms RH.QiLift.lift_tail_vendored
#print axioms RH.QiLift.cert_lift_tail_vendored
