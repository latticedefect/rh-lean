-- VENDORED from intake/raw/plans_2026-11-15/one_sided_riesz/MultiplierCover.lean@dced7b94 (whole file, sealed as it is; source sha256 09b4ab5e685178761e376eb2e9d1b8e2b2111c41b07dd6248e11ef4c8de3c5ca): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
-- rh-lean's own (2026-11-15; Tom: "Go on"). Every point right of the critical line is seen by some pair: the multiplier
-- of the far-pairing door is `−s · ∫ e^{y(s−½)} X(y − c) dy` (substitution `U = e^y` and one integration by parts,
-- `dilMult_kap_eq`), and for a nonnegative piece paired with itself, short against `1/|Im s|`, that integral has
-- positive real part after removing the phase `e^{c(s−½)}` (`integral_cexp_ne_zero`). Hence the multiplier hypothesis of
-- `zeta_ne_zero_of_statPos_pair` is discharged: `riemannHypothesis_of_statPos`, stationary positivity at every length
-- gives RH, from the form's definition, Abel summation and Landau's theorem, with no explicit formula.
-- Compile against `.lake/intake_build`. Intake only: not built, not in the DAG.
import Vendor.Whole.Nov15.PositivityDoor

set_option autoImplicit false
noncomputable section

namespace RH.OneSided

open MeasureTheory Set Filter Topology
open RH.CrossPairing RH.LevinsonStep

/-! ### The multiplier in the variable `y = log U` -/

/-- `(e^y)^s = e^{y s}` for real `y`. -/
lemma ofReal_exp_cpow (y : ℝ) (s : ℂ) : ((Real.exp y : ℝ) : ℂ) ^ s = Complex.exp (y * s) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos y).ne'),
    ← Complex.ofReal_log (Real.exp_pos y).le, Real.log_exp]

/-- The weight at `U = e^y`, `y ≥ 0`. -/
lemma kap_exp (X X' : ℝ → ℝ) (c : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    kap X X' c (Real.exp y) = Real.exp (y * (-(3 / 2 : ℝ))) * (X' (y - c) - X (y - c) / 2) := by
  have h1 : max (Real.exp y) 1 = Real.exp y := max_eq_left (Real.one_le_exp hy)
  unfold kap
  rw [h1, Real.log_exp, ← Real.exp_mul]

/-- The multiplier after the substitution `U = e^y`. -/
lemma dilMult_kap_exp {X X' : ℝ → ℝ} (hXc : Continuous X) (hX'c : Continuous X') (c : ℝ) {L : ℝ} (hL : 0 ≤ L)
    (s : ℂ) :
    dilMult (kap X X' c) (Real.exp L) s
      = ∫ y in (0 : ℝ)..L, Complex.exp (y * (s - 1 / 2)) * ((X' (y - c) - X (y - c) / 2 : ℝ) : ℂ) := by
  unfold dilMult
  have hg : ContinuousOn (fun U : ℝ => ((kap X X' c U : ℝ) : ℂ) * (U : ℂ) ^ s) (Real.exp '' uIcc 0 L) := by
    rintro U ⟨y, _, rfl⟩
    refine ContinuousAt.continuousWithinAt ?_
    refine ((Complex.continuous_ofReal.comp (continuous_kap hXc hX'c c)).continuousAt).mul ?_
    exact Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (Real.exp_pos y).ne')
  have h := intervalIntegral.integral_deriv_smul_comp' (f := Real.exp) (f' := Real.exp)
    (g := fun U : ℝ => ((kap X X' c U : ℝ) : ℂ) * (U : ℂ) ^ s) (a := 0) (b := L)
    (fun y _ => Real.hasDerivAt_exp y) Real.continuous_exp.continuousOn hg
  rw [Real.exp_zero] at h
  rw [← h]
  refine intervalIntegral.integral_congr (fun y hy => ?_)
  rw [uIcc_of_le hL] at hy
  show Real.exp y • (((kap X X' c (Real.exp y) : ℝ) : ℂ) * ((Real.exp y : ℝ) : ℂ) ^ s) = _
  have e1 : ((Real.exp y : ℝ) : ℂ) * ((Real.exp (y * (-(3 / 2 : ℝ))) : ℝ) : ℂ) * Complex.exp (y * s)
      = Complex.exp (y * (s - 1 / 2)) := by
    rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [kap_exp X X' c hy.1, ofReal_exp_cpow, Complex.real_smul, Complex.ofReal_mul, ← e1]
  ring

/-- One integration by parts: `∫₀^L e^{yz} X′(y − c) dy = −z ∫₀^L e^{yz} X(y − c) dy` when `X` vanishes at both ends. -/
lemma integral_cexp_deriv_eq {X X' : ℝ → ℝ} (hXc : Continuous X) (hX'c : Continuous X')
    (hX : ∀ r, HasDerivAt X (X' r) r) (c : ℝ) {L : ℝ} (h0 : X (-c) = 0) (hLz : X (L - c) = 0) (z : ℂ) :
    ∫ y in (0 : ℝ)..L, Complex.exp (y * z) * ((X' (y - c) : ℝ) : ℂ)
      = -z * ∫ y in (0 : ℝ)..L, Complex.exp (y * z) * ((X (y - c) : ℝ) : ℂ) := by
  have hE : Continuous fun y : ℝ => Complex.exp ((y : ℂ) * z) :=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  have hXs : Continuous fun y : ℝ => ((X (y - c) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (hXc.comp (continuous_id.sub continuous_const))
  have hX's : Continuous fun y : ℝ => ((X' (y - c) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (hX'c.comp (continuous_id.sub continuous_const))
  have hd : ∀ y ∈ uIcc (0 : ℝ) L, HasDerivAt (fun y : ℝ => Complex.exp ((y : ℂ) * z) * ((X (y - c) : ℝ) : ℂ))
      (z * (Complex.exp ((y : ℂ) * z) * ((X (y - c) : ℝ) : ℂ))
        + Complex.exp ((y : ℂ) * z) * ((X' (y - c) : ℝ) : ℂ)) y := by
    intro y _
    have h1 : HasDerivAt (fun y : ℝ => Complex.exp ((y : ℂ) * z)) (Complex.exp ((y : ℂ) * z) * z) y := by
      have h := ((hasDerivAt_id y).ofReal_comp.mul_const z).cexp
      simpa using h
    have h2 : HasDerivAt (fun y : ℝ => ((X (y - c) : ℝ) : ℂ)) ((X' (y - c) : ℝ) : ℂ) y := by
      have h := ((hX (y - c)).comp y ((hasDerivAt_id y).sub_const c)).ofReal_comp
      simpa using h
    refine (h1.mul h2).congr_deriv ?_
    ring
  have hi1 : IntervalIntegrable (fun y : ℝ => z * (Complex.exp ((y : ℂ) * z) * ((X (y - c) : ℝ) : ℂ))) volume 0 L :=
    (continuous_const.mul (hE.mul hXs)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun y : ℝ => Complex.exp ((y : ℂ) * z) * ((X' (y - c) : ℝ) : ℂ)) volume 0 L :=
    (hE.mul hX's).intervalIntegrable _ _
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi1.add hi2)
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul, zero_sub, h0, hLz] at key
  simp only [Complex.ofReal_zero, mul_zero, sub_zero] at key
  linear_combination key

/-- **The multiplier of the far-pairing weight.** If `X` has derivative `X′` and vanishes at `−c` and at `L − c`, then
`dilMult (kap X X′ c) e^L s = −s · ∫₀^L e^{y(s−½)} X(y − c) dy`.
Proof path: the hypothesis `hK` of the far-pairing door in terms of `X` alone. -/
theorem dilMult_kap_eq {X X' : ℝ → ℝ} (hXc : Continuous X) (hX'c : Continuous X')
    (hX : ∀ r, HasDerivAt X (X' r) r) (c : ℝ) {L : ℝ} (hL : 0 ≤ L) (h0 : X (-c) = 0) (hLz : X (L - c) = 0)
    (s : ℂ) :
    dilMult (kap X X' c) (Real.exp L) s
      = -s * ∫ y in (0 : ℝ)..L, Complex.exp (y * (s - 1 / 2)) * ((X (y - c) : ℝ) : ℂ) := by
  have hE : Continuous fun y : ℝ => Complex.exp ((y : ℂ) * (s - 1 / 2)) :=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  have hXs : Continuous fun y : ℝ => ((X (y - c) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (hXc.comp (continuous_id.sub continuous_const))
  have hX's : Continuous fun y : ℝ => ((X' (y - c) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (hX'c.comp (continuous_id.sub continuous_const))
  have hi1 : IntervalIntegrable (fun y : ℝ => Complex.exp ((y : ℂ) * (s - 1 / 2)) * ((X' (y - c) : ℝ) : ℂ))
      volume 0 L := (hE.mul hX's).intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun y : ℝ => (1 / 2 : ℂ) * (Complex.exp ((y : ℂ) * (s - 1 / 2)) * ((X (y - c) : ℝ) : ℂ))) volume 0 L :=
    (continuous_const.mul (hE.mul hXs)).intervalIntegrable _ _
  rw [dilMult_kap_exp hXc hX'c c hL s]
  have hsplit : ∫ y in (0 : ℝ)..L, Complex.exp (y * (s - 1 / 2)) * ((X' (y - c) - X (y - c) / 2 : ℝ) : ℂ)
      = ∫ y in (0 : ℝ)..L, (Complex.exp ((y : ℂ) * (s - 1 / 2)) * ((X' (y - c) : ℝ) : ℂ)
          - (1 / 2 : ℂ) * (Complex.exp ((y : ℂ) * (s - 1 / 2)) * ((X (y - c) : ℝ) : ℂ))) := by
    refine intervalIntegral.integral_congr (fun y _ => ?_)
    show Complex.exp (y * (s - 1 / 2)) * ((X' (y - c) - X (y - c) / 2 : ℝ) : ℂ) = _
    push_cast
    ring
  rw [hsplit, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
    integral_cexp_deriv_eq hXc hX'c hX c h0 hLz]
  ring

/-! ### The multiplier is not zero for a nonnegative correlation of short support -/

/-- **Non-vanishing.** If `X ≥ 0` is continuous, `X(0) > 0`, `X` vanishes outside `[−ρ, ρ]` and `ρ · |Im z| ≤ 1`, then
`∫₀^L e^{yz} X(y − c) dy ≠ 0` for `0 < c < L`.
Proof path: after removing the phase `e^{cz}` the integrand has nonnegative real part, positive at `y = c`. -/
theorem integral_cexp_ne_zero {X : ℝ → ℝ} (hXc : Continuous X) (hXnn : ∀ r, 0 ≤ X r) (hX0 : 0 < X 0)
    {ρ c L : ℝ} (hsupp : ∀ r, ρ < |r| → X r = 0) (hc : 0 < c) (hcL : c < L) (z : ℂ) (hz : ρ * |z.im| ≤ 1) :
    ∫ y in (0 : ℝ)..L, Complex.exp (y * z) * ((X (y - c) : ℝ) : ℂ) ≠ 0 := by
  have hcont : Continuous fun y : ℝ => Complex.exp (((y - c : ℝ) : ℂ) * z) * ((X (y - c) : ℝ) : ℂ) :=
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).mul
      continuous_const)).mul (Complex.continuous_ofReal.comp (hXc.comp (continuous_id.sub continuous_const)))
  have hfac : ∫ y in (0 : ℝ)..L, Complex.exp (y * z) * ((X (y - c) : ℝ) : ℂ)
      = Complex.exp (c * z) * ∫ y in (0 : ℝ)..L, Complex.exp (((y - c : ℝ) : ℂ) * z) * ((X (y - c) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun y _ => ?_)
    show Complex.exp (y * z) * ((X (y - c) : ℝ) : ℂ)
      = Complex.exp (c * z) * (Complex.exp (((y - c : ℝ) : ℂ) * z) * ((X (y - c) : ℝ) : ℂ))
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hfac]
  refine mul_ne_zero (Complex.exp_ne_zero _) (fun hJ => ?_)
  have hre : ∫ y in (0 : ℝ)..L, Real.exp ((y - c) * z.re) * Real.cos ((y - c) * z.im) * X (y - c) = 0 := by
    have hcomm := Complex.reCLM.intervalIntegral_comp_comm (hcont.intervalIntegrable (μ := volume) 0 L)
    rw [hJ] at hcomm
    simp only [Complex.reCLM_apply, Complex.zero_re] at hcomm
    refine Eq.trans (intervalIntegral.integral_congr (fun y _ => ?_)) hcomm
    show Real.exp ((y - c) * z.re) * Real.cos ((y - c) * z.im) * X (y - c)
      = (Complex.exp (((y - c : ℝ) : ℂ) * z) * ((X (y - c) : ℝ) : ℂ)).re
    rw [Complex.re_mul_ofReal, Complex.exp_re, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  have hpos : 0 < ∫ y in (0 : ℝ)..L, Real.exp ((y - c) * z.re) * Real.cos ((y - c) * z.im) * X (y - c) := by
    refine intervalIntegral.integral_pos (hc.trans hcL) ?_ (fun y _ => ?_) ⟨c, ⟨hc.le, hcL.le⟩, ?_⟩
    · refine Continuous.continuousOn ?_
      exact ((Real.continuous_exp.comp ((continuous_id.sub continuous_const).mul continuous_const)).mul
        (Real.continuous_cos.comp ((continuous_id.sub continuous_const).mul continuous_const))).mul
        (hXc.comp (continuous_id.sub continuous_const))
    · by_cases hy : ρ < |y - c|
      · rw [hsupp _ hy, mul_zero]
      · have hy' : |y - c| ≤ ρ := not_lt.mp hy
        have hθ : |(y - c) * z.im| ≤ 1 := by
          rw [abs_mul]
          exact le_trans (mul_le_mul_of_nonneg_right hy' (abs_nonneg _)) hz
        have hpi : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
        have hcos : 0 < Real.cos ((y - c) * z.im) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp hθ).1], by linarith [(abs_le.mp hθ).2]⟩
        exact mul_nonneg (mul_nonneg (Real.exp_pos _).le hcos.le) (hXnn _)
    · simpa using hX0
  linarith

/-! ### A nonnegative piece of every length, and its correlation with itself -/

/-- For every `a > 0` there is a nonnegative smooth piece on `[0, a]` equal to 1 at the midpoint. -/
theorem exists_nonneg_bump {a : ℝ} (ha : 0 < a) :
    ∃ φ : ℝ → ℝ, IsBump 0 a φ ∧ (∀ w, 0 ≤ φ w) ∧ φ (a / 2) = 1 := by
  let B : ContDiffBump (a / 2 : ℝ) := ⟨a / 4, a / 2, by positivity, by linarith⟩
  refine ⟨B, ⟨B.contDiff, fun w hw => ?_⟩, fun w => B.nonneg,
    B.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))⟩
  refine B.zero_of_le_dist ?_
  show a / 2 ≤ dist w (a / 2)
  rw [Real.dist_eq]
  rcases hw with hw | hw
  · rw [abs_of_neg (by linarith)]
    linarith
  · rw [abs_of_pos (by linarith)]
    linarith

lemma crossCorr_nonneg {u v : ℝ → ℝ} (hu : ∀ w, 0 ≤ u w) (hv : ∀ w, 0 ≤ v w) (r : ℝ) : 0 ≤ crossCorr u v r :=
  integral_nonneg (fun w => mul_nonneg (hu w) (hv _))

lemma crossCorr_self_pos {φ : ℝ → ℝ} (hc : Continuous φ) (hs : HasCompactSupport φ) (hnn : ∀ w, 0 ≤ φ w)
    {w₀ : ℝ} (h0 : φ w₀ ≠ 0) : 0 < crossCorr φ φ 0 := by
  have h : 0 < ∫ w, φ w * φ w :=
    (hc.mul hc).integral_pos_of_hasCompactSupport_nonneg_nonzero hs.mul_left
      (fun w => mul_nonneg (hnn w) (hnn w)) (mul_ne_zero h0 h0)
  unfold crossCorr
  simpa using h

/-! ### Positivity gives RH on this path -/

/-- **Stationary positivity gives zero-freeness right of the critical line.** If the stationary Weil form is nonnegative
at every length, then `ζ(s) ≠ 0` for every `s` with `Re s > ½`.
Proof path: the far-pairing door with a nonnegative piece paired with itself, short against `1/|Im s|`, whose
multiplier does not vanish at `s`; no explicit formula. -/
theorem zeta_ne_zero_of_statPos (hpos : ∀ L : ℝ, 0 < L → StatPos L) (s : ℂ) (hs : 1 / 2 < s.re) :
    riemannZeta s ≠ 0 := by
  have hden : 0 < |s.im| + 1 := by positivity
  have ha : 0 < min (1 / 8 : ℝ) (1 / (|s.im| + 1)) := lt_min (by norm_num) (by positivity)
  obtain ⟨a, haeq⟩ : ∃ a : ℝ, a = min (1 / 8 : ℝ) (1 / (|s.im| + 1)) := ⟨_, rfl⟩
  rw [← haeq] at ha
  have ha8 : a ≤ 1 / 8 := haeq ▸ min_le_left _ _
  have ha1 : a ≤ 1 / (|s.im| + 1) := haeq ▸ min_le_right _ _
  have haim : a * |s.im| ≤ 1 := by
    have h1 : a * |s.im| ≤ 1 / (|s.im| + 1) * |s.im| := mul_le_mul_of_nonneg_right ha1 (abs_nonneg _)
    have h2 : 1 / (|s.im| + 1) * |s.im| ≤ 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_one hden]
      linarith
    linarith
  obtain ⟨φ, hφ, hnn, hmid⟩ := exists_nonneg_bump ha
  have hlen : a + a + 2 * (1 / 8 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  refine zeta_ne_zero_of_statPos_pair hpos hφ hφ ha ha (by norm_num : (0 : ℝ) < 1 / 8) hlen s hs ?_
  have hv1 : ContDiff ℝ 1 φ := hφ.smooth.of_le (by exact_mod_cast le_top)
  have hXc : Continuous (crossCorr φ φ) :=
    continuous_crossCorr hφ.continuous hφ.hasCompactSupport hv1 hφ.hasCompactSupport
  have hX'c : Continuous (crossCorr φ (deriv φ)) :=
    continuous_crossCorr_deriv hφ.continuous hφ.hasCompactSupport (contDiff_one_deriv_of_smooth hφ.smooth)
      hφ.hasCompactSupport
  have hX : ∀ r, HasDerivAt (crossCorr φ φ) (crossCorr φ (deriv φ) r) r :=
    hasDerivAt_crossCorr hφ.continuous hφ.hasCompactSupport hv1 hφ.hasCompactSupport
  rw [dilMult_kap_eq hXc hX'c hX (a + 1 / 8) (by linarith) (crossCorr_zero_left hφ hφ (by linarith))
    (crossCorr_zero_right hφ hφ (by linarith)) s]
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hs
    linarith
  have hmid0 : φ (a / 2) ≠ 0 := by
    rw [hmid]
    exact one_ne_zero
  have him : (s - 1 / 2).im = s.im := by simp
  refine mul_ne_zero (neg_ne_zero.mpr hs0) ?_
  refine integral_cexp_ne_zero hXc (crossCorr_nonneg hnn hnn)
    (crossCorr_self_pos hφ.continuous hφ.hasCompactSupport hnn hmid0) (ρ := a) (fun r hr => ?_)
    (by linarith) (by linarith) (s - 1 / 2) (by rw [him]; exact haim)
  rcases lt_abs.mp hr with h | h
  · exact crossCorr_zero_right hφ hφ h
  · exact crossCorr_zero_left hφ hφ (by linarith)

/-- **Stationary positivity gives RH, with no explicit formula.** If the stationary Weil form is nonnegative on every
smooth function supported in `[0, L]`, for every `L > 0`, then RH.
Proof path: the form's definition (far pairing in kernel form), Abel summation, Landau's theorem on nonnegative Mellin
transforms; the argument the `ℚ(i)` and `ℚ(√−3)` routes need for their Weil criterion, where the explicit formula of
`L(·, χ)` is missing. -/
theorem riemannHypothesis_of_statPos (hpos : ∀ L : ℝ, 0 < L → StatPos L) : RiemannHypothesis :=
  RH.riemann_hypothesis_of_zeta_ne_zero (fun s hs => zeta_ne_zero_of_statPos hpos s hs)

end RH.OneSided

#print axioms RH.OneSided.dilMult_kap_eq
#print axioms RH.OneSided.integral_cexp_ne_zero
#print axioms RH.OneSided.exists_nonneg_bump
#print axioms RH.OneSided.zeta_ne_zero_of_statPos
#print axioms RH.OneSided.riemannHypothesis_of_statPos
