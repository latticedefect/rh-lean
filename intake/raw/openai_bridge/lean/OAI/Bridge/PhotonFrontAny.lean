import OAI.Bridge.PhotonLevelBound
import OAI.Bridge.PhotonTargetEta0

/-!
# The photon front at every scale, on OpenAI's `L(η₀)` (2026-10-20)

`PhotonLevelBound.norm_farTail_le` was stated with the hypothesis `1 ≤ scale Q`, so that it could reuse
`CMStrip.norm_theta_le`. That hypothesis is not needed, and it fails for the `ℤ[ω]` target
(`Q = 3`, `scale 3 ≈ 0.28`). Here the far tail is bounded at every scale, from the any-scale decay
`PhotonLevels.Aux.norm_theta_le_exp`:

* `norm_farTail_le_any` (**proved**): `‖E_a(s)‖ ≤ K'_T·e^{−a/X_Q}` for `a ≥ 1`, `Re s ≥ 0`, any `Q > 0`.
* `norm_R_sub_L_le_any`, `photon_zero_pinned_any` (**proved**): the strong bound and front, with no scale
  hypothesis on the target.
* `photon_zero_pinned_eta0` (**proved**): on the `ℤ[ω]` target, every zero of a renormalized photon level is
  pinned to **OpenAI's `LFunction η₀`** within `‖1/Γ‖·(window tail + 2(q/3)·K'·e^{−√(q/3)/X₃})`.
-/

namespace OAI

noncomputable section
open Filter Topology MeasureTheory Complex
open scoped Real

namespace Bridge.PhotonFrontAny
open SevenEighths SevenEighths.HeckeFamily Bridge.CMStrip Bridge.PhotonLevels Bridge.PhotonLevelBound
open Bridge.PhotonEta0 Bridge.Hurwitz

lemma B'_nonneg (T : PhotonTarget) : 0 ≤ T.B' :=
  add_nonneg (le_max_right _ _) (le_max_right _ _)

lemma decayConst_nonneg {B q : ℝ} (hB : 0 ≤ B) : 0 ≤ Aux.decayConst B q := by
  unfold Aux.decayConst
  exact mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun n => mul_nonneg hB
    (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le))

/-- The far-tail constant at any scale: `K'_T = decayConst(B', Q)·X_Q`. -/
def tailKA (T : PhotonTarget) : ℝ := Aux.decayConst T.B' T.Q * scale T.Q

lemma tailKA_nonneg (T : PhotonTarget) : 0 ≤ tailKA T :=
  mul_nonneg (decayConst_nonneg (B'_nonneg T)) (scale_pos T.Q_pos).le

lemma norm_farTail_integrand_le_any (T : PhotonTarget) {v : ℝ} (hv : 1 ≤ v) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖(theta T.b T.Q v - T.b 0) * (v : ℂ) ^ (-s)‖ ≤
      Aux.decayConst T.B' T.Q * Real.exp (-(1 / scale T.Q) * v) := by
  have hv0 : 0 < v := by linarith
  rw [T.theta_sub_eq T.Q_pos hv0, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hv0]
  have h1 := Aux.norm_theta_le_exp T.Q_pos (B'_nonneg T) T.zap_b_bound hv
  have h2 : v ^ (-s).re ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hv (by simp; linarith)
  calc ‖theta (Aux.zap T.b) T.Q v‖ * v ^ (-s).re
      ≤ (Aux.decayConst T.B' T.Q * Real.exp (-(1 / scale T.Q) * v)) * 1 :=
        mul_le_mul h1 h2 (Real.rpow_nonneg hv0.le _)
          (mul_nonneg (decayConst_nonneg (B'_nonneg T)) (Real.exp_pos _).le)
    _ = _ := mul_one _

/-- **The far tail at every scale.** -/
lemma norm_farTail_le_any (T : PhotonTarget) {a : ℝ} (ha : 1 ≤ a) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖T.farTail a s‖ ≤ tailKA T * Real.exp (-(a / scale T.Q)) := by
  unfold PhotonTarget.farTail
  have hX0 := scale_pos T.Q_pos
  have hc : -(1 / scale T.Q) < 0 := by
    have : 0 < 1 / scale T.Q := by positivity
    linarith
  have hg := (integrableOn_exp_mul_Ioi hc a).const_mul (Aux.decayConst T.B' T.Q)
  refine (norm_integral_le_of_norm_le hg (ae_restrict_of_forall_mem measurableSet_Ioi
    (fun v hv => norm_farTail_integrand_le_any T (ha.trans (le_of_lt hv)) hs))).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_exp_mul_Ioi hc a]
  have e : -(1 / scale T.Q) * a = -(a / scale T.Q) := by ring
  rw [e]
  unfold tailKA
  field_simp

theorem norm_R_sub_L_le_any {T : PhotonTarget} (P : PhotonLevel T) (hXq : 1 ≤ scale P.q)
    (hC : 0 ≤ P.C) (hy : scale P.q ≤ P.N)
    {s : ℂ} (hs0 : 0 < s.re) (hs2 : s.re < 2) (hs1 : s ≠ 1) {G : ℝ} (hG : ‖(Complex.Gamma s)⁻¹‖ ≤ G) :
    ‖P.R s - T.L s‖ ≤ G * (2 * (160 * P.C * scale P.q ^ 3 *
        Real.exp (-((P.N : ℝ) / (4 * scale P.q))) * tailConst 1) / 6 +
      2 * (P.q / T.Q) * (tailKA T * Real.exp (-(Real.sqrt (P.q / T.Q) / scale T.Q)))) := by
  have h0 : s ≠ 0 := by intro h; rw [h] at hs0; simp at hs0
  have h2 : s ≠ 2 := by intro h; rw [h] at hs2; norm_num at hs2
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs0
  rw [P.R_sub_L_eq h0 hs1 h2 hΓ]
  have hl0 := lam_pos P
  have ha : 1 ≤ 1 / P.lam := by rw [le_div_iff₀ hl0, one_mul]; exact lam_le_one P
  have hX0 : 0 < scale P.q := by linarith
  set W := 2 * (160 * P.C * scale P.q ^ 3 * Real.exp (-((P.N : ℝ) / (4 * scale P.q))) * tailConst 1) with hW
  set Ef := tailKA T * Real.exp (-(Real.sqrt (P.q / T.Q) / scale T.Q)) with hEf
  have hΔ := norm_Δ_le P hXq hC hy hs0.le hs2.le
  have hE1 : ‖T.farTail (1 / P.lam) s‖ ≤ Ef := by
    rw [hEf, ← one_div_lam P]; exact norm_farTail_le_any T ha hs0.le
  have hE2 : ‖T.farTail (1 / P.lam) (2 - s)‖ ≤ Ef := by
    rw [hEf, ← one_div_lam P]
    exact norm_farTail_le_any T ha (by simp; linarith)
  have hl1 : ‖((P.lam : ℝ) : ℂ) ^ (-s)‖ ≤ P.q / T.Q := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hl0]
    exact lam_rpow_le P (by simp; linarith)
  have hl2 : ‖((P.lam : ℝ) : ℂ) ^ (s - 2)‖ ≤ P.q / T.Q := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hl0]
    exact lam_rpow_le P (by simp; linarith)
  have hnum : ‖P.Δ s / 6 - ((P.lam : ℝ) : ℂ) ^ (-s) * T.farTail (1 / P.lam) s -
      ((P.lam : ℝ) : ℂ) ^ (s - 2) * T.farTail (1 / P.lam) (2 - s)‖ ≤ W / 6 + 2 * (P.q / T.Q) * Ef := by
    have hqQ : 0 ≤ P.q / T.Q := div_nonneg P.q_pos.le T.Q_pos.le
    have h6 : ‖(6 : ℂ)‖ = 6 := by norm_num
    calc _ ≤ ‖P.Δ s / 6‖ + ‖((P.lam : ℝ) : ℂ) ^ (-s) * T.farTail (1 / P.lam) s‖ +
          ‖((P.lam : ℝ) : ℂ) ^ (s - 2) * T.farTail (1 / P.lam) (2 - s)‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ W / 6 + (P.q / T.Q) * Ef + (P.q / T.Q) * Ef := by
          rw [norm_div, norm_mul, norm_mul, h6]
          gcongr
      _ = _ := by ring
  have hXs : 1 ≤ ‖((scale P.q : ℝ) : ℂ) ^ s‖ := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hX0]; exact Real.one_le_rpow hXq hs0.le
  have hΓn : ‖Complex.Gamma s‖⁻¹ ≤ G := by rwa [norm_inv] at hG
  have hΓ0 : 0 < ‖Complex.Gamma s‖ := norm_pos_iff.mpr hΓ
  have hG0 : 0 ≤ G := (norm_nonneg _).trans hG
  have hJ : 0 ≤ tailConst 1 := by
    unfold tailConst
    refine integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => ?_))
    have : 0 < t := lt_trans zero_lt_one ht
    simp only [Pi.zero_apply]
    positivity
  have hW0 : 0 ≤ W := by
    rw [hW]
    exact mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC)
      (pow_nonneg hX0.le 3)) (Real.exp_pos _).le) hJ)
  have hEf0 : 0 ≤ Ef := by
    rw [hEf]
    exact mul_nonneg (tailKA_nonneg T) (Real.exp_pos _).le
  have hqQ : 0 ≤ P.q / T.Q := div_nonneg P.q_pos.le T.Q_pos.le
  rw [norm_div, norm_mul, div_eq_mul_inv, mul_inv]
  calc _ ≤ (W / 6 + 2 * (P.q / T.Q) * Ef) * (1 * G) := by
        apply mul_le_mul hnum _ (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (inv_nonneg.mpr (norm_nonneg _)))
          (by positivity)
        exact mul_le_mul (inv_le_one_of_one_le₀ hXs) hΓn (inv_nonneg.mpr (norm_nonneg _)) zero_le_one
    _ = _ := by ring


/-- **The strong front at every scale.** -/
theorem photon_zero_pinned_any {T : PhotonTarget} (P : PhotonLevel T) (hXq : 1 ≤ scale P.q)
    (hC : 0 ≤ P.C) (hy : scale P.q ≤ P.N)
    {ρ : ℂ} (hρ0 : 0 < ρ.re) (hρ2 : ρ.re < 2) (hρ1 : ρ ≠ 1) {G : ℝ}
    (hG : ‖(Complex.Gamma ρ)⁻¹‖ ≤ G) (hzero : P.R ρ = 0) :
    ‖T.L ρ‖ ≤ G * (2 * (160 * P.C * scale P.q ^ 3 *
        Real.exp (-((P.N : ℝ) / (4 * scale P.q))) * tailConst 1) / 6 +
      2 * (P.q / T.Q) * (tailKA T * Real.exp (-(Real.sqrt (P.q / T.Q) / scale T.Q)))) := by
  have h := norm_R_sub_L_le_any P hXq hC hy hρ0 hρ2 hρ1 hG
  rwa [hzero, zero_sub, norm_neg] at h

/-- **The strong front on OpenAI's `L(η₀)`.** Every zero of a renormalized photon level over the `ℤ[ω]` target
is pinned to a zero of OpenAI's `LFunction η₀ = ζ·L(χ₋₃)`. -/
theorem photon_zero_pinned_eta0 (P : PhotonLevel photonTargetEta0) (hXq : 1 ≤ scale P.q)
    (hC : 0 ≤ P.C) (hy : scale P.q ≤ P.N)
    {ρ : ℂ} (hρ0 : 0 < ρ.re) (hρ2 : ρ.re < 2) (hρ1 : ρ ≠ 1) {G : ℝ}
    (hG : ‖(Complex.Gamma ρ)⁻¹‖ ≤ G) (hzero : P.R ρ = 0) :
    ‖LFunction η₀ ρ‖ ≤ G * (2 * (160 * P.C * scale P.q ^ 3 *
        Real.exp (-((P.N : ℝ) / (4 * scale P.q))) * tailConst 1) / 6 +
      2 * (P.q / photonTargetEta0.Q) * (tailKA photonTargetEta0 *
        Real.exp (-(Real.sqrt (P.q / photonTargetEta0.Q) / scale photonTargetEta0.Q)))) := by
  have h0 : ρ ≠ 0 := by intro h; rw [h] at hρ0; simp at hρ0
  rw [← photonTarget_eta0_L h0 hρ1]
  exact photon_zero_pinned_any P hXq hC hy hρ0 hρ2 hρ1 hG hzero

end Bridge.PhotonFrontAny

end

end OAI

#print axioms OAI.Bridge.PhotonFrontAny.norm_farTail_le_any
#print axioms OAI.Bridge.PhotonFrontAny.photon_zero_pinned_any
#print axioms OAI.Bridge.PhotonFrontAny.photon_zero_pinned_eta0
