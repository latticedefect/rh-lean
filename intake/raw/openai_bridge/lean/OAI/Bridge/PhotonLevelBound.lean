import OAI.Bridge.PhotonLevel

/-!
# The strong front on the photon tower (2026-10-20)

From the exact identity `PhotonLevel.R_sub_L_eq`:
`R(s) − L_b(s) = (Δ(s)/6 − λ^{−s} E(s) − λ^{s−2} E(2−s))/(X^s Γ(s))`.

* `norm_farTail_le`: `‖E_a(s)‖ ≤ K_T·e^{−a/(2X_Q)}` for `a ≥ 1`, `Re s ≥ 0`. The target theta minus its constant decays
  exponentially (`CMStrip.ThetaAux.norm_theta_le`).
* `norm_Δ_le`: the window tail `‖Δ(s)‖ ≤ 2·160·C·X³·e^{−N/(4X)}·tailConst 1` for `0 ≤ Re s ≤ 2`
  (`CMStrip.ThetaAux.norm_integral_theta_le`).
* `norm_R_sub_L_le` (**proved** from these): on `0 < Re s < 2`,
  `‖R(s) − L_b(s)‖ ≤ ‖1/Γ(s)‖·(window tail/6 + 2(q/Q)·K_T·e^{−√(q/Q)/(2X_Q)})`.
* `photon_zero_pinned` (**proved**): every zero of the renormalized photon level is pinned to `L_b` within that
  error. The far-tail term is `e^{−c√q}`, so this is the strong front on the `ζ` tower.
-/

namespace OAI

noncomputable section
open Filter Topology MeasureTheory Complex
open scoped Real

namespace Bridge.PhotonLevelBound
open Bridge.CMStrip Bridge.PhotonLevels

/-- The far-tail constant `K_T = 160 (B + |b₀|) X_Q³ · 2X_Q`. -/
def tailK (T : PhotonTarget) : ℝ := 160 * (T.B + ‖T.b 0‖) * scale T.Q ^ 3 * (2 * scale T.Q)

/-- The target's coefficients with the constant term removed are bounded by `(B + |b₀|) n²`. -/
lemma norm_dropConst_le (T : PhotonTarget) (n : ℕ) :
    ‖(fun n : ℕ => if n = 0 then (0 : ℂ) else T.b n) n‖ ≤ (T.B + ‖T.b 0‖) * (n : ℝ) ^ 2 := by
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte]
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      nlinarith
    have := T.b_bound n
    nlinarith [norm_nonneg (T.b 0)]

/-- `θ_b − b₀` is the theta of the coefficients with the constant term removed. -/
lemma theta_sub_const_eq (T : PhotonTarget) {v : ℝ} (hv : 0 < v) :
    theta T.b T.Q v - T.b 0 = theta (fun n : ℕ => if n = 0 then (0 : ℂ) else T.b n) T.Q v := by
  have hs := summable_theta_term T.Q_pos hv (norm_dropConst_le T)
  have hs1 := (summable_nat_add_iff 1).mpr hs
  unfold theta
  rw [hs.tsum_eq_zero_add, tsum_eq_zero_add' (f := fun n : ℕ =>
    T.b n * ((Real.exp (-2 * π * n * v / Real.sqrt T.Q) : ℝ) : ℂ)) (by simpa using hs1)]
  simp

/-- Pointwise bound on the far-tail integrand. -/
lemma norm_farTail_integrand_le (T : PhotonTarget) (hXQ : 1 ≤ scale T.Q) (hB : 0 ≤ T.B) {v : ℝ}
    (hv : 1 ≤ v) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖(theta T.b T.Q v - T.b 0) * (v : ℂ) ^ (-s)‖ ≤
      160 * (T.B + ‖T.b 0‖) * scale T.Q ^ 3 * Real.exp (-(1 / (2 * scale T.Q)) * v) := by
  have hv0 : 0 < v := by linarith
  rw [theta_sub_const_eq T hv0, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hv0]
  have h1 := norm_theta_le (N := 1) T.Q_pos hXQ hv (add_nonneg hB (norm_nonneg _))
    (fun n hn => by simp [Nat.lt_one_iff.mp hn]) (norm_dropConst_le T)
  have h2 : v ^ (-s).re ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hv (by simp; linarith)
  have e : -(((1 : ℕ) : ℝ) * v / (2 * scale T.Q)) = -(1 / (2 * scale T.Q)) * v := by
    push_cast; ring
  rw [e] at h1
  have hK : 0 ≤ 160 * (T.B + ‖T.b 0‖) * scale T.Q ^ 3 * Real.exp (-(1 / (2 * scale T.Q)) * v) := by
    have := scale_pos T.Q_pos
    have := add_nonneg hB (norm_nonneg (T.b 0))
    positivity
  calc _ ≤ (160 * (T.B + ‖T.b 0‖) * scale T.Q ^ 3 * Real.exp (-(1 / (2 * scale T.Q)) * v)) * 1 :=
        mul_le_mul h1 h2 (Real.rpow_nonneg hv0.le _) hK
    _ = _ := mul_one _

/-- **The far tail is exponentially small.** -/
lemma norm_farTail_le (T : PhotonTarget) (hXQ : 1 ≤ scale T.Q) (hB : 0 ≤ T.B) {a : ℝ} (ha : 1 ≤ a)
    {s : ℂ} (hs : 0 ≤ s.re) :
    ‖T.farTail a s‖ ≤ tailK T * Real.exp (-(a / (2 * scale T.Q))) := by
  unfold PhotonTarget.farTail
  have hX0 : 0 < scale T.Q := by linarith
  have hc : -(1 / (2 * scale T.Q)) < 0 := by
    have : 0 < 1 / (2 * scale T.Q) := by positivity
    linarith
  have hg := (integrableOn_exp_mul_Ioi hc a).const_mul (160 * (T.B + ‖T.b 0‖) * scale T.Q ^ 3)
  refine (norm_integral_le_of_norm_le hg (ae_restrict_of_forall_mem measurableSet_Ioi
    (fun v hv => norm_farTail_integrand_le T hXQ hB (ha.trans (le_of_lt hv)) hs))).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_exp_mul_Ioi hc a]
  have e : -(1 / (2 * scale T.Q)) * a = -(a / (2 * scale T.Q)) := by ring
  rw [e]
  unfold tailK
  field_simp

/-- **The window tail.** -/
lemma norm_Δ_le {T : PhotonTarget} (P : PhotonLevel T) (hXq : 1 ≤ scale P.q) (hC : 0 ≤ P.C)
    (hy : scale P.q ≤ P.N) {s : ℂ} (hs0 : 0 ≤ s.re) (hs2 : s.re ≤ 2) :
    ‖P.Δ s‖ ≤ 2 * (160 * P.C * scale P.q ^ 3 * Real.exp (-((P.N : ℝ) / (4 * scale P.q))) * tailConst 1) := by
  have hq := P.q_pos
  have hN1 : 1 ≤ P.N := P.N_pos
  have hbN : ∀ n, n < P.N → (fun n => P.S n - 6 * T.b n) n = 0 := fun n hn => by
    simp only [P.window n hn, sub_self]
  have hb : ∀ n, ‖(fun n => P.S n - 6 * T.b n) n‖ ≤ P.C * (n : ℝ) ^ 2 := fun n => P.diff_bound n
  have hw1 : (s - 1).re ≤ 1 := by simp; linarith
  have hw2 : (1 - s).re ≤ 1 := by simp; linarith
  have hm : (-1 : ℝ) < 1 := by norm_num
  have hi1 := integrableOn_theta_cpow hq hXq hC hN1 hbN hb hw1 hm
  have hi2 := integrableOn_theta_cpow hq hXq hC hN1 hbN hb hw2 hm
  have h1 := norm_integral_theta_le hq hXq hC hbN hb hy hw1 hm
  have h2 := norm_integral_theta_le hq hXq hC hbN hb hy hw2 hm
  unfold PhotonLevel.Δ
  simp only [mul_add]
  rw [integral_add hi1 hi2]
  refine (norm_add_le _ _).trans ?_
  unfold tailConst
  linarith

lemma lam_pos {T : PhotonTarget} (P : PhotonLevel T) : 0 < P.lam :=
  Real.sqrt_pos.mpr (div_pos T.Q_pos P.q_pos)

lemma lam_le_one {T : PhotonTarget} (P : PhotonLevel T) : P.lam ≤ 1 := by
  unfold PhotonLevel.lam
  rw [Real.sqrt_le_one]
  exact (div_le_one P.q_pos).mpr P.Q_le

lemma one_div_lam {T : PhotonTarget} (P : PhotonLevel T) : 1 / P.lam = Real.sqrt (P.q / T.Q) := by
  unfold PhotonLevel.lam
  rw [one_div, ← Real.sqrt_inv, inv_div]

lemma lam_rpow_le {T : PhotonTarget} (P : PhotonLevel T) {e : ℝ} (he : -2 ≤ e) :
    P.lam ^ e ≤ P.q / T.Q := by
  have h0 := lam_pos P
  have h1 := lam_le_one P
  calc P.lam ^ e ≤ P.lam ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge h0 h1 he
    _ = P.q / T.Q := by
        unfold PhotonLevel.lam
        rw [Real.rpow_neg (Real.sqrt_nonneg _), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, Real.sq_sqrt (div_pos T.Q_pos P.q_pos).le, inv_div]

/-- **The strong bound on the photon tower.** -/
theorem norm_R_sub_L_le {T : PhotonTarget} (P : PhotonLevel T) (hXq : 1 ≤ scale P.q)
    (hXQ : 1 ≤ scale T.Q) (hB : 0 ≤ T.B) (hC : 0 ≤ P.C) (hy : scale P.q ≤ P.N)
    {s : ℂ} (hs0 : 0 < s.re) (hs2 : s.re < 2) (hs1 : s ≠ 1) {G : ℝ} (hG : ‖(Complex.Gamma s)⁻¹‖ ≤ G) :
    ‖P.R s - T.L s‖ ≤ G * (2 * (160 * P.C * scale P.q ^ 3 *
        Real.exp (-((P.N : ℝ) / (4 * scale P.q))) * tailConst 1) / 6 +
      2 * (P.q / T.Q) * (tailK T * Real.exp (-(Real.sqrt (P.q / T.Q) / (2 * scale T.Q))))) := by
  have h0 : s ≠ 0 := by intro h; rw [h] at hs0; simp at hs0
  have h2 : s ≠ 2 := by intro h; rw [h] at hs2; norm_num at hs2
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs0
  rw [P.R_sub_L_eq h0 hs1 h2 hΓ]
  have hl0 := lam_pos P
  have ha : 1 ≤ 1 / P.lam := by rw [le_div_iff₀ hl0, one_mul]; exact lam_le_one P
  have hX0 : 0 < scale P.q := by linarith
  set W := 2 * (160 * P.C * scale P.q ^ 3 * Real.exp (-((P.N : ℝ) / (4 * scale P.q))) * tailConst 1) with hW
  set Ef := tailK T * Real.exp (-(Real.sqrt (P.q / T.Q) / (2 * scale T.Q))) with hEf
  have hΔ := norm_Δ_le P hXq hC hy hs0.le hs2.le
  have hE1 : ‖T.farTail (1 / P.lam) s‖ ≤ Ef := by
    rw [hEf, ← one_div_lam P]; exact norm_farTail_le T hXQ hB ha hs0.le
  have hE2 : ‖T.farTail (1 / P.lam) (2 - s)‖ ≤ Ef := by
    rw [hEf, ← one_div_lam P]
    exact norm_farTail_le T hXQ hB ha (by simp; linarith)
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
    rw [hEf]; unfold tailK
    have hXQ0 := scale_pos T.Q_pos
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (add_nonneg hB (norm_nonneg _))) (pow_nonneg hXQ0.le 3)) (by positivity)) (Real.exp_pos _).le
  have hqQ : 0 ≤ P.q / T.Q := div_nonneg P.q_pos.le T.Q_pos.le
  rw [norm_div, norm_mul, div_eq_mul_inv, mul_inv]
  calc _ ≤ (W / 6 + 2 * (P.q / T.Q) * Ef) * (1 * G) := by
        apply mul_le_mul hnum _ (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (inv_nonneg.mpr (norm_nonneg _)))
          (by positivity)
        exact mul_le_mul (inv_le_one_of_one_le₀ hXs) hΓn (inv_nonneg.mpr (norm_nonneg _)) zero_le_one
    _ = _ := by ring

/-- **The strong front on the photon tower:** every zero of the renormalized level is pinned to `L_b`. -/
theorem photon_zero_pinned {T : PhotonTarget} (P : PhotonLevel T) (hXq : 1 ≤ scale P.q)
    (hXQ : 1 ≤ scale T.Q) (hB : 0 ≤ T.B) (hC : 0 ≤ P.C) (hy : scale P.q ≤ P.N)
    {ρ : ℂ} (hρ0 : 0 < ρ.re) (hρ2 : ρ.re < 2) (hρ1 : ρ ≠ 1) {G : ℝ}
    (hG : ‖(Complex.Gamma ρ)⁻¹‖ ≤ G) (hzero : P.R ρ = 0) :
    ‖T.L ρ‖ ≤ G * (2 * (160 * P.C * scale P.q ^ 3 *
        Real.exp (-((P.N : ℝ) / (4 * scale P.q))) * tailConst 1) / 6 +
      2 * (P.q / T.Q) * (tailK T * Real.exp (-(Real.sqrt (P.q / T.Q) / (2 * scale T.Q))))) := by
  have h := norm_R_sub_L_le P hXq hXQ hB hC hy hρ0 hρ2 hρ1 hG
  rwa [hzero, zero_sub, norm_neg] at h

end Bridge.PhotonLevelBound

end

end OAI

#print axioms OAI.Bridge.PhotonLevelBound.norm_R_sub_L_le
#print axioms OAI.Bridge.PhotonLevelBound.photon_zero_pinned
#print axioms OAI.Bridge.PhotonLevelBound.norm_farTail_le
#print axioms OAI.Bridge.PhotonLevelBound.norm_Δ_le
