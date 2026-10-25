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
