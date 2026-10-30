lemma xi_differentiable' : Differentiable ℂ xi := by
  unfold xi
  exact ((differentiable_id.mul (differentiable_id.sub_const 1)).mul differentiable_completedZeta₀).add_const 1

lemma xi_zero' : xi 0 = 1 := by simp [xi]

lemma testH_apply' (p : Polynomial ℂ) (s : ℂ) :
    testH p s = p.eval s * starRingEnd ℂ (p.eval (1 - starRingEnd ℂ s)) := by
  unfold testH
  congr 1
  rw [Polynomial.eval_map, show (1 - s) = starRingEnd ℂ (1 - starRingEnd ℂ s) by simp,
    Polynomial.eval₂_at_apply]

theorem weil_rect_converse {z w : ℂ} (hre : z.re ≤ w.re) (him : z.im ≤ w.im)
    (hbd : ∀ s ∈ bdry z w, xi s ≠ 0)
    (hline : ∀ ρ ∈ rect z w, xi ρ = 0 → ρ.re = 1 / 2) (p : Polynomial ℂ) :
    0 ≤ ((2 * (Real.pi : ℂ) * I)⁻¹ * rectIntegral (fun s => testH p s * logDeriv xi s) z w).re := by
  have hne : ∃ s, xi s ≠ 0 := ⟨0, by rw [xi_zero']; exact one_ne_zero⟩
  rw [two_pi_I_inv_mul_rectIntegral_mul_logDeriv_entire xi_differentiable' hne hre him hbd
    (fun x _ => by unfold testH; fun_prop)]
  rw [Complex.re_sum]
  refine Finset.sum_nonneg fun ρ hρ => ?_
  have hρ' : ρ ∈ rect z w ∧ xi ρ = 0 := by simpa using hρ
  have hfix : 1 - starRingEnd ℂ ρ = ρ := by
    apply Complex.ext
    · simp [hline ρ hρ'.1 hρ'.2]; norm_num
    · simp
  rw [testH_apply', hfix, Complex.mul_conj]
  have : ((analyticOrderNatAt xi ρ : ℂ) * (Complex.normSq (Polynomial.eval ρ p) : ℂ)).re
      = (analyticOrderNatAt xi ρ : ℝ) * Complex.normSq (Polynomial.eval ρ p) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [this]
  exact mul_nonneg (Nat.cast_nonneg _) (Complex.normSq_nonneg _)

lemma xi_one_sub (s : ℂ) : xi (1 - s) = xi s := by
  unfold xi
  rw [completedRiemannZeta₀_one_sub]
  ring

lemma Gammaℝ_conj (s : ℂ) : Gammaℝ (starRingEnd ℂ s) = starRingEnd ℂ (Gammaℝ s) := by
  rw [Gammaℝ_def, Gammaℝ_def, map_mul, ← Complex.Gamma_conj]
  congr 1
  · rw [show -starRingEnd ℂ s / 2 = starRingEnd ℂ (-s / 2) by rw [map_div₀, map_neg, map_ofNat]]
    rw [Complex.cpow_conj _ _ (by rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le]; exact Real.pi_pos.ne)]
    simp
  · congr 1; rw [map_div₀, map_ofNat]

lemma xi_conj (s : ℂ) : xi (starRingEnd ℂ s) = starRingEnd ℂ (xi s) := by
  have hg : AnalyticOnNhd ℂ (fun z => starRingEnd ℂ (xi (starRingEnd ℂ z))) Set.univ :=
    DifferentiableOn.analyticOnNhd (fun z _ =>
      (differentiableAt_conj_conj_iff.mpr (xi_differentiable' _)).differentiableWithinAt) isOpen_univ
  have hx : AnalyticOnNhd ℂ xi Set.univ := xi_differentiable'.differentiableOn.analyticOnNhd isOpen_univ
  have key : ∀ z : ℂ, 1 < z.re → starRingEnd ℂ (xi (starRingEnd ℂ z)) = xi z := by
    intro z hz
    have hz0 : z ≠ 0 := fun h => by rw [h] at hz; norm_num at hz
    have hz1 : z ≠ 1 := fun h => by rw [h] at hz; norm_num at hz
    have hcz : 1 < (starRingEnd ℂ z).re := by simpa using hz
    have hc0 : starRingEnd ℂ z ≠ 0 := fun h => by rw [h] at hcz; norm_num at hcz
    have hc1 : starRingEnd ℂ z ≠ 1 := fun h => by rw [h] at hcz; norm_num at hcz
    have hxi : ∀ u : ℂ, u ≠ 0 → u ≠ 1 → 0 < u.re →
        xi u = u * (u - 1) * (Gammaℝ u * riemannZeta u) := by
      intro u h0 h1 hpos
      have hΓ := Complex.Gammaℝ_ne_zero_of_re_pos hpos
      rw [riemannZeta_def_of_ne_zero h0, mul_div_cancel₀ _ hΓ]
      unfold xi
      rw [completedRiemannZeta_eq]
      field_simp [sub_ne_zero.mpr h1, sub_ne_zero.mpr (Ne.symm h1)]
      ring
    rw [hxi _ hc0 hc1 (by linarith), hxi _ hz0 hz1 (by linarith), Gammaℝ_conj, riemannZeta_conj]
    simp [map_mul, map_sub]
  have hEq := hg.eqOn_of_preconnected_of_eventuallyEq hx isPreconnected_univ (Set.mem_univ (2 : ℂ)) (by
    have hW : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hW.mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    exact key z hz)
  have := hEq (Set.mem_univ (starRingEnd ℂ s))
  simp only [Complex.conj_conj] at this
  rw [← this]

theorem xi_zero_one_sub_conj {ρ : ℂ} (h : xi ρ = 0) : xi (1 - starRingEnd ℂ ρ) = 0 := by
  rw [xi_one_sub, xi_conj, h, map_zero]

end RH.Shot
