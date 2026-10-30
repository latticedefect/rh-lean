def slit : Set ℂ := {s : ℂ | 1 / 2 < s.re ∧ (s.im ≠ 0 ∨ s.re < 1)}

lemma slit_isOpen : IsOpen slit :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_ne_fun Complex.continuous_im continuous_const).union
      (isOpen_lt Complex.continuous_re continuous_const))

lemma slit_isPreconnected : IsPreconnected slit := by
  have ha : ((3 / 4 : ℝ) : ℂ) ∈ slit := ⟨by simp; norm_num, Or.inr (by simp; norm_num)⟩
  refine (StarConvex.isPathConnected ?_ ha).isConnected.isPreconnected
  intro z hz a b ha0 hb0 hab
  obtain ⟨hzre, hzim⟩ := hz
  have hre : (a • ((3 / 4 : ℝ) : ℂ) + b • z).re = a * (3 / 4) + b * z.re := by simp
  have him : (a • ((3 / 4 : ℝ) : ℂ) + b • z).im = b * z.im := by simp
  by_cases hb : b = 0
  · subst hb
    have : a = 1 := by linarith
    subst this
    refine ⟨by rw [hre]; norm_num, Or.inr (by rw [hre]; norm_num)⟩
  · have hbp : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hb)
    refine ⟨?_, ?_⟩
    · rw [hre]; nlinarith [mul_pos hbp (sub_pos.2 hzre)]
    · rw [him, hre]
      rcases hzim with h | h
      · left; exact mul_ne_zero hb h
      · right; nlinarith [mul_pos hbp (sub_pos.2 h)]

noncomputable def goldenPartial (N : ℕ) (s : ℂ) : ℂ :=
  ∏ p ∈ N.primesBelow, ((1 - (p : ℂ) ^ (-s)) * (1 - RH.Golden.chi5 p * (p : ℂ) ^ (-s)))

lemma goldenPartial_differentiable (N : ℕ) : Differentiable ℂ (goldenPartial N) := by
  have he : goldenPartial N = ∏ p ∈ N.primesBelow,
      (fun s : ℂ => (1 - (p : ℂ) ^ (-s)) * (1 - RH.Golden.chi5 p * (p : ℂ) ^ (-s))) := by
    funext s; simp [goldenPartial, Finset.prod_apply]
  rw [he]
  intro s
  apply DifferentiableAt.finset_prod
  intro p hp
  have hp0 : (p : ℂ) ≠ 0 := by
    have := (Nat.prime_of_mem_primesBelow hp).pos; exact_mod_cast this.ne'
  have hc : DifferentiableAt ℂ (fun s : ℂ => (p : ℂ) ^ (-s)) s :=
    (differentiableAt_id.neg).const_cpow (Or.inl hp0)
  exact (hc.const_sub 1).mul ((hc.const_mul _).const_sub 1)

lemma goldenPartial_tendsto {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun N => goldenPartial N s) atTop
      (𝓝 (riemannZeta s * DirichletCharacter.LFunction RH.Golden.chi5 s)⁻¹) := by
  have hz := riemannZeta_eulerProduct hs
  have hl := DirichletCharacter.LSeries_eulerProduct RH.Golden.chi5 hs
  rw [← DirichletCharacter.LFunction_eq_LSeries _ hs] at hl
  have hzne := riemannZeta_ne_zero_of_one_lt_re hs
  have hlne := DirichletCharacter.LFunction_ne_zero_of_one_le_re RH.Golden.chi5 (Or.inr (by
    intro h; rw [h] at hs; simp at hs)) hs.le
  have h := (hz.mul hl).inv₀ (mul_ne_zero hzne hlne)
  refine h.congr (fun N => ?_)
  unfold goldenPartial
  rw [← Finset.prod_mul_distrib]
  simp_rw [← mul_inv]
  rw [Finset.prod_inv_distrib, inv_inv]

theorem chi5_ne_one : RH.Golden.chi5 ≠ 1 := by
  intro h
  have h2 : RH.Golden.chi5 (2 : ZMod 5) = -1 := by
    have : quadraticChar (ZMod 5) 2 = -1 := by
      rw [quadraticChar_neg_one_iff_not_isSquare]; decide
    simp [RH.Golden.chi5, this]
  rw [h, MulChar.one_apply (by decide)] at h2
  norm_num at h2

/-- **The golden Euler-product door.** If the golden partial Euler products `∏_{p<N}(1 − p^{−s})(1 − χ₅(p)p^{−s})`
(the product over the prime ideals of `ℤ[φ]` of `1 − N𝔭^{−s}`) converge locally uniformly on `Re s > 1/2`, then the
golden closure `GoldenRH` holds. -/
theorem goldenRH_of_eulerProduct_converges {g : ℂ → ℂ}
    (hconv : TendstoLocallyUniformlyOn goldenPartial g atTop {s : ℂ | 1 / 2 < s.re}) :
    RH.Golden.GoldenRH := by
  intro s hs
  set F : ℂ → ℂ := fun s => riemannZeta s * DirichletCharacter.LFunction RH.Golden.chi5 s with hF
  by_cases hsl : s ∈ slit
  · have hUo : IsOpen {s : ℂ | 1 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hg : DifferentiableOn ℂ g {s : ℂ | 1 / 2 < s.re} :=
      hconv.differentiableOn (Eventually.of_forall fun N => (goldenPartial_differentiable N).differentiableOn) hUo
    have hFd : DifferentiableOn ℂ F slit := fun z hz => by
      have hz1 : z ≠ 1 := by
        rintro rfl; rcases hz.2 with h | h <;> simp at h
      exact ((differentiableAt_riemannZeta hz1).mul
        ((DirichletCharacter.differentiable_LFunction chi5_ne_one) z)).differentiableWithinAt
    have hA : AnalyticOnNhd ℂ (fun s => g s * F s) slit :=
      ((hg.mono (fun z hz => hz.1)).mul hFd).analyticOnNhd slit_isOpen
    have hEq := hA.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v := (1 : ℂ)))
      slit_isPreconnected (z₀ := 2 + Complex.I) ⟨by simp; norm_num, Or.inl (by simp)⟩ (by
        have hW : IsOpen ({s : ℂ | 1 < s.re} ∩ slit) :=
          (isOpen_lt continuous_const Complex.continuous_re).inter slit_isOpen
        filter_upwards [hW.mem_nhds ⟨by simp, ⟨by norm_num, Or.inl (by simp)⟩⟩] with z hz
        have hlim := hconv.tendsto_at (hz.2.1)
        have hgz : g z = (F z)⁻¹ := tendsto_nhds_unique hlim (goldenPartial_tendsto hz.1)
        have hFz : F z ≠ 0 := mul_ne_zero (riemannZeta_ne_zero_of_one_lt_re hz.1)
          (DirichletCharacter.LFunction_ne_zero_of_one_le_re _ (Or.inl chi5_ne_one) hz.1.le)
        simp only [hgz]; exact inv_mul_cancel₀ hFz)
    have := hEq hsl
    intro h0
    simp only [hF] at this
    rw [h0, mul_zero] at this
    exact zero_ne_one this
  · have h1 : 1 ≤ s.re := by
      by_contra h; push Not at h; exact hsl ⟨hs, Or.inr h⟩
    exact mul_ne_zero (riemannZeta_ne_zero_of_one_le_re h1)
      (DirichletCharacter.LFunction_ne_zero_of_one_le_re _ (Or.inl chi5_ne_one) h1)

/-- **And the root's leaf.** -/
theorem zeta_ne_zero_of_goldenEulerProduct {g : ℂ → ℂ}
    (hconv : TendstoLocallyUniformlyOn goldenPartial g atTop {s : ℂ | 1 / 2 < s.re})
    (s : ℂ) (hs : 1 / 2 < s.re) : riemannZeta s ≠ 0 :=
  left_ne_zero_of_mul (goldenRH_of_eulerProduct_converges hconv s hs)

end RH.Shot
