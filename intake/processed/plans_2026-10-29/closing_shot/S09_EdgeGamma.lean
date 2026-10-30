theorem bessel_integral_tendsto_Gamma (ν : ℂ) (hν : 0 < ν.re) :
    Tendsto (fun x : ℝ => ∫ τ in Ioi (0 : ℝ), (Real.exp (-(τ + x ^ 2 / (4 * τ))) : ℂ) * ((τ : ℂ) ^ (ν - 1)))
      (𝓝[>] 0) (𝓝 (Complex.Gamma ν)) := by
  rw [Complex.Gamma_eq_integral hν, Complex.GammaIntegral]
  apply tendsto_integral_filter_of_dominated_convergence (fun τ => Real.exp (-τ) * τ ^ (ν.re - 1))
  · exact Eventually.of_forall fun x => by
      apply Measurable.aestronglyMeasurable
      apply Measurable.mul
      · exact Complex.measurable_ofReal.comp (Real.measurable_exp.comp (by fun_prop))
      · exact (Complex.measurable_ofReal.pow_const _)
  · exact Eventually.of_forall fun x => by
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun τ hτ => ?_)
      have hτ' : (0:ℝ) < τ := hτ
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hτ', Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      simp only [Complex.sub_re, Complex.one_re]
      gcongr
      have : 0 ≤ x ^ 2 / (4 * τ) := by positivity
      linarith
  · exact Real.GammaIntegral_convergent hν
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun τ hτ => ?_)
    have hτ' : (0:ℝ) < τ := hτ
    have hc : ContinuousAt (fun x : ℝ => (Real.exp (-(τ + x ^ 2 / (4 * τ))) : ℂ) * ((τ : ℂ) ^ (ν - 1))) 0 := by
      fun_prop (disch := positivity)
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    have h0 : (Real.exp (-(τ + (0:ℝ) ^ 2 / (4 * τ))) : ℂ) * ((τ : ℂ) ^ (ν - 1))
        = (Real.exp (-τ) : ℂ) * ((τ : ℂ) ^ (ν - 1)) := by simp
    rw [h0] at this
    convert this using 1

/-- **The K-Bessel edge carries the archimedean Gamma factor.** For `Re ν > 0`, `(x/2)^ν · k_ν(x) → Γ(ν)` as `x → 0⁺`,
where `k_ν(x) = ∫₀^∞ e^{−x(t+1/t)/2} t^{ν−1} dt = 2K_ν(x)` is the sealed `besselKernel`. -/
theorem besselKernel_tendsto_Gamma (ν : ℂ) (hν : 0 < ν.re) :
    Tendsto (fun x : ℝ => (((x / 2 : ℝ)) : ℂ) ^ ν * RH.Bessel.ArchBessel.besselKernel ν x)
      (𝓝[>] 0) (𝓝 (Complex.Gamma ν)) := by
  refine (bessel_integral_tendsto_Gamma ν hν).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : (0:ℝ) < x := hx
  rw [RH.Bessel.ArchBessel.besselKernel_eq_cpow_mul_integral_exp_neg_sub_sq_div ν x hx', ← mul_assoc,
    ← Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity)]
  have : ((x / 2 : ℝ) : ℂ) * ((2 / x : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul]; field_simp; simp
  rw [this, Complex.one_cpow, one_mul]

end RH.Shot
