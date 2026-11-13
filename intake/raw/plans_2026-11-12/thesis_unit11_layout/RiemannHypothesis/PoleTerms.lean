import RiemannHypothesis.ExplicitFormula
import RiemannHypothesis.MellinAtom

open Complex MeasureTheory
open RiemannHypothesis RiemannHypothesis.Xi RiemannHypothesis.ExplicitFormulaWindows
open RiemannHypothesis.GuinandWeil

namespace RiemannHypothesis.PoleTerms

/-- **The split.** `logDeriv ξ = 1/s + 1/(s-1) + logDeriv Λ` on the region
`s ≠ 0`, `s ≠ 1`, `Λ(s) = completedRiemannZeta s ≠ 0` (in particular on `Re s = 1+ε`). -/
theorem logDeriv_xi_split (s : ℂ) (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (hΛ : completedRiemannZeta s ≠ 0) :
    logDeriv xi s = 1 / s + 1 / (s - 1) + logDeriv completedRiemannZeta s := by
  set P : ℂ → ℂ := fun z => z * (z - 1) / 2 * completedRiemannZeta z with hPdef
  -- ξ agrees with the product form on the open punctured domain, a nbhd of s.
  have hopen : IsOpen ({z : ℂ | z ≠ 0} ∩ {z : ℂ | z ≠ 1}) := isOpen_ne.inter isOpen_ne
  have hnhds : ({z : ℂ | z ≠ 0} ∩ {z : ℂ | z ≠ 1}) ∈ nhds s := hopen.mem_nhds ⟨hs0, hs1⟩
  have heqf : xi =ᶠ[nhds s] P := by
    filter_upwards [hnhds] with z hz
    exact xi_eq_completed hz.1 hz.2
  have hval_eq : xi s = P s := xi_eq_completed hs0 hs1
  -- logDeriv only sees the germ.
  have hlog_eq : logDeriv xi s = logDeriv P s := by
    rw [logDeriv_apply, logDeriv_apply, heqf.deriv_eq, hval_eq]
  -- product rule on the germ
  have hpolyne : (fun z : ℂ => z * (z - 1) / 2) s ≠ 0 := by
    show s * (s - 1) / 2 ≠ 0
    exact div_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1)) two_ne_zero
  have hpolydiff : DifferentiableAt ℂ (fun z : ℂ => z * (z - 1) / 2) s := by fun_prop
  have hP_split : logDeriv P s
      = logDeriv (fun z : ℂ => z * (z - 1) / 2) s + logDeriv completedRiemannZeta s :=
    logDeriv_mul s hpolyne hΛ hpolydiff (differentiableAt_completedZeta hs0 hs1)
  -- the polynomial log-derivative is the two pole terms
  have hpoly : logDeriv (fun z : ℂ => z * (z - 1) / 2) s = 1 / s + 1 / (s - 1) := by
    rw [logDeriv_apply]
    have hd : HasDerivAt (fun z : ℂ => z * (z - 1) / 2) ((2 * s - 1) / 2) s := by
      have h1 : HasDerivAt (fun z : ℂ => z * (z - 1)) (1 * (s - 1) + s * 1) s :=
        (hasDerivAt_id s).mul ((hasDerivAt_id s).sub_const 1)
      have h2 := h1.div_const 2
      exact h2.congr_deriv (by ring)
    rw [hd.deriv]
    have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    field_simp
    ring
  rw [hlog_eq, hP_split, hpoly]

/-- **Pole-term values (residues) → 2M₀².** The two pole terms `1/s` and `1/(s-1)`
sit at `s = 0, 1`; the window's Mellin root there is the pole moment `M₀`, and the
squared (zero-side) form of the two poles is exactly the `2M₀²` of `weilForm`. -/
theorem pole_terms_value (x : ℝ) (g : ℝ → ℝ) (hg : IsWindow x g) :
    mellinWindow g 0 = (poleMoment g : ℂ)
    ∧ mellinWindow g 1 = (poleMoment g : ℂ)
    ∧ (mellinWindow g 0) ^ 2 + (mellinWindow g 1) ^ 2 = 2 * (poleMoment g : ℂ) ^ 2 := by
  obtain ⟨h0, h1⟩ := mellinWindow_pole x g hg
  exact ⟨h0, h1, by rw [h0, h1]; ring⟩

/-- **The half-line decomposition of the pole moment.** For an even window, `M₀`
splits into the two `e^{±w/2}` half-line integrals — exactly the closed forms the
two pole line-integrals reduce to (the `1/s` twin gives `∫₀^∞ g e^{-w/2}`, the
`1/(s-1)` twin gives `∫₀^∞ g e^{+w/2}`), and their sum is `M₀`. -/
theorem poleMoment_halfline (x : ℝ) (_hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) :
    poleMoment g
      = (∫ w in Set.Ioi (0:ℝ), g w * Real.exp (-w / 2))
        + (∫ w in Set.Ioi (0:ℝ), g w * Real.exp (w / 2)) := by
  have hcont : Continuous g := hg.smooth.continuous
  have hgcs : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact
      (K := Set.Icc (-(Real.log x / 2)) (Real.log x / 2)) isCompact_Icc
    intro w hw
    rw [Set.mem_Icc]
    exact abs_le.mp (not_lt.mp fun h => (Function.mem_support.mp hw) (hg.support w h))
  have hfcont : Continuous (fun w : ℝ => g w * Real.exp (-w / 2)) :=
    hcont.mul (Real.continuous_exp.comp (by fun_prop))
  have hfcs : HasCompactSupport (fun w : ℝ => g w * Real.exp (-w / 2)) := hgcs.mul_right
  have hfint : Integrable (fun w : ℝ => g w * Real.exp (-w / 2)) :=
    hfcont.integrable_of_hasCompactSupport hfcs
  have hsplit := intervalIntegral.integral_Iic_add_Ioi (b := (0:ℝ))
    (hfint.integrableOn) (hfint.integrableOn)
  have hpm : poleMoment g = ∫ w, g w * Real.exp (-w / 2) := by unfold poleMoment; rfl
  have hrefl : (∫ w in Set.Iic (0:ℝ), g w * Real.exp (-w / 2))
      = ∫ w in Set.Ioi (0:ℝ), g w * Real.exp (w / 2) := by
    have h := integral_comp_neg_Iic (0:ℝ) (fun y : ℝ => g y * Real.exp (y / 2))
    simp only [neg_zero] at h
    rw [← h]
    apply setIntegral_congr_fun measurableSet_Iic
    intro w _
    simp only
    rw [hg.even w]
  rw [hpm, ← hsplit, hrefl, add_comm]

/-- **(D1) the `1/s` integral representation on the line** `Re s = σ > 0`:
`1/(σ+iτ) = ∫₀^∞ e^{-(σ+iτ)u} du`. -/
theorem inv_s_integral_rep (σ τ : ℝ) (hσ : 0 < σ) :
    (∫ u in Set.Ioi (0:ℝ),
        Complex.exp (-((σ:ℂ) + (τ:ℂ) * Complex.I) * (u:ℂ)))
      = (1 : ℂ) / ((σ:ℂ) + (τ:ℂ) * Complex.I) := by
  have hare : (-((σ:ℂ) + (τ:ℂ) * Complex.I)).re < 0 := by
    rw [Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    simpa using hσ
  have h := integral_exp_mul_complex_Ioi hare (0:ℝ)
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h
  rw [h, neg_div_neg_eq]

/-- **(D2) the inner τ-integral, per u**: `∫_τ M_g(σ+iτ) e^{-(σ+iτ)u} dτ = 2π·g(u)·e^{-u/2}`.
The `e^{-σu}` factors out and the remaining kernel is exactly the Mellin inversion. -/
theorem inner_tau_integral (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) (σ u : ℝ) :
    (∫ τ : ℝ, mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)
        * Complex.exp (-((σ:ℂ) + (τ:ℂ) * Complex.I) * (u:ℂ)))
      = ((2 * Real.pi : ℝ) : ℂ) * (g u : ℂ) * Complex.exp (-(u:ℂ) / 2) := by
  have hπ : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  -- factor the u-part: exp(-(σ+iτ)u) = exp(-σu) · exp(-iτu)
  have hpt : ∀ τ : ℝ,
      mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I) * Complex.exp (-((σ:ℂ) + (τ:ℂ) * Complex.I) * (u:ℂ))
        = Complex.exp (-(σ:ℂ) * (u:ℂ)) *
            (mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)
              * Complex.exp (-(τ:ℂ) * (u:ℂ) * Complex.I)) := by
    intro τ
    rw [show -((σ:ℂ) + (τ:ℂ) * Complex.I) * (u:ℂ)
          = (-(σ:ℂ) * (u:ℂ)) + (-(τ:ℂ) * (u:ℂ) * Complex.I) from by ring, Complex.exp_add]
    ring
  simp_rw [hpt]
  rw [MeasureTheory.integral_const_mul]
  -- the remaining τ-integral is 2π · g(u) · e^{(σ-1/2)u} by Mellin inversion
  have hinv := mellinWindow_inversion x hx g hg σ u
  have hπc : (2 * (Real.pi : ℂ)) ≠ 0 := by
    have hpne : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hπ
    simp [hpne]
  have hint : (∫ τ : ℝ, mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)
        * Complex.exp (-(τ:ℂ) * (u:ℂ) * Complex.I))
      = ((2 * Real.pi : ℝ) : ℂ) * ((g u : ℂ) * (Real.exp ((σ - 1/2) * u) : ℂ)) := by
    rw [← hinv]
    push_cast
    rw [← mul_assoc, mul_one_div, div_self hπc, one_mul]
  rw [hint, Complex.ofReal_exp]
  rw [show Complex.exp (-(σ:ℂ) * (u:ℂ)) * (((2 * Real.pi : ℝ) : ℂ) *
      ((g u : ℂ) * Complex.exp (((σ - 1/2) * u : ℝ) : ℂ)))
      = ((2 * Real.pi : ℝ) : ℂ) * (g u : ℂ) *
          (Complex.exp (-(σ:ℂ) * (u:ℂ)) * Complex.exp (((σ - 1/2) * u : ℝ) : ℂ)) from by ring]
  rw [← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- **(D3) THE BRICK — the `1/s` pole line-integral.** For `σ > 0`,
`∫_τ M_g((σ)+iτ)·(1/((σ)+iτ)) dτ = 2π · ∫₀^∞ g(w) e^{-w/2} dw`.
Route: `1/s = ∫₀^∞ e^{-su}` (D1) → Fubini (product-integrable domination
`‖M_g‖·e^{-σu} ≤ (C/(1+τ²))·e^{-σu}`) → inner τ-integral (D2). -/
theorem pole_lineIntegral_pos (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g)
    (σ : ℝ) (hσ : 0 < σ) :
    (∫ τ : ℝ, mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)
        * (1 / ((σ:ℂ) + (τ:ℂ) * Complex.I)))
      = ((2 * Real.pi : ℝ) : ℂ)
          * ((∫ w in Set.Ioi (0:ℝ), g w * Real.exp (-w / 2) : ℝ) : ℂ) := by
  classical
  have hcont : Continuous g := hg.smooth.continuous
  have hgcs : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact
      (K := Set.Icc (-(Real.log x / 2)) (Real.log x / 2)) isCompact_Icc
    intro w hw
    rw [Set.mem_Icc]
    exact abs_le.mp (not_lt.mp fun h => (Function.mem_support.mp hw) (hg.support w h))
  -- (i) vertical-section continuity of the Mellin root (τ-uniform bound `|g|·e^{(σ-½)w}`)
  have hbound_int : Integrable (fun w : ℝ => ‖g w‖ * Real.exp ((σ - 1 / 2) * w)) :=
    (hcont.norm.mul (Real.continuous_exp.comp (by fun_prop))).integrable_of_hasCompactSupport
      (hgcs.norm.mul_right)
  have hMcont : Continuous (fun τ : ℝ => mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)) := by
    have hEq : (fun τ : ℝ => mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I))
        = fun τ : ℝ => ∫ w, (g w : ℂ) *
            Complex.exp (((σ:ℂ) + (τ:ℂ) * Complex.I - 1 / 2) * (w:ℂ)) := by
      funext τ; rfl
    rw [hEq]
    apply MeasureTheory.continuous_of_dominated
      (bound := fun w => ‖g w‖ * Real.exp ((σ - 1 / 2) * w))
    · intro τ
      exact ((Complex.continuous_ofReal.comp hcont).mul (Complex.continuous_exp.comp
        (by fun_prop))).aestronglyMeasurable
    · intro τ
      filter_upwards with w
      rw [norm_mul, Complex.norm_real, Complex.norm_exp]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply le_of_eq
      congr 1
      simp [Complex.mul_re, Complex.sub_re, Complex.add_re, Complex.mul_im, Complex.sub_im,
        Complex.add_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    · exact hbound_int
    · filter_upwards with w
      exact (Complex.continuous_ofReal.comp continuous_const).mul (Complex.continuous_exp.comp
        (by fun_prop))
  -- (ii) product-integrable domination for Fubini
  obtain ⟨C, hC⟩ := mellinWindow_decay x hx g hg σ
  have hInt : Integrable (Function.uncurry (fun (τ u : ℝ) =>
        mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)
          * Complex.exp (-((σ:ℂ) + (τ:ℂ) * Complex.I) * (u:ℂ))))
      (MeasureTheory.volume.prod (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ)))) := by
    have hφ : Integrable (fun τ : ℝ => C * (1 + τ ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.const_mul C
    have hψ : Integrable (fun u : ℝ => Real.exp (-σ * u))
        (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) := exp_neg_integrableOn_Ioi 0 hσ
    have hG := hφ.mul_prod hψ
    apply hG.mono'
    · apply Continuous.aestronglyMeasurable
      apply Continuous.mul
      · exact hMcont.comp continuous_fst
      · exact Complex.continuous_exp.comp (by fun_prop)
    · apply ae_of_all
      rintro ⟨τ, u⟩
      simp only [Function.uncurry]
      rw [norm_mul]
      have h1 : ‖mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)‖ ≤ C * (1 + τ ^ 2)⁻¹ := by
        have := hC τ; rwa [div_eq_mul_inv] at this
      have h2 : ‖Complex.exp (-((σ:ℂ) + (τ:ℂ) * Complex.I) * (u:ℂ))‖ = Real.exp (-σ * u) := by
        rw [Complex.norm_exp]
        congr 1
        simp [Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.mul_im, Complex.neg_im,
          Complex.add_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      rw [h2]
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  -- (iii) assemble: rep → pull-in → swap → inner → scale
  simp_rw [show ∀ τ : ℝ, (1 : ℂ) / ((σ:ℂ) + (τ:ℂ) * Complex.I)
      = ∫ u in Set.Ioi (0:ℝ), Complex.exp (-((σ:ℂ) + (τ:ℂ) * Complex.I) * (u:ℂ))
      from fun τ => (inv_s_integral_rep σ τ hσ).symm,
    ← MeasureTheory.integral_const_mul]
  rw [MeasureTheory.integral_integral_swap hInt]
  simp_rw [inner_tau_integral x hx g hg σ]
  have hpt : ∀ u : ℝ, ((2 * Real.pi : ℝ) : ℂ) * (g u : ℂ) * Complex.exp (-(u:ℂ) / 2)
      = ((2 * Real.pi : ℝ) : ℂ) * (((g u * Real.exp (-u / 2) : ℝ)) : ℂ) := by
    intro u
    rw [Complex.ofReal_mul (g u) (Real.exp (-u / 2)), Complex.ofReal_exp,
      show (((-u / 2 : ℝ)) : ℂ) = -(u:ℂ) / 2 from by push_cast; ring]
    ring
  simp_rw [hpt]
  rw [MeasureTheory.integral_const_mul, integral_complex_ofReal]

/-! ## The `(s-1)` twin (needs `σ > 1`): gives the `e^{+w/2}` half-line -/

/-- **(D1') the `1/(s-1)` integral representation on the line** `Re s = σ > 1`. -/
theorem inv_s1_integral_rep (σ τ : ℝ) (hσ : 1 < σ) :
    (∫ u in Set.Ioi (0:ℝ),
        Complex.exp (-(((σ:ℂ) + (τ:ℂ) * Complex.I) - 1) * (u:ℂ)))
      = (1 : ℂ) / (((σ:ℂ) + (τ:ℂ) * Complex.I) - 1) := by
  have hare : (-(((σ:ℂ) + (τ:ℂ) * Complex.I) - 1)).re < 0 := by
    simp only [Complex.neg_re, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re]
    linarith
  have h := integral_exp_mul_complex_Ioi hare (0:ℝ)
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h
  rw [h, neg_div_neg_eq]

/-- **(D2') the twin inner τ-integral** reduces to (D2): the extra `e^{u}` factors
out, so `∫_τ M_g(σ+iτ) e^{-((σ-1)+iτ)u} dτ = 2π·g(u)·e^{+u/2}`. -/
theorem inner_tau_integral_twin (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) (σ u : ℝ) :
    (∫ τ : ℝ, mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)
        * Complex.exp (-(((σ:ℂ) + (τ:ℂ) * Complex.I) - 1) * (u:ℂ)))
      = ((2 * Real.pi : ℝ) : ℂ) * (g u : ℂ) * Complex.exp ((u:ℂ) / 2) := by
  have hpt : ∀ τ : ℝ, mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)
        * Complex.exp (-(((σ:ℂ) + (τ:ℂ) * Complex.I) - 1) * (u:ℂ))
      = Complex.exp (u:ℂ) * (mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)
          * Complex.exp (-((σ:ℂ) + (τ:ℂ) * Complex.I) * (u:ℂ))) := by
    intro τ
    rw [show -(((σ:ℂ) + (τ:ℂ) * Complex.I) - 1) * (u:ℂ)
          = (u:ℂ) + (-((σ:ℂ) + (τ:ℂ) * Complex.I) * (u:ℂ)) from by ring, Complex.exp_add]
    ring
  simp_rw [hpt]
  rw [MeasureTheory.integral_const_mul, inner_tau_integral x hx g hg σ]
  rw [show Complex.exp (u:ℂ) * (((2 * Real.pi : ℝ) : ℂ) * (g u : ℂ) * Complex.exp (-(u:ℂ) / 2))
      = ((2 * Real.pi : ℝ) : ℂ) * (g u : ℂ) * (Complex.exp (u:ℂ) * Complex.exp (-(u:ℂ) / 2))
      from by ring, ← Complex.exp_add]
  congr 2
  ring

/-- **(D3') THE TWIN — the `1/(s-1)` pole line-integral.** For `σ > 1`,
`∫_τ M_g((σ)+iτ)·(1/((σ)+iτ-1)) dτ = 2π · ∫₀^∞ g(w) e^{+w/2} dw`. -/
theorem pole_lineIntegral_twin (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g)
    (σ : ℝ) (hσ : 1 < σ) :
    (∫ τ : ℝ, mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)
        * (1 / (((σ:ℂ) + (τ:ℂ) * Complex.I) - 1)))
      = ((2 * Real.pi : ℝ) : ℂ)
          * ((∫ w in Set.Ioi (0:ℝ), g w * Real.exp (w / 2) : ℝ) : ℂ) := by
  classical
  have hcont : Continuous g := hg.smooth.continuous
  have hgcs : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact
      (K := Set.Icc (-(Real.log x / 2)) (Real.log x / 2)) isCompact_Icc
    intro w hw
    rw [Set.mem_Icc]
    exact abs_le.mp (not_lt.mp fun h => (Function.mem_support.mp hw) (hg.support w h))
  have hbound_int : Integrable (fun w : ℝ => ‖g w‖ * Real.exp ((σ - 1 / 2) * w)) :=
    (hcont.norm.mul (Real.continuous_exp.comp (by fun_prop))).integrable_of_hasCompactSupport
      (hgcs.norm.mul_right)
  have hMcont : Continuous (fun τ : ℝ => mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)) := by
    have hEq : (fun τ : ℝ => mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I))
        = fun τ : ℝ => ∫ w, (g w : ℂ) *
            Complex.exp (((σ:ℂ) + (τ:ℂ) * Complex.I - 1 / 2) * (w:ℂ)) := by
      funext τ; rfl
    rw [hEq]
    apply MeasureTheory.continuous_of_dominated
      (bound := fun w => ‖g w‖ * Real.exp ((σ - 1 / 2) * w))
    · intro τ
      exact ((Complex.continuous_ofReal.comp hcont).mul (Complex.continuous_exp.comp
        (by fun_prop))).aestronglyMeasurable
    · intro τ
      filter_upwards with w
      rw [norm_mul, Complex.norm_real, Complex.norm_exp]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply le_of_eq
      congr 1
      simp [Complex.mul_re, Complex.sub_re, Complex.add_re, Complex.mul_im, Complex.sub_im,
        Complex.add_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    · exact hbound_int
    · filter_upwards with w
      exact (Complex.continuous_ofReal.comp continuous_const).mul (Complex.continuous_exp.comp
        (by fun_prop))
  obtain ⟨C, hC⟩ := mellinWindow_decay x hx g hg σ
  have hInt : Integrable (Function.uncurry (fun (τ u : ℝ) =>
        mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)
          * Complex.exp (-(((σ:ℂ) + (τ:ℂ) * Complex.I) - 1) * (u:ℂ))))
      (MeasureTheory.volume.prod (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ)))) := by
    have hφ : Integrable (fun τ : ℝ => C * (1 + τ ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.const_mul C
    have hψ : Integrable (fun u : ℝ => Real.exp (-(σ - 1) * u))
        (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) :=
      exp_neg_integrableOn_Ioi 0 (by linarith)
    have hG := hφ.mul_prod hψ
    apply hG.mono'
    · apply Continuous.aestronglyMeasurable
      apply Continuous.mul
      · exact hMcont.comp continuous_fst
      · exact Complex.continuous_exp.comp (by fun_prop)
    · apply ae_of_all
      rintro ⟨τ, u⟩
      simp only [Function.uncurry]
      rw [norm_mul]
      have h1 : ‖mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)‖ ≤ C * (1 + τ ^ 2)⁻¹ := by
        have := hC τ; rwa [div_eq_mul_inv] at this
      have h2 : ‖Complex.exp (-(((σ:ℂ) + (τ:ℂ) * Complex.I) - 1) * (u:ℂ))‖
          = Real.exp (-(σ - 1) * u) := by
        rw [Complex.norm_exp]
        congr 1
        simp [Complex.mul_re, Complex.sub_re, Complex.add_re, Complex.mul_im,
          Complex.sub_im, Complex.add_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
      rw [h2]
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  simp_rw [show ∀ τ : ℝ, (1 : ℂ) / (((σ:ℂ) + (τ:ℂ) * Complex.I) - 1)
      = ∫ u in Set.Ioi (0:ℝ), Complex.exp (-(((σ:ℂ) + (τ:ℂ) * Complex.I) - 1) * (u:ℂ))
      from fun τ => (inv_s1_integral_rep σ τ hσ).symm,
    ← MeasureTheory.integral_const_mul]
  rw [MeasureTheory.integral_integral_swap hInt]
  simp_rw [inner_tau_integral_twin x hx g hg σ]
  have hpt : ∀ u : ℝ, ((2 * Real.pi : ℝ) : ℂ) * (g u : ℂ) * Complex.exp ((u:ℂ) / 2)
      = ((2 * Real.pi : ℝ) : ℂ) * (((g u * Real.exp (u / 2) : ℝ)) : ℂ) := by
    intro u
    rw [Complex.ofReal_mul (g u) (Real.exp (u / 2)), Complex.ofReal_exp,
      show (((u / 2 : ℝ)) : ℂ) = (u:ℂ) / 2 from by push_cast; ring]
    ring
  simp_rw [hpt]
  rw [MeasureTheory.integral_const_mul, integral_complex_ofReal]

/-- **The two pole line-integrals sum to `2π·M₀`** — the honest decomposition:
`(1/s)`-twin + `(s-1)`-twin `= 2π·(∫₀^∞ g e^{-w/2} + ∫₀^∞ g e^{+w/2}) = 2π·M₀`,
by (D3) + (D3') + the half-line split (C). Requires `σ > 1`. -/
theorem pole_lineIntegrals_sum (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g)
    (σ : ℝ) (hσ : 1 < σ) :
    (∫ τ : ℝ, mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)
        * (1 / ((σ:ℂ) + (τ:ℂ) * Complex.I)))
      + (∫ τ : ℝ, mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)
          * (1 / (((σ:ℂ) + (τ:ℂ) * Complex.I) - 1)))
      = ((2 * Real.pi : ℝ) : ℂ) * (poleMoment g : ℂ) := by
  rw [pole_lineIntegral_pos x hx g hg σ (by linarith),
      pole_lineIntegral_twin x hx g hg σ hσ,
      poleMoment_halfline x hx g hg]
  push_cast
  ring

/-- **The `hΛ` discharge.** `completedRiemannZeta` has no zero on `Re s > 1`.
`riemannZeta s = completedRiemannZeta s / Gammaℝ s` (`riemannZeta_def_of_ne_zero`),
so a zero of the completed zeta would force `riemannZeta s = 0`, contradicting
`riemannZeta_ne_zero_of_one_lt_re`. This discharges the `hΛ` hypothesis of
`logDeriv_xi_split` on the line `Re s = 1 + ε`. -/
theorem completedRiemannZeta_ne_zero_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    completedRiemannZeta s ≠ 0 := by
  intro h
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp only [Complex.zero_re] at hs
    norm_num at hs
  have hz := riemannZeta_def_of_ne_zero hs0
  rw [h, zero_div] at hz
  exact riemannZeta_ne_zero_of_one_lt_re hs hz

end RiemannHypothesis.PoleTerms

#print axioms RiemannHypothesis.PoleTerms.logDeriv_xi_split
#print axioms RiemannHypothesis.PoleTerms.pole_lineIntegral_pos
#print axioms RiemannHypothesis.PoleTerms.pole_lineIntegral_twin
#print axioms RiemannHypothesis.PoleTerms.pole_lineIntegrals_sum
#print axioms RiemannHypothesis.PoleTerms.completedRiemannZeta_ne_zero_of_one_lt_re
