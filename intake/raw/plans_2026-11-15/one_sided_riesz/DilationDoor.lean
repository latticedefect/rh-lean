-- rh-lean's own (2026-11-15; Tom: "keep working on it", "Continue"). The one-sided door for averages of the sharp error
-- over dilations: `dilAvg k w x = ∫₁^w err0(x u) k(u) du` for a continuous weight `k`, `1 < w < 2`. Its Mellin multiplier is
-- `dilMult k w s = ∫₁^w k(u) u^s du` (entire). A one-sided bound on `dilAvg` gives no zero of `ζ` where the multiplier does
-- not vanish (`zeta_ne_zero_of_oneSided_dilAvg`). Smooth-kernel readers of `Λ − 1` are such averages (Abel summation, not
-- in this file). Intake only: not built, not in the DAG.
import DilationAverage
import MertensOneSided

set_option autoImplicit false
noncomputable section

namespace RH.OneSided

open MeasureTheory Set Filter Topology
open RH.Collab.Mellin DesertTargetAudit.V305
open scoped ArithmeticFunction

/-- The sharp error averaged over dilations with weight `k` on `[1, w]`. -/
def dilAvg (k : ℝ → ℝ) (w x : ℝ) : ℝ := ∫ u in (1 : ℝ)..w, err0 (x * u) * k u

/-- The dilation average in the Mellin normalisation. -/
def dilReader (k : ℝ → ℝ) (w x : ℝ) : ℝ := dilAvg k w x * x ^ (-(1 / 2 : ℝ))

/-- The multiplier of the weight: `∫₁^w k(u) u^s du`. -/
def dilMult (k : ℝ → ℝ) (w : ℝ) (s : ℂ) : ℂ := ∫ u in (1 : ℝ)..w, ((k u : ℝ) : ℂ) * (u : ℂ) ^ s

/-! ### The multiplier is entire -/

lemma exists_bound_k (k : ℝ → ℝ) (hk : Continuous k) (w : ℝ) :
    ∃ Kb : ℝ, 0 ≤ Kb ∧ ∀ u ∈ Icc (1 : ℝ) w, |k u| ≤ Kb := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := k) (s := Icc (1 : ℝ) w) hk.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun u hu => (hC u hu).trans (le_max_left _ _)⟩

theorem differentiable_dilMult (k : ℝ → ℝ) (hk : Continuous k) (w : ℝ) (hw1 : 1 < w) :
    Differentiable ℂ (dilMult k w) := by
  obtain ⟨Kb, hKb0, hKb⟩ := exists_bound_k k hk w
  have hw0 : (0 : ℝ) < w := by linarith
  have hfun : dilMult k w = fun s => ∫ u in Ioc (1 : ℝ) w, ((k u : ℝ) : ℂ) * (u : ℂ) ^ s := by
    funext s
    unfold dilMult
    rw [intervalIntegral.integral_of_le hw1.le]
  rw [hfun]
  intro s₀
  set μ : Measure ℝ := volume.restrict (Ioc (1 : ℝ) w) with hμ
  have hfin : IsFiniteMeasure μ := ⟨by rw [hμ, Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  set F : ℂ → ℝ → ℂ := fun s u => ((k u : ℝ) : ℂ) * (u : ℂ) ^ s with hF
  set F' : ℂ → ℝ → ℂ := fun s u => ((k u : ℝ) : ℂ) * ((u : ℂ) ^ s * Complex.log (u : ℂ)) with hF'
  have hkm : Measurable (fun u : ℝ => ((k u : ℝ) : ℂ)) := Complex.measurable_ofReal.comp hk.measurable
  have hmeasF : ∀ s : ℂ, AEStronglyMeasurable (F s) μ := fun s =>
    (hkm.mul (Complex.measurable_ofReal.pow_const s)).aestronglyMeasurable
  have hmeasF' : AEStronglyMeasurable (F' s₀) μ :=
    (hkm.mul ((Complex.measurable_ofReal.pow_const s₀).mul
      (Complex.measurable_log.comp Complex.measurable_ofReal))).aestronglyMeasurable
  have hpow : ∀ (s : ℂ) (u : ℝ), u ∈ Ioc (1 : ℝ) w → s.re ≤ |s₀.re| + 1 →
      ‖(u : ℂ) ^ s‖ ≤ w ^ (|s₀.re| + 1) := by
    intro s u hu hs
    have hu0 : (0 : ℝ) < u := lt_trans one_pos hu.1
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hu0]
    calc u ^ s.re ≤ u ^ (|s₀.re| + 1) := Real.rpow_le_rpow_of_exponent_le hu.1.le hs
      _ ≤ w ^ (|s₀.re| + 1) := Real.rpow_le_rpow hu0.le hu.2 (by positivity)
  have hint0 : Integrable (F s₀) μ := by
    refine Integrable.mono' (integrable_const (Kb * w ^ (|s₀.re| + 1))) (hmeasF s₀) ?_
    rw [hμ]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    simp only [hF]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hKb u ⟨hu.1.le, hu.2⟩) (hpow s₀ u hu (by linarith [le_abs_self s₀.re]))
      (norm_nonneg _) hKb0
  have hbound : ∀ᵐ u ∂μ, ∀ s ∈ Metric.ball s₀ 1,
      ‖F' s u‖ ≤ Kb * (w ^ (|s₀.re| + 1) * Real.log w) := by
    rw [hμ]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    intro s hs
    have hu0 : (0 : ℝ) < u := lt_trans one_pos hu.1
    have hsre : s.re ≤ |s₀.re| + 1 := by
      have hd : ‖s - s₀‖ < 1 := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hs
      have h1 := Complex.abs_re_le_norm (s - s₀)
      rw [Complex.sub_re] at h1
      have h2 := le_abs_self (s.re - s₀.re)
      have h3 := le_abs_self s₀.re
      linarith
    have hlog : ‖Complex.log (u : ℂ)‖ ≤ Real.log w := by
      rw [← Complex.ofReal_log hu0.le, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.log_nonneg hu.1.le)]
      exact Real.log_le_log hu0 hu.2
    simp only [hF']
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hKb u ⟨hu.1.le, hu.2⟩)
      (mul_le_mul (hpow s u hu hsre) hlog (norm_nonneg _) (by positivity))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hKb0
  have hdiff : ∀ᵐ u ∂μ, ∀ s ∈ Metric.ball s₀ 1, HasDerivAt (fun z => F z u) (F' s u) s := by
    rw [hμ]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    intro s _
    have hu' : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lt_trans one_pos hu.1).ne'
    have h := ((hasDerivAt_id s).const_cpow (Or.inl hu')).const_mul ((k u : ℝ) : ℂ)
    simp only [id, mul_one] at h
    exact h
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (F' := F')
    (Metric.ball_mem_nhds s₀ one_pos) (Eventually.of_forall hmeasF) hint0 hmeasF' hbound
    (integrable_const _) hdiff
  exact key.2.differentiableAt

/-! ### Measurability and size of the averaged reader -/

lemma measurable_dilAvg (k : ℝ → ℝ) (hk : Continuous k) (w : ℝ) (hw1 : 1 < w) :
    Measurable (dilAvg k w) := by
  have hfun : dilAvg k w = fun x => ∫ u in Ioc (1 : ℝ) w, err0 (x * u) * k u := by
    funext x
    unfold dilAvg
    rw [intervalIntegral.integral_of_le hw1.le]
  rw [hfun]
  have hm : Measurable (Function.uncurry fun (x u : ℝ) => err0 (x * u) * k u) :=
    (measurable_err0.comp (measurable_fst.mul measurable_snd)).mul (hk.measurable.comp measurable_snd)
  exact (hm.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioc (1 : ℝ) w))).measurable

lemma abs_dilAvg_le (k : ℝ → ℝ) (w : ℝ) (hw1 : 1 < w) (hw2 : w < 2) {Kb : ℝ}
    (hKb : ∀ u ∈ Icc (1 : ℝ) w, |k u| ≤ Kb) (hKb0 : 0 ≤ Kb) {x : ℝ} (hx : 1 ≤ x) :
    |dilAvg k w x| ≤ 4 * Kb * x ^ 2 := by
  unfold dilAvg
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1 : ℝ)) (b := w)
    (f := fun u => err0 (x * u) * k u) (C := 4 * Kb * x ^ 2) (fun u hu => by
      rw [Set.uIoc_of_le hw1.le] at hu
      have hu1 : (1 : ℝ) ≤ u := hu.1.le
      have hxu : (0 : ℝ) ≤ x * u := by positivity
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |err0 (x * u)| ≤ (x * u) ^ 2 := abs_err0_le hxu
      have h2 : (x * u) ^ 2 ≤ 4 * x ^ 2 := by
        have hu2' : u ≤ 2 := by linarith [hu.2]
        have hu4 : u ^ 2 ≤ 4 := by nlinarith
        calc (x * u) ^ 2 = x ^ 2 * u ^ 2 := by ring
          _ ≤ x ^ 2 * 4 := mul_le_mul_of_nonneg_left hu4 (sq_nonneg x)
          _ = 4 * x ^ 2 := by ring
      calc |err0 (x * u)| * |k u| ≤ (4 * x ^ 2) * Kb :=
            mul_le_mul (h1.trans h2) (hKb u ⟨hu1, hu.2⟩) (abs_nonneg _) (by positivity)
        _ = 4 * Kb * x ^ 2 := by ring)
  rw [Real.norm_eq_abs] at h
  have hw : |w - 1| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
  calc |∫ u in (1 : ℝ)..w, err0 (x * u) * k u| ≤ 4 * Kb * x ^ 2 * |w - 1| := h
    _ ≤ 4 * Kb * x ^ 2 * 1 := mul_le_mul_of_nonneg_left hw (by positivity)
    _ = 4 * Kb * x ^ 2 := mul_one _

/-! ### The transform of a dilation average -/

/-- **The transform of a dilation average.** For a continuous weight `k`, `1 < w < 2`, `Re s > 3`:
`s · (transform of dilAvg) = K(s) · s · (transform of err0) + K(s) − K(0)`, `K = dilMult k w`.
Proof path: Fubini over `x > 1`, `1 < u ≤ w`, and `dilate_transform` for each `u`. -/
theorem dilReader_rel (k : ℝ → ℝ) (hk : Continuous k) (w : ℝ) (hw1 : 1 < w) (hw2 : w < 2) {s : ℂ}
    (hs : 3 < s.re) :
    s * tailMellin (dilReader k w) s
      = dilMult k w s * (s * tailMellin (reader 0) s) + (dilMult k w s - dilMult k w 0) := by
  obtain ⟨Kb, hKb0, hKb⟩ := exists_bound_k k hk w
  have hs0 : s ≠ 0 := fun h => by rw [h] at hs; simp at hs; linarith
  have hw0 : (0 : ℝ) < w := by linarith
  set μ : Measure ℝ := volume.restrict (Ioi (1 : ℝ)) with hμ
  set ν : Measure ℝ := volume.restrict (Ioc (1 : ℝ) w) with hν
  have hfinν : IsFiniteMeasure ν := ⟨by rw [hν, Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  set T0 : ℂ := ∫ v in Ioi (1 : ℝ), gfun s v with hT0
  let F : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) ^ (-(s + 1)) * ((err0 (p.1 * p.2) * k p.2 : ℝ) : ℂ)
  have hFm : Measurable F :=
    ((Complex.measurable_ofReal.comp measurable_fst).pow_const _).mul
      (Complex.measurable_ofReal.comp
        ((measurable_err0.comp (measurable_fst.mul measurable_snd)).mul (hk.measurable.comp measurable_snd)))
  have hre : (-(s + 1)).re = -s.re - 1 := by simp; ring
  -- integrability on the product
  have hint : Integrable F (μ.prod ν) := by
    have hG : Integrable (fun p : ℝ × ℝ => p.1 ^ (1 - s.re) * (4 * Kb)) (μ.prod ν) :=
      Integrable.mul_prod (f := fun x : ℝ => x ^ (1 - s.re)) (g := fun _ : ℝ => 4 * Kb)
        (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos) (integrable_const _)
    refine Integrable.mono' hG hFm.aestronglyMeasurable ?_
    rw [hμ, hν, Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioc)] with p hp
    have hp1 : (1 : ℝ) < p.1 := hp.1
    have hp2 : p.2 ∈ Ioc (1 : ℝ) w := hp.2
    have hx0 : (0 : ℝ) < p.1 := lt_trans one_pos hp1
    have hxu : (0 : ℝ) ≤ p.1 * p.2 := mul_nonneg hx0.le (by linarith [hp2.1])
    have h1 : |err0 (p.1 * p.2)| ≤ 4 * p.1 ^ 2 := by
      have hu4 : p.2 ^ 2 ≤ 4 := by nlinarith [hp2.1, hp2.2]
      calc |err0 (p.1 * p.2)| ≤ (p.1 * p.2) ^ 2 := abs_err0_le hxu
        _ = p.1 ^ 2 * p.2 ^ 2 := by ring
        _ ≤ p.1 ^ 2 * 4 := mul_le_mul_of_nonneg_left hu4 (sq_nonneg _)
        _ = 4 * p.1 ^ 2 := by ring
    have hpw : p.1 ^ (1 - s.re) = p.1 ^ (-s.re - 1) * p.1 ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hx0]
      congr 1
      push_cast
      ring
    simp only [F]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.norm_real, Real.norm_eq_abs, abs_mul, hre]
    calc p.1 ^ (-s.re - 1) * (|err0 (p.1 * p.2)| * |k p.2|)
        ≤ p.1 ^ (-s.re - 1) * (4 * p.1 ^ 2 * Kb) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul h1 (hKb p.2 ⟨hp2.1.le, hp2.2⟩) (abs_nonneg _) (by positivity))
            (Real.rpow_pos_of_pos hx0 _).le
      _ = p.1 ^ (1 - s.re) * (4 * Kb) := by rw [hpw]; ring
  -- the inner integral in `u` is the dilation average
  have hinner : ∀ x : ℝ, 1 < x →
      ∫ u, F (x, u) ∂ν = (x : ℂ) ^ (-(s + 1)) * ((dilAvg k w x : ℝ) : ℂ) := by
    intro x _
    simp only [F]
    rw [integral_const_mul, integral_complex_ofReal]
    congr 2
    unfold dilAvg
    rw [intervalIntegral.integral_of_le hw1.le]
  -- the inner integral in `x` is the transform of one dilate
  have houter : ∀ u : ℝ, u ∈ Ioc (1 : ℝ) w →
      ∫ x, F (x, u) ∂μ = ((k u : ℝ) : ℂ) * ((u : ℂ) ^ s * T0 + ((u : ℂ) ^ s - 1) / s) := by
    intro u hu
    have hpt : ∀ x : ℝ, F (x, u) = ((k u : ℝ) : ℂ) * ((x : ℂ) ^ (-(s + 1)) * ((err0 (x * u) : ℝ) : ℂ)) := by
      intro x
      simp only [F]
      push_cast
      ring
    simp only [hpt]
    rw [integral_const_mul]
    congr 1
    exact dilate_transform hu.1 (lt_of_le_of_lt hu.2 hw2) hs
  -- the reader's transform
  have hTM : tailMellin (dilReader k w) s
      = ∫ x, (x : ℂ) ^ (-(s + 1)) * ((dilAvg k w x : ℝ) : ℂ) ∂μ := by
    unfold tailMellin
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    have hx0 : (0 : ℝ) < x := lt_trans one_pos hx
    have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
    simp only [dilReader]
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hx0.le, mul_comm ((dilAvg k w x : ℝ) : ℂ), ← mul_assoc,
      ← Complex.cpow_add _ _ hx']
    congr 2
    push_cast
    ring
  have hL : ∫ x, (x : ℂ) ^ (-(s + 1)) * ((dilAvg k w x : ℝ) : ℂ) ∂μ = ∫ x, (∫ u, F (x, u) ∂ν) ∂μ :=
    setIntegral_congr_fun measurableSet_Ioi (fun x hx => (hinner x hx).symm)
  have hswap : ∫ x, (∫ u, F (x, u) ∂ν) ∂μ = ∫ u, (∫ x, F (x, u) ∂μ) ∂ν :=
    integral_integral_swap (f := fun x u => F (x, u)) hint
  have hR : ∫ u, (∫ x, F (x, u) ∂μ) ∂ν
      = ∫ u, ((k u : ℝ) : ℂ) * ((u : ℂ) ^ s * T0 + ((u : ℂ) ^ s - 1) / s) ∂ν :=
    setIntegral_congr_fun measurableSet_Ioc (fun u hu => houter u hu)
  -- the outer integral in `u`
  have hkm : Measurable (fun u : ℝ => ((k u : ℝ) : ℂ)) := Complex.measurable_ofReal.comp hk.measurable
  have hI1 : Integrable (fun u : ℝ => ((k u : ℝ) : ℂ) * (u : ℂ) ^ s) ν := by
    refine Integrable.mono' (integrable_const (Kb * w ^ s.re))
      (hkm.mul (Complex.measurable_ofReal.pow_const s)).aestronglyMeasurable ?_
    rw [hν]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu0 : (0 : ℝ) < u := lt_trans one_pos hu.1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hu0]
    exact mul_le_mul (hKb u ⟨hu.1.le, hu.2⟩) (Real.rpow_le_rpow hu0.le hu.2 (by linarith))
      (Real.rpow_pos_of_pos hu0 _).le hKb0
  have hI0 : Integrable (fun u : ℝ => ((k u : ℝ) : ℂ)) ν := by
    refine Integrable.mono' (integrable_const Kb) hkm.aestronglyMeasurable ?_
    rw [hν]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hKb u ⟨hu.1.le, hu.2⟩
  have hKs : dilMult k w s = ∫ u, ((k u : ℝ) : ℂ) * (u : ℂ) ^ s ∂ν := by
    unfold dilMult
    rw [intervalIntegral.integral_of_le hw1.le]
  have hK0 : dilMult k w 0 = ∫ u, ((k u : ℝ) : ℂ) ∂ν := by
    unfold dilMult
    rw [intervalIntegral.integral_of_le hw1.le]
    simp only [Complex.cpow_zero, mul_one, hν]
  have hsplit : ∫ u, ((k u : ℝ) : ℂ) * ((u : ℂ) ^ s * T0 + ((u : ℂ) ^ s - 1) / s) ∂ν
      = (T0 + 1 / s) * dilMult k w s - (1 / s) * dilMult k w 0 := by
    have e : ∀ u : ℝ, ((k u : ℝ) : ℂ) * ((u : ℂ) ^ s * T0 + ((u : ℂ) ^ s - 1) / s)
        = (T0 + 1 / s) * (((k u : ℝ) : ℂ) * (u : ℂ) ^ s) - (1 / s) * ((k u : ℝ) : ℂ) := by
      intro u
      field_simp
      ring
    simp only [e]
    rw [integral_sub (hI1.const_mul _) (hI0.const_mul _), integral_const_mul, integral_const_mul, hKs, hK0]
  rw [hTM, hL, hswap, hR, hsplit, tailMellin_reader_zero s]
  field_simp
  ring

/-! ### The door -/

/-- **A one-sided bound on a dilation average gives no zero where its multiplier does not vanish.** For a continuous
weight `k` on `[1, w]`, `1 < w < 2`, one sign `σ` and one exponent `e > 0`: if `σ · dilAvg k w x ≤ C · x^(½ + e)` for all
large `x`, then `ζ(s) ≠ 0` at every `s` with `Re s > ½ + e` and `dilMult k w s ≠ 0`.
Proof path: the one-sided door for smooth-kernel readers of `Λ − 1`, which are averages of the sharp error over dilations;
the form Seth Schultz's V305 takes for a smooth kernel, and the reader of the Weil form's far pairing. -/
theorem zeta_ne_zero_of_oneSided_dilAvg (k : ℝ → ℝ) (hk : Continuous k) (w : ℝ) (hw1 : 1 < w) (hw2 : w < 2)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (e : ℝ) (he : 0 < e)
    (hbound : ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → σ * dilAvg k w x ≤ C * x ^ (1 / 2 + e))
    (s : ℂ) (hs : 1 / 2 + e < s.re) (hK : dilMult k w s ≠ 0) : riemannZeta s ≠ 0 := by
  rcases le_or_gt 1 s.re with h1 | h1
  · exact riemannZeta_ne_zero_of_one_le_re h1
  have hs1 : s ≠ 1 := by
    intro h
    rw [h] at h1
    simp at h1
  obtain ⟨Kb, hKb0, hKb⟩ := exists_bound_k k hk w
  obtain ⟨C, X0, hC⟩ := hbound
  have habsσ : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
  -- size of the reader
  have hsize : ∀ x : ℝ, 1 ≤ x → |dilReader k w x| ≤ 4 * Kb * x ^ (3 / 2 : ℝ) := by
    intro x hx
    have hx0 : 0 < x := by linarith
    unfold dilReader
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
    calc |dilAvg k w x| * x ^ (-(1 / 2 : ℝ)) ≤ (4 * Kb * x ^ 2) * x ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right (abs_dilAvg_le k w hw1 hw2 hKb hKb0 hx)
            (Real.rpow_pos_of_pos hx0 _).le
      _ = 4 * Kb * x ^ (3 / 2 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hx0]
          norm_num
  have hmeas : Measurable (dilReader k w) :=
    (measurable_dilAvg k hk w hw1).mul (measurable_id.pow_const _)
  have hloc : LocallyIntegrableOn (dilReader k w) (Ioi 1) := by
    refine locallyIntegrableOn_of_bound hmeas (fun x => 4 * Kb * (max x 1) ^ (3 / 2 : ℝ)) ?_ ?_
    · intro a b hab
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (le_trans zero_le_one (le_max_right _ _)) (max_le_max hab le_rfl) (by norm_num))
        (by positivity)
    · intro x hx
      rw [max_eq_left hx.le]
      exact hsize x hx.le
  have hinit : IntegrableOn (tailFun (dilReader k w) ((3 : ℝ) : ℂ)) (Ioi 1) := by
    refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) one_pos).const_mul (4 * Kb))
      (aesm_tailFun _ hloc.aestronglyMeasurable _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : (1 : ℝ) < x := hx
    have hx0 : (0 : ℝ) < x := by linarith
    rw [norm_tailFun _ _ hx0, Complex.ofReal_re]
    calc x ^ (-(3 : ℝ) - 1 / 2) * |dilReader k w x|
        ≤ x ^ (-(3 : ℝ) - 1 / 2) * (4 * Kb * x ^ (3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hsize x hx1.le) (Real.rpow_pos_of_pos hx0 _).le
      _ = 4 * Kb * x ^ (-2 : ℝ) := by
          rw [mul_comm (x ^ (-(3 : ℝ) - 1 / 2)), mul_assoc, ← Real.rpow_add hx0]
          norm_num
  -- the bound for every `x > 1`
  set X1 : ℝ := max X0 1 with hX1
  set K : ℝ := 4 * Kb * X1 ^ (3 / 2 : ℝ) with hK'
  have hK0 : 0 ≤ K := by
    have : (0 : ℝ) ≤ X1 := le_trans zero_le_one (le_max_right _ _)
    positivity
  have hone : ∀ x : ℝ, 1 < x → σ * dilReader k w x ≤ max C K * x ^ e := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have hxe : 1 ≤ x ^ e := Real.one_le_rpow hx.le he.le
    rcases le_or_gt X0 x with hX | hX
    · have h1' := hC x hX
      have hp : 0 < x ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hx0 _
      calc σ * dilReader k w x = (σ * dilAvg k w x) * x ^ (-(1 / 2 : ℝ)) := by
            unfold dilReader; ring
        _ ≤ (C * x ^ (1 / 2 + e)) * x ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right h1' hp.le
        _ = C * x ^ e := by
            rw [mul_assoc, ← Real.rpow_add hx0]
            congr 2
            ring
        _ ≤ max C K * x ^ e := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    · have hxX1 : x ≤ X1 := le_trans hX.le (le_max_left _ _)
      calc σ * dilReader k w x ≤ |σ * dilReader k w x| := le_abs_self _
        _ = |dilReader k w x| := by rw [abs_mul, habsσ, one_mul]
        _ ≤ 4 * Kb * x ^ (3 / 2 : ℝ) := hsize x hx.le
        _ ≤ K := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx0.le hxX1 (by norm_num)) (by positivity)
        _ ≤ K * x ^ e := le_mul_of_one_le_right hK0 hxe
        _ ≤ max C K * x ^ e := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
  -- the relation in the door's form
  have hNd : Differentiable ℂ (dilMult k w) := differentiable_dilMult k hk w hw1
  have hEd : Differentiable ℂ
      (fun z => -(dilMult k w z * zetaSing z) + dilMult k w z - dilMult k w 0) :=
    (((hNd.mul differentiable_zetaSing).neg).add hNd).sub (differentiable_const _)
  have hrel : ∀ z : ℂ, (3 : ℝ) < z.re →
      z * zetaReg z * tailMellin (dilReader k w) z
        = -(dilMult k w z * deriv zetaReg z)
          + (-(dilMult k w z * zetaSing z) + dilMult k w z - dilMult k w 0) * zetaReg z := by
    intro z hz
    have hA := dilReader_rel k hk w hw1 hw2 hz
    have hB : z * zetaReg z * tailMellin (reader 0) z = -deriv zetaReg z - zetaSing z * zetaReg z :=
      reader_rel_zero (by linarith)
    linear_combination zetaReg z * hA + dilMult k w z * hB
  have hz := zetaReg_ne_zero_of_oneSided_general (dilReader k w) (fun z => z) (dilMult k w)
    (fun z => -(dilMult k w z * zetaSing z) + dilMult k w z - dilMult k w 0)
    differentiable_id hNd hEd (fun t ht => Complex.ofReal_ne_zero.mpr (by linarith)) hloc 3 hinit hrel
    σ hσ e (max C K) he hone s hs hK
  rw [zetaReg_of_ne hs1] at hz
  exact right_ne_zero_of_mul hz

end RH.OneSided

#print axioms RH.OneSided.differentiable_dilMult
#print axioms RH.OneSided.measurable_dilAvg
#print axioms RH.OneSided.abs_dilAvg_le
#print axioms RH.OneSided.dilReader_rel
#print axioms RH.OneSided.zeta_ne_zero_of_oneSided_dilAvg
