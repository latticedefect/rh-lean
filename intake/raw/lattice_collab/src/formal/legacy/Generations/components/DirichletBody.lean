import Mathlib

open Real intervalIntegral Filter Topology

namespace Generations

/-- Upper comparison on `[x, y] ⊂ (0, ∞)`. -/
lemma dir_upper {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    ∫ t in x..y, sinc t ≤ (cos x + 1) / x - (cos y + 1) / y := by
  have hpos : ∀ t ∈ Set.uIcc x y, 0 < t := by
    intro t ht; rw [Set.uIcc_of_le hxy] at ht; exact lt_of_lt_of_le hx ht.1
  have hderiv : ∀ t ∈ Set.uIcc x y, HasDerivAt (fun t => -(cos t + 1) / t)
      (sin t / t + (cos t + 1) / t ^ 2) t := by
    intro t ht
    have h0 := (hpos t ht).ne'
    have := (((hasDerivAt_cos t).add_const 1).neg).div (hasDerivAt_id t) h0
    convert this using 1
    simp only [id, Pi.neg_apply]
    field_simp
    ring
  have hcont : ContinuousOn (fun t => sin t / t + (cos t + 1) / t ^ 2) (Set.uIcc x y) := by
    apply ContinuousOn.add
    · exact continuous_sin.continuousOn.div continuousOn_id (fun t ht => (hpos t ht).ne')
    · exact (continuous_cos.continuousOn.add continuousOn_const).div (continuousOn_id.pow 2)
        (fun t ht => pow_ne_zero 2 (hpos t ht).ne')
  have hint := hcont.intervalIntegrable (μ := MeasureTheory.volume)
  have hftc := integral_eq_sub_of_hasDerivAt hderiv hint
  have hle : ∫ t in x..y, sinc t ≤ ∫ t in x..y, (sin t / t + (cos t + 1) / t ^ 2) := by
    apply intervalIntegral.integral_mono_on hxy (sinc_ii x y) hint
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hx ht.1
    rw [sinc_of_ne_zero ht0.ne']
    have : 0 ≤ (cos t + 1) / t ^ 2 := div_nonneg (by linarith [neg_one_le_cos t]) (by positivity)
    linarith
  rw [hftc] at hle
  have : -(cos y + 1) / y - -(cos x + 1) / x = (cos x + 1) / x - (cos y + 1) / y := by ring
  linarith

/-- Lower comparison on `[x, y] ⊂ (0, ∞)`. -/
lemma dir_lower {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (1 - cos y) / y - (1 - cos x) / x ≤ ∫ t in x..y, sinc t := by
  have hpos : ∀ t ∈ Set.uIcc x y, 0 < t := by
    intro t ht; rw [Set.uIcc_of_le hxy] at ht; exact lt_of_lt_of_le hx ht.1
  have hderiv : ∀ t ∈ Set.uIcc x y, HasDerivAt (fun t => (1 - cos t) / t)
      (sin t / t - (1 - cos t) / t ^ 2) t := by
    intro t ht
    have h0 := (hpos t ht).ne'
    have := ((hasDerivAt_cos t).const_sub 1).div (hasDerivAt_id t) h0
    convert this using 1
    simp only [id]
    field_simp
  have hcont : ContinuousOn (fun t => sin t / t - (1 - cos t) / t ^ 2) (Set.uIcc x y) := by
    apply ContinuousOn.sub
    · exact continuous_sin.continuousOn.div continuousOn_id (fun t ht => (hpos t ht).ne')
    · exact (continuousOn_const.sub continuous_cos.continuousOn).div (continuousOn_id.pow 2)
        (fun t ht => pow_ne_zero 2 (hpos t ht).ne')
  have hint := hcont.intervalIntegrable (μ := MeasureTheory.volume)
  have hftc := integral_eq_sub_of_hasDerivAt hderiv hint
  have hle : ∫ t in x..y, (sin t / t - (1 - cos t) / t ^ 2) ≤ ∫ t in x..y, sinc t := by
    apply intervalIntegral.integral_mono_on hxy hint (sinc_ii x y)
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hx ht.1
    rw [sinc_of_ne_zero ht0.ne']
    have : 0 ≤ (1 - cos t) / t ^ 2 := div_nonneg (by linarith [cos_le_one t]) (by positivity)
    linarith
  rw [hftc] at hle
  exact hle

theorem Si_tail {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : |Si y - Si x| ≤ 2 / x := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  rw [Si_sub, abs_le]
  have hu := dir_upper hx hxy
  have hl := dir_lower hx hxy
  have h1 : (cos x + 1) / x ≤ 2 / x := by gcongr; linarith [cos_le_one x]
  have h2 : 0 ≤ (cos y + 1) / y := div_nonneg (by linarith [neg_one_le_cos y]) hy.le
  have h3 : (1 - cos x) / x ≤ 2 / x := by gcongr; linarith [neg_one_le_cos x]
  have h4 : 0 ≤ (1 - cos y) / y := div_nonneg (by linarith [cos_le_one y]) hy.le
  constructor <;> linarith

/-- The Dirichlet kernel identity. -/
lemma dir_kernel (s : ℝ) (N : ℕ) :
    2 * sin (s / 2) * (1 / 2 + ∑ k ∈ Finset.range N, cos ((k + 1) * s)) =
      sin ((N + 1 / 2) * s) := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, Nat.cast_zero, zero_add]
    rw [show (1 / 2 : ℝ) * s = s / 2 by ring]; ring
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have h1 : sin (((N : ℝ) + 1 + 1 / 2) * s) =
        sin ((N + 1) * s) * cos (s / 2) + cos ((N + 1) * s) * sin (s / 2) := by
      rw [← sin_add]; ring_nf
    have h2 : sin (((N : ℝ) + 1 / 2) * s) =
        sin ((N + 1) * s) * cos (s / 2) - cos ((N + 1) * s) * sin (s / 2) := by
      rw [← sin_sub]; ring_nf
    push_cast
    linear_combination ih - h1 + h2

lemma dir_cos_ii (k : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun s => cos ((k + 1) * s)) MeasureTheory.volume a b :=
  (continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _

lemma dir_kernel_integral (N : ℕ) :
    ∫ s in (0 : ℝ)..π, (1 / 2 + ∑ k ∈ Finset.range N, cos ((k + 1) * s)) = π / 2 := by
  have hsum : IntervalIntegrable (fun s => ∑ k ∈ Finset.range N, cos ((k + 1) * s))
      MeasureTheory.volume 0 π :=
    (continuous_finset_sum _ fun k _ =>
      continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _) hsum,
    intervalIntegral.integral_finset_sum (fun k _ => dir_cos_ii k 0 π)]
  have : ∀ k ∈ Finset.range N, ∫ s in (0 : ℝ)..π, cos ((k + 1) * s) = 0 := by
    intro k _
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    rw [intervalIntegral.integral_comp_mul_left cos hk, integral_cos]
    have : sin (((k : ℝ) + 1) * π) = 0 := by exact_mod_cast sin_nat_mul_pi (k + 1)
    simp [this]
  rw [Finset.sum_eq_zero this]
  simp
  ring

/-- The smooth correction `1/s - 1/(2 sin(s/2))`. -/
noncomputable def dir_g (s : ℝ) : ℝ := 1 / s - 1 / (2 * sin (s / 2))

lemma dir_g_measurable : Measurable dir_g := by
  unfold dir_g; fun_prop

lemma dir_key {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ π / 2) : u - sin u ≤ 2 * u * sin u := by
  have hsin : 2 / π * u ≤ sin u := mul_le_sin hu0.le hu1
  have hhalf : u / 2 ≤ sin u := by
    refine le_trans ?_ hsin
    rw [div_mul_eq_mul_div, le_div_iff₀ pi_pos]
    nlinarith [pi_le_four]
  have h2 : u ^ 2 ≤ 2 * u * sin u := by nlinarith
  rcases le_or_gt u 1 with h1 | h1
  · have := sin_gt_sub_cube hu0 h1
    have : u ^ 3 ≤ u ^ 2 := by nlinarith
    nlinarith
  · nlinarith

lemma dir_g_bound {s : ℝ} (hs : 0 < s) (hs' : s ≤ π) : |dir_g s| ≤ 1 := by
  have hu0 : 0 < s / 2 := by positivity
  have hsinpos : 0 < sin (s / 2) := sin_pos_of_pos_of_lt_pi hu0 (by linarith [pi_pos])
  have hk := dir_key hu0 (by linarith)
  have hsle := sin_le hu0.le
  have hg : dir_g s = -((s / 2 - sin (s / 2)) / (s * sin (s / 2))) := by
    unfold dir_g; field_simp; ring
  rw [hg, abs_neg, abs_of_nonneg (div_nonneg (by linarith) (by positivity)),
    div_le_one (by positivity)]
  nlinarith

lemma dir_integrableOn (c : ℝ) :
    MeasureTheory.IntegrableOn (fun s => sin (c * s) * dir_g s) (Set.Ioc 0 π) := by
  apply MeasureTheory.Measure.integrableOn_of_bounded (M := 1) measure_Ioc_lt_top.ne
  · exact ((continuous_sin.comp (continuous_const.mul continuous_id)).measurable.mul
      dir_g_measurable).aestronglyMeasurable
  · rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall (fun s hs => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := dir_g_bound hs.1 hs.2
    have h2 := abs_sin_le_one (c * s)
    nlinarith [abs_nonneg (sin (c * s)), abs_nonneg (dir_g s)]

lemma dir_Si_eq (N : ℕ) :
    Si ((N + 1 / 2) * π) = π / 2 + ∫ s in (0 : ℝ)..π, sin ((N + 1 / 2) * s) * dir_g s := by
  set M : ℝ := N + 1 / 2 with hM
  have hM0 : 0 < M := by positivity
  have h1 : Si (M * π) = ∫ s in (0 : ℝ)..π, M * sinc (M * s) := by
    unfold Si
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left sinc hM0.ne',
      smul_eq_mul, mul_zero, ← mul_assoc, mul_inv_cancel₀ hM0.ne', one_mul]
  have h2 : ∫ s in (0 : ℝ)..π, M * sinc (M * s) = ∫ s in (0 : ℝ)..π,
      ((1 / 2 + ∑ k ∈ Finset.range N, cos ((k + 1) * s)) + sin (M * s) * dir_g s) := by
    apply intervalIntegral.integral_congr_ae
    refine Eventually.of_forall (fun s hs => ?_)
    rw [Set.uIoc_of_le pi_pos.le] at hs
    have hs0 : 0 < s := hs.1
    have hsin : 0 < sin (s / 2) :=
      sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hs.2, pi_pos])
    have hk := dir_kernel s N
    have hD : (1 / 2 + ∑ k ∈ Finset.range N, cos ((k + 1) * s)) =
        sin (M * s) / (2 * sin (s / 2)) := by
      rw [eq_div_iff (by positivity), hM, ← hk]; ring
    rw [sinc_of_ne_zero (by positivity), dir_g, hD]
    field_simp
    ring
  have hcont : IntervalIntegrable (fun s => 1 / 2 + ∑ k ∈ Finset.range N, cos ((k + 1) * s))
      MeasureTheory.volume 0 π :=
    (continuous_const.add (continuous_finset_sum _ fun k _ =>
      continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  rw [h1, h2, intervalIntegral.integral_add hcont
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le pi_pos.le).mpr (dir_integrableOn M)),
    dir_kernel_integral]

lemma dir_g_integrableOn : MeasureTheory.IntegrableOn dir_g (Set.Ioc 0 π) := by
  apply MeasureTheory.Measure.integrableOn_of_bounded (M := 1) measure_Ioc_lt_top.ne
    dir_g_measurable.aestronglyMeasurable
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
  exact Eventually.of_forall (fun s hs => by rw [Real.norm_eq_abs]; exact dir_g_bound hs.1 hs.2)

/-- Riemann–Lebesgue along `M = N + 1/2`. -/
lemma dir_RL : Tendsto (fun N : ℕ => ∫ s in (0 : ℝ)..π, sin ((N + 1 / 2) * s) * dir_g s)
    atTop (𝓝 0) := by
  set f : ℝ → ℂ := fun v => (((Set.Ioc 0 π).indicator dir_g v : ℝ) : ℂ) with hf
  have hfi : MeasureTheory.Integrable f :=
    (dir_g_integrableOn.integrable_indicator measurableSet_Ioc).ofReal
  have hRL := Real.tendsto_integral_exp_smul_cocompact f
  have hRL' := (Complex.continuous_im.tendsto 0).comp hRL
  have hw : Tendsto (fun N : ℕ => ((N : ℝ) + 1 / 2) / (2 * π)) atTop (cocompact ℝ) := by
    apply Filter.Tendsto.mono_right _ atTop_le_cocompact
    apply Tendsto.atTop_div_const (by positivity)
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h := (hRL'.comp hw).neg
  simp only [Complex.zero_im, neg_zero] at h
  refine h.congr (fun N => ?_)
  set M : ℝ := (N : ℝ) + 1 / 2 with hM
  set w : ℝ := M / (2 * π) with hw_def
  have hint : MeasureTheory.Integrable (fun v : ℝ => Real.fourierChar (-(v * w)) • f v) := by
    refine hfi.norm.mono' ?_ ?_
    · exact ((by fun_prop : Continuous fun v : ℝ =>
        Real.fourierChar (-(v * w))).aestronglyMeasurable).smul hfi.aestronglyMeasurable
    · exact Eventually.of_forall (fun v => le_of_eq (Circle.norm_smul _ _))
  have him := integral_im hint
  simp only [RCLike.im_to_complex] at him
  have hpt : ∀ v : ℝ, (Real.fourierChar (-(v * w)) • f v).im =
      -(Set.Ioc 0 π).indicator (fun s => sin (M * s) * dir_g s) v := by
    intro v
    have hang : 2 * π * -(v * w) = -(M * v) := by rw [hw_def]; field_simp
    rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, Complex.mul_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hang, sin_neg]
    simp only [hf, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    by_cases hv : v ∈ Set.Ioc 0 π
    · rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv, mul_comm M v]; ring
    · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv]; ring
  show -(∫ v, Real.fourierChar (-(v * w)) • f v).im = _
  rw [← him]
  simp_rw [hpt]
  rw [MeasureTheory.integral_neg, neg_neg, MeasureTheory.integral_indicator measurableSet_Ioc,
    intervalIntegral.integral_of_le pi_pos.le]

lemma dir_seq : Tendsto (fun N : ℕ => Si ((N + 1 / 2) * π)) atTop (𝓝 (π / 2)) := by
  have := dir_RL.const_add (π / 2)
  rw [add_zero] at this
  exact this.congr (fun N => (dir_Si_eq N).symm)

theorem Si_sub_pi_div_two {x : ℝ} (hx : 0 < x) : |Si x - π / 2| ≤ 2 / x := by
  have hy : Tendsto (fun N : ℕ => ((N : ℝ) + 1 / 2) * π) atTop atTop :=
    Tendsto.atTop_mul_const pi_pos
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hev : ∀ᶠ N : ℕ in atTop, x ≤ ((N : ℝ) + 1 / 2) * π := hy.eventually_ge_atTop x
  have hlim : Tendsto (fun N : ℕ => 2 / x + |Si ((N + 1 / 2) * π) - π / 2|) atTop
      (𝓝 (2 / x + |π / 2 - π / 2|)) :=
    tendsto_const_nhds.add ((dir_seq.sub_const (π / 2)).abs)
  rw [sub_self, abs_zero, add_zero] at hlim
  refine ge_of_tendsto hlim (hev.mono fun N hN => ?_)
  have h1 := Si_tail hx hN
  rw [abs_sub_comm] at h1
  calc |Si x - π / 2| = |(Si x - Si ((N + 1 / 2) * π)) + (Si ((N + 1 / 2) * π) - π / 2)| := by
        ring_nf
    _ ≤ |Si x - Si ((N + 1 / 2) * π)| + |Si ((N + 1 / 2) * π) - π / 2| := abs_add_le _ _
    _ ≤ 2 / x + |Si ((N + 1 / 2) * π) - π / 2| := by linarith

theorem Si_tendsto : Tendsto Si atTop (𝓝 (π / 2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h2 : Tendsto (fun x : ℝ => 2 / x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero' (Eventually.of_forall fun x => norm_nonneg _) ?_ h2
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [Real.norm_eq_abs]; exact Si_sub_pi_div_two hx

end Generations
