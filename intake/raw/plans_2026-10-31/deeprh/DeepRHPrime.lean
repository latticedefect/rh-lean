import Mathlib


open Complex Filter Topology MeasureTheory Set

namespace ZetaPoleDoor

/-- The correction kernel `k(t) = (1 - 1/t) / log t`. -/
noncomputable def kern (t : ℝ) : ℝ := (1 - t⁻¹) / Real.log t

lemma kern_nonneg {t : ℝ} (ht : 1 < t) : 0 ≤ kern t :=
  div_nonneg (by have : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ ht; linarith) (Real.log_pos ht).le

lemma kern_le_one {t : ℝ} (ht : 1 < t) : kern t ≤ 1 := by
  rw [kern, div_le_one (Real.log_pos ht)]
  exact Real.one_sub_inv_le_log_of_pos (by linarith)

lemma log_mul_kern {t : ℝ} (ht : 1 < t) : Real.log t * kern t = 1 - t⁻¹ := by
  rw [kern]; field_simp [(Real.log_pos ht).ne']

lemma measurable_kern : Measurable kern := by
  unfold kern; fun_prop

lemma norm_kern_le {t : ℝ} (ht : 1 < t) : ‖((kern t : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (kern_nonneg ht)]
  exact kern_le_one ht

lemma norm_cpow_le {t B : ℝ} {x : ℂ} (ht : 1 < t) (htB : t ≤ B) (hx : -1 < x.re) :
    ‖(t : ℂ) ^ (-x)‖ ≤ B := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), Complex.neg_re]
  calc t ^ (-x.re) ≤ t ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le ht.le (by linarith)
    _ = t := Real.rpow_one t
    _ ≤ B := htB

lemma norm_log_le {t B : ℝ} (ht : 1 < t) (htB : t ≤ B) : ‖Complex.log (t : ℂ)‖ ≤ B := by
  rw [← Complex.ofReal_log (by linarith), Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.log_nonneg ht.le)]
  have := Real.log_le_sub_one_of_pos (show 0 < t by linarith)
  linarith


lemma integrableOn_rpow_kern {σ : ℝ} (hσ : 1 < σ) :
    IntegrableOn (fun t => t ^ (-σ) * kern t) (Ioi 1) := by
  refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (a := -σ) (by linarith) one_pos) ?_ ?_
  · exact ((by fun_prop : Measurable fun t : ℝ => t ^ (-σ)).mul measurable_kern).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 1 < t := ht
    have h0 : 0 ≤ t ^ (-σ) := Real.rpow_nonneg (by linarith) _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (kern_nonneg ht'))]
    exact mul_le_of_le_one_right h0 (kern_le_one ht')

noncomputable def Ereal (σ : ℝ) : ℝ := ∫ t in Ioi (1:ℝ), t ^ (-σ) * kern t

lemma hasDerivAt_Ereal {σ : ℝ} (hσ : 1 < σ) : HasDerivAt Ereal (-(1/(σ-1) - 1/σ)) σ := by
  have hε0 : 0 < (σ - 1) / 2 := by linarith
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (1:ℝ)))
    (F := fun x t => t ^ (-x) * kern t) (F' := fun x t => t ^ (-x) * Real.log t * (-1) * kern t)
    (x₀ := σ) (bound := fun t => t ^ (-(σ - (σ - 1) / 2))) (Metric.ball_mem_nhds σ hε0) ?meas
    (integrableOn_rpow_kern hσ) ?meas' ?bd
    (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos) ?diff
  · have hval : ∫ t in Ioi (1:ℝ), t ^ (-σ) * Real.log t * (-1) * kern t = -(1/(σ-1) - 1/σ) := by
      have hcongr : ∫ t in Ioi (1:ℝ), t ^ (-σ) * Real.log t * (-1) * kern t
          = ∫ t in Ioi (1:ℝ), -(t ^ (-σ) - t ^ (-σ - 1)) := by
        refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
        have ht' : 1 < t := ht
        have h1 : t ^ (-σ - 1) = t ^ (-σ) / t := Real.rpow_sub_one (by linarith) _
        have h2 := log_mul_kern ht'
        rw [h1]
        calc t ^ (-σ) * Real.log t * (-1) * kern t = -(t ^ (-σ) * (Real.log t * kern t)) := by ring
          _ = _ := by rw [h2]; ring
      rw [hcongr, integral_neg, integral_sub (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos)
        (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos),
        integral_Ioi_rpow_of_lt (by linarith) one_pos, integral_Ioi_rpow_of_lt (by linarith) one_pos]
      simp only [Real.one_rpow]
      have : σ - 1 ≠ 0 := by linarith
      have : σ ≠ 0 := by linarith
      have : -σ + 1 ≠ 0 := by linarith
      have : -σ - 1 + 1 ≠ 0 := by linarith
      field_simp
      ring
    rw [← hval]; exact key.2
  · exact Eventually.of_forall fun x =>
      ((by fun_prop : Measurable fun t : ℝ => t ^ (-x)).mul measurable_kern).aestronglyMeasurable
  · exact (((by fun_prop : Measurable fun t : ℝ => t ^ (-σ) * Real.log t * (-1))).mul
      measurable_kern).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht x hx
    have ht' : 1 < t := ht
    have hx' : |x - σ| < (σ - 1) / 2 := by simpa [Real.dist_eq] using hx
    have h0 : 0 ≤ t ^ (-x) := Real.rpow_nonneg (by linarith) _
    have hlk : t ^ (-x) * Real.log t * (-1) * kern t = -(t ^ (-x) * (1 - t⁻¹)) := by
      rw [← log_mul_kern ht']; ring
    have hti : 0 ≤ 1 - t⁻¹ := by have : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ ht'; linarith
    have hti' : 1 - t⁻¹ ≤ 1 := by
      have : 0 < t⁻¹ := by positivity
      linarith
    rw [hlk, norm_neg, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 hti)]
    calc t ^ (-x) * (1 - t⁻¹) ≤ t ^ (-x) := mul_le_of_le_one_right h0 hti'
      _ ≤ t ^ (-(σ - (σ - 1) / 2)) := by
        apply Real.rpow_le_rpow_of_exponent_le ht'.le
        have := (abs_lt.mp hx').1
        linarith
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht x _
    have ht0 : 0 < t := by have : 1 < t := ht; linarith
    exact (((Real.hasStrictDerivAt_const_rpow ht0 (-x)).hasDerivAt.comp x
      (hasDerivAt_neg x)).mul_const (kern t))

lemma Ereal_eq : ∃ K : ℝ, ∀ σ : ℝ, 1 < σ → Ereal σ = K - Real.log (σ - 1) + Real.log σ := by
  have hd : ∀ σ : ℝ, 1 < σ →
      HasDerivAt (fun x => Ereal x + Real.log (x - 1) - Real.log x) 0 σ := by
    intro σ hσ
    have h1 : HasDerivAt (fun x : ℝ => Real.log (x - 1)) (1 / (σ - 1)) σ := by
      have := ((hasDerivAt_id σ).sub_const 1).log (by simp; linarith)
      simpa using this
    have h2 := Real.hasDerivAt_log (show σ ≠ 0 by linarith)
    exact (((hasDerivAt_Ereal hσ).add h1).sub h2).congr_deriv (by rw [one_div σ]; ring)
  obtain ⟨K, hK⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero (isPreconnected_Ioi (a := (1:ℝ)))
    (f := fun x => Ereal x + Real.log (x - 1) - Real.log x)
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).deriv)
  exact ⟨K, fun σ hσ => by have := hK σ hσ; linarith⟩


noncomputable def EN (N : ℕ) (s : ℂ) : ℂ :=
  ∫ t in Ioc (1 : ℝ) N, (t : ℂ) ^ (-s) * ((kern t : ℝ) : ℂ)

lemma differentiableAt_EN (N : ℕ) {s₀ : ℂ} (hs₀ : 1 / 2 < s₀.re) :
    DifferentiableAt ℂ (EN N) s₀ := by
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioc (1:ℝ) N))
    (F := fun s t => (t : ℂ) ^ (-s) * ((kern t : ℝ) : ℂ))
    (F' := fun s t => (t : ℂ) ^ (-s) * Complex.log t * (-1) * ((kern t : ℝ) : ℂ))
    (x₀ := s₀) (bound := fun _ => (N : ℝ) * N) (Metric.ball_mem_nhds s₀ one_pos) ?meas
    ?int ?meas' ?bd (integrable_const _) ?diff
  · exact key.2.differentiableAt
  · exact Eventually.of_forall fun x => by
      apply Measurable.aestronglyMeasurable
      have := measurable_kern
      fun_prop
  · refine Integrable.mono' (integrable_const ((N:ℝ) * N)) ?_ ?_
    · apply Measurable.aestronglyMeasurable
      have := measurable_kern
      fun_prop
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [norm_mul]
      have h1 : (1:ℝ) ≤ N := by linarith [ht.1, ht.2]
      calc ‖(t : ℂ) ^ (-s₀)‖ * ‖((kern t : ℝ) : ℂ)‖ ≤ N * 1 := by
            gcongr
            · exact norm_cpow_le ht.1 ht.2 (by linarith)
            · exact norm_kern_le ht.1
        _ ≤ N * N := by gcongr
  · apply Measurable.aestronglyMeasurable
    have := measurable_kern
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht x hx
    have hxr : -1 < x.re := by
      have h1 : ‖x - s₀‖ < 1 := by simpa [dist_eq_norm] using hx
      have h2 := Complex.abs_re_le_norm (x - s₀)
      rw [Complex.sub_re] at h2
      have := (abs_lt.mp (lt_of_le_of_lt h2 h1)).1
      linarith
    rw [norm_mul, norm_mul, norm_mul, norm_neg, norm_one, mul_one]
    have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
    calc ‖(t : ℂ) ^ (-x)‖ * ‖Complex.log t‖ * ‖((kern t : ℝ) : ℂ)‖ ≤ (N * N) * 1 := by
          gcongr
          · exact norm_cpow_le ht.1 ht.2 hxr
          · exact norm_log_le ht.1 ht.2
          · exact norm_kern_le ht.1
      _ = N * N := mul_one _
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht x _
    have ht0 : (t : ℂ) ≠ 0 := by have : 1 < t := ht.1; exact_mod_cast (by linarith : t ≠ 0)
    exact ((hasDerivAt_neg x).const_cpow (Or.inl ht0)).mul_const _

lemma EN_ofReal (N : ℕ) (σ : ℝ) :
    EN N σ = ((∫ t in Ioc (1 : ℝ) N, t ^ (-σ) * kern t : ℝ) : ℂ) := by
  rw [EN, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
  have ht0 : 0 ≤ t := by linarith [ht.1]
  rw [Complex.ofReal_mul, Complex.ofReal_cpow ht0]
  push_cast
  rfl

lemma tendsto_EN_real {σ : ℝ} (hσ : 1 < σ) :
    Tendsto (fun N : ℕ => ∫ t in Ioc (1 : ℝ) N, t ^ (-σ) * kern t) atTop (𝓝 (Ereal σ)) := by
  have h := intervalIntegral_tendsto_integral_Ioi 1 (integrableOn_rpow_kern hσ)
    tendsto_natCast_atTop_atTop
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [intervalIntegral.integral_of_le (by exact_mod_cast hN)]

lemma isPreconnected_slit : IsPreconnected ({s : ℂ | 1 / 2 < s.re} \ {1}) := by
  have hA1 : IsPreconnected ({s : ℂ | 1 / 2 < s.re} ∩ {s : ℂ | 0 < s.im}) :=
    (convex_halfSpace_re_gt _ |>.inter (convex_halfSpace_im_gt _)).isPreconnected
  have hA2 : IsPreconnected ({s : ℂ | 1 / 2 < s.re} ∩ {s : ℂ | s.im < 0}) :=
    (convex_halfSpace_re_gt _ |>.inter (convex_halfSpace_im_lt _)).isPreconnected
  have hA3 : IsPreconnected {s : ℂ | 1 < s.re} := (convex_halfSpace_re_gt _).isPreconnected
  have hA4 : IsPreconnected ({s : ℂ | 1 / 2 < s.re} ∩ {s : ℂ | s.re < 1}) :=
    (convex_halfSpace_re_gt _ |>.inter (convex_halfSpace_re_lt _)).isPreconnected
  have h13 := hA1.union (2 + I) (by norm_num) (by norm_num) hA3
  have h132 := h13.union (2 - I) (by norm_num) (by norm_num) hA2
  have h1324 := h132.union ((3/4 : ℂ) + I) (by norm_num) (by norm_num) hA4
  convert h1324 using 1
  ext s
  simp only [Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff, Set.mem_singleton_iff]
  change (1 / 2 < s.re ∧ ¬ s = 1) ↔
    (((1 / 2 < s.re ∧ 0 < s.im) ∨ 1 < s.re) ∨ (1 / 2 < s.re ∧ s.im < 0)) ∨ (1 / 2 < s.re ∧ s.re < 1)
  constructor
  · rintro ⟨h1, h2⟩
    rcases lt_trichotomy s.im 0 with h | h | h
    · left; right; exact ⟨h1, h⟩
    · rcases lt_trichotomy s.re 1 with h' | h' | h'
      · right; exact ⟨h1, h'⟩
      · exact absurd (Complex.ext (by simpa using h') (by simpa using h)) h2
      · left; left; right; exact h'
    · left; left; left; exact ⟨h1, h⟩
  · rintro (((⟨h1, h⟩ | h) | ⟨h1, h⟩) | ⟨h1, h⟩)
    · exact ⟨h1, fun e => by rw [e] at h; simp at h⟩
    · exact ⟨by linarith, fun e => by rw [e] at h; simp at h⟩
    · exact ⟨h1, fun e => by rw [e] at h; simp at h⟩
    · exact ⟨h1, fun e => by rw [e] at h; simp at h⟩


theorem zeta_pole_corrected_door (g : ℂ → ℂ)
    (hg : TendstoLocallyUniformlyOn
      (fun (N : ℕ) (s : ℂ) => (∏ p ∈ N.primesBelow, (1 - (p : ℂ) ^ (-s))) *
        Complex.exp (∫ t in Set.Ioc (1 : ℝ) N, (t : ℂ) ^ (-s) * (((1 - t⁻¹) / Real.log t : ℝ) : ℂ)))
      g Filter.atTop {s : ℂ | 1 / 2 < s.re}) :
    ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0 := by
  change TendstoLocallyUniformlyOn (fun (N : ℕ) (s : ℂ) =>
    (∏ p ∈ N.primesBelow, (1 - (p : ℂ) ^ (-s))) * Complex.exp (EN N s)) g atTop
    {s : ℂ | 1 / 2 < s.re} at hg
  have hUo : IsOpen {s : ℂ | 1 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hP : ∀ N : ℕ, Differentiable ℂ (fun s : ℂ => ∏ p ∈ N.primesBelow, (1 - (p : ℂ) ^ (-s))) := by
    intro N
    refine Differentiable.fun_finsetProd (fun p hp => ?_)
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primesBelow hp).ne_zero
    exact (differentiable_const 1).sub (differentiable_neg.const_cpow (Or.inl hp0))
  have hgd : DifferentiableOn ℂ g {s : ℂ | 1 / 2 < s.re} := by
    refine hg.differentiableOn (Eventually.of_forall fun N => ?_) hUo
    intro s hs
    exact ((hP N s).mul (differentiableAt_EN N hs).cexp).differentiableWithinAt
  obtain ⟨K, hK⟩ := Ereal_eq
  set c : ℂ := (Real.exp K : ℂ) with hc
  have hc0 : c ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos K).ne'
  have hreal : ∀ σ : ℝ, 1 < σ → g σ * ((σ : ℂ) - 1) * riemannZeta σ = c * σ := by
    intro σ hσ
    have hσ' : 1 < (σ : ℂ).re := by simpa using hσ
    have hC := hg.tendsto_at (show (σ : ℂ) ∈ {s : ℂ | 1 / 2 < s.re} by
      simp only [Set.mem_ofPred_eq, Complex.ofReal_re]; linarith)
    have hz : riemannZeta σ ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hσ'
    have hPl : Tendsto (fun N : ℕ => ∏ p ∈ N.primesBelow, (1 - (p : ℂ) ^ (-(σ : ℂ)))) atTop
        (𝓝 (riemannZeta σ)⁻¹) := by
      have := (riemannZeta_eulerProduct hσ').inv₀ hz
      simpa [Finset.prod_inv_distrib] using this
    have hEl : Tendsto (fun N : ℕ => Complex.exp (EN N σ)) atTop
        (𝓝 (Complex.exp (Ereal σ))) := by
      simp_rw [EN_ofReal]
      exact (Complex.continuous_exp.tendsto _).comp
        ((Complex.continuous_ofReal.tendsto _).comp (tendsto_EN_real hσ))
    have hlim := tendsto_nhds_unique hC (hPl.mul hEl)
    rw [hlim, hK σ hσ, ← Complex.ofReal_exp, Real.exp_add, Real.exp_sub,
      Real.exp_log (by linarith), Real.exp_log (by linarith)]
    have hσ1 : (σ : ℂ) - 1 ≠ 0 := by
      rw [sub_ne_zero]; exact_mod_cast hσ.ne'
    push_cast
    field_simp
    rw [hc, Complex.ofReal_exp]
    ring
  set V : Set ℂ := {s : ℂ | 1 / 2 < s.re} \ {1} with hV
  have hVo : IsOpen V := hUo.sdiff isClosed_singleton
  have hFa : AnalyticOnNhd ℂ (fun s => g s * (s - 1) * riemannZeta s) V := by
    refine DifferentiableOn.analyticOnNhd ?_ hVo
    intro s hs
    refine (((hgd.mono sdiff_subset) s hs).mul ((differentiableWithinAt_id).sub_const 1)).mul ?_
    exact (differentiableAt_riemannZeta hs.2).differentiableWithinAt
  have hGa : AnalyticOnNhd ℂ (fun s => c * s) V :=
    (differentiableOn_id.const_mul c).analyticOnNhd hVo
  have h2 : (2 : ℂ) ∈ V := by
    refine ⟨by norm_num, by norm_num⟩
  have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ), g z * (z - 1) * riemannZeta z = c * z := by
    have hseq : Tendsto (fun n : ℕ => (((2 : ℝ) + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop
        (𝓝[≠] (2 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have h0 : Tendsto (fun n : ℕ => (2 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (2 + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
        rw [add_zero] at h0
        have := (Complex.continuous_ofReal.tendsto _).comp h0
        rw [show ((2 : ℝ) : ℂ) = 2 by norm_num] at this
        exact this
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        intro h
        have h' : ((2 : ℝ) + 1 / ((n : ℝ) + 1) : ℝ) = 2 := by exact_mod_cast h
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    refine hseq.frequently (Frequently.of_forall fun n => ?_)
    exact hreal _ (by have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
                      linarith)
  have heq := hFa.eqOn_of_preconnected_of_frequently_eq hGa isPreconnected_slit h2 hfreq
  intro s hs hz
  by_cases h1 : s = 1
  · subst h1; exact riemannZeta_one_ne_zero hz
  · have := heq ⟨hs, h1⟩
    simp only [hz, mul_zero] at this
    rcases mul_eq_zero.mp this.symm with h | h
    · exact hc0 h
    · rw [h, Complex.zero_re] at hs; linarith

end ZetaPoleDoor

namespace RH.DeepRH
open Complex Filter Topology

noncomputable def tailTerm (n : ℕ) (s : ℂ) : ℂ :=
  if n.Prime then Complex.log (1 - (n : ℂ) ^ (-s)) + (n : ℂ) ^ (-s) else 0

noncomputable def primeSum (N : ℕ) (s : ℂ) : ℂ := ∑ p ∈ N.primesBelow, (p : ℂ) ^ (-s)

lemma norm_cpow_neg_le {n : ℕ} (hn : 2 ≤ n) {s : ℂ} {σ₀ : ℝ} (hσ : σ₀ ≤ s.re) :
    ‖(n : ℂ) ^ (-s)‖ ≤ (n : ℝ) ^ (-σ₀) := by
  rw [Complex.norm_natCast_cpow_of_pos (by omega)]
  simp only [Complex.neg_re]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)

lemma rpow_neg_half_le {n : ℕ} (hn : 2 ≤ n) {σ₀ : ℝ} (hσ : 1 / 2 ≤ σ₀) : (n : ℝ) ^ (-σ₀) ≤ 3 / 4 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h1 : (n : ℝ) ^ (-σ₀) ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have h2 : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hn) (by norm_num)
  have h3 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    rw [show ((3 : ℝ) / 4)⁻¹ = 4 / 3 by norm_num, Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  linarith

lemma norm_tailTerm_le (n : ℕ) {s : ℂ} {σ₀ : ℝ} (hσ0 : 1 / 2 ≤ σ₀) (hσ : σ₀ ≤ s.re) :
    ‖tailTerm n s‖ ≤ 2 * ((n : ℝ) ^ (2 * σ₀))⁻¹ := by
  unfold tailTerm
  split_ifs with hp
  · have hn := hp.two_le
    set z : ℂ := -((n : ℂ) ^ (-s)) with hz
    have hzn : ‖z‖ ≤ (n : ℝ) ^ (-σ₀) := by rw [hz, norm_neg]; exact norm_cpow_neg_le hn hσ
    have hz34 : ‖z‖ ≤ 3 / 4 := le_trans hzn (rpow_neg_half_le hn hσ0)
    have hlog := Complex.norm_log_one_add_sub_self_le (z := z) (by linarith)
    have hrw : Complex.log (1 - (n : ℂ) ^ (-s)) + (n : ℂ) ^ (-s) = Complex.log (1 + z) - z := by
      rw [hz]; ring_nf
    rw [hrw]
    have hinv : (1 - ‖z‖)⁻¹ ≤ 4 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have hinv0 : 0 ≤ (1 - ‖z‖)⁻¹ := inv_nonneg.mpr (by linarith)
    have hsq : ‖z‖ ^ 2 ≤ ((n : ℝ) ^ (2 * σ₀))⁻¹ := by
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      calc ‖z‖ ^ 2 ≤ ((n : ℝ) ^ (-σ₀)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hzn 2
        _ = ((n : ℝ) ^ (2 * σ₀))⁻¹ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_neg hn0.le]
          congr 1; push_cast; ring
    have hprod : ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ ≤ ((n : ℝ) ^ (2 * σ₀))⁻¹ * 4 :=
      mul_le_mul hsq hinv hinv0 (by positivity)
    calc ‖Complex.log (1 + z) - z‖ ≤ ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ / 2 := hlog
      _ ≤ ((n : ℝ) ^ (2 * σ₀))⁻¹ * 4 / 2 := by linarith
      _ = 2 * ((n : ℝ) ^ (2 * σ₀))⁻¹ := by ring
  · simp only [norm_zero]
    positivity

/-- The prime-power tail converges locally uniformly on `Re s > 1/2` (unconditional). -/
theorem tail_tendstoLocallyUniformlyOn :
    TendstoLocallyUniformlyOn (fun N s => ∑ n ∈ Finset.range N, tailTerm n s)
      (fun s => ∑' n, tailTerm n s) atTop {s : ℂ | 1 / 2 < s.re} := by
  have hU : IsOpen {s : ℂ | 1 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
  intro K hKU hK
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact tendstoUniformlyOn_empty
  obtain ⟨s₀, hs₀K, hmin⟩ := hK.exists_isMinOn hne Complex.continuous_re.continuousOn
  have hσ : 1 / 2 < s₀.re := hKU hs₀K
  refine tendstoUniformlyOn_tsum_nat (u := fun n => 2 * ((n : ℝ) ^ (2 * s₀.re))⁻¹) ?_ ?_
  · exact (Real.summable_nat_rpow_inv.mpr (by linarith)).mul_left 2
  · intro n x hx
    exact norm_tailTerm_le n hσ.le (hmin hx)

lemma norm_cpow_lt_one {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) : ‖(p : ℂ) ^ (-s)‖ < 1 := by
  rw [Complex.norm_natCast_cpow_of_pos hp.pos]
  simp only [Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)

lemma one_sub_mem_slitPlane {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    1 - (p : ℂ) ^ (-s) ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
  have h := norm_cpow_lt_one hp hs
  have := Complex.re_le_norm ((p : ℂ) ^ (-s))
  simp only [Complex.sub_re, Complex.one_re]
  linarith

lemma stage_eq_exp (E : ℕ → ℂ → ℂ) (N : ℕ) {s : ℂ} (hs : 0 < s.re) :
    (∏ p ∈ N.primesBelow, (1 - ((p : ℕ) : ℂ) ^ (-s))) * Complex.exp (E N s)
      = Complex.exp ((∑ n ∈ Finset.range N, tailTerm n s) - (primeSum N s - E N s)) := by
  have hne : ∀ p ∈ N.primesBelow, 1 - ((p : ℕ) : ℂ) ^ (-s) ≠ 0 := by
    intro p hp h
    have h1 := norm_cpow_lt_one (Nat.prime_of_mem_primesBelow hp) hs
    rw [show ((p : ℕ) : ℂ) ^ (-s) = 1 by linear_combination -h] at h1
    simp at h1
  have hprod : ∏ p ∈ N.primesBelow, (1 - ((p : ℕ) : ℂ) ^ (-s))
      = Complex.exp (∑ p ∈ N.primesBelow, Complex.log (1 - ((p : ℕ) : ℂ) ^ (-s))) := by
    rw [Complex.exp_sum]
    exact Finset.prod_congr rfl fun p hp => (Complex.exp_log (hne p hp)).symm
  have htail : ∑ n ∈ Finset.range N, tailTerm n s
      = ∑ p ∈ N.primesBelow, (Complex.log (1 - ((p : ℕ) : ℂ) ^ (-s)) + ((p : ℕ) : ℂ) ^ (-s)) := by
    rw [Nat.primesBelow, Finset.sum_filter]; rfl
  rw [hprod, ← Complex.exp_add, htail, primeSum, Finset.sum_add_distrib]
  congr 1; ring

lemma continuousOn_tail (N : ℕ) : ContinuousOn (fun s => ∑ n ∈ Finset.range N, tailTerm n s) {s : ℂ | 1 / 2 < s.re} := by
  apply continuousOn_finsetSum
  intro n _
  unfold tailTerm
  split_ifs with hp
  · have hc : ContinuousOn (fun s : ℂ => (n : ℂ) ^ (-s)) {s : ℂ | 1 / 2 < s.re} :=
      (continuous_const.cpow continuous_neg (fun _ => Or.inl (by exact_mod_cast hp.pos))).continuousOn
    refine ContinuousOn.add ?_ hc
    refine ContinuousOn.clog (continuousOn_const.sub hc) ?_
    intro s hs
    exact one_sub_mem_slitPlane hp (by have : 1 / 2 < s.re := hs; linarith)
  · exact continuousOn_const

lemma continuousOn_primeSum (N : ℕ) : ContinuousOn (primeSum N) {s : ℂ | 1 / 2 < s.re} := by
  unfold primeSum
  apply continuousOn_finsetSum
  intro p hp
  exact (continuous_const.cpow continuous_neg
    (fun _ => Or.inl (by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).pos))).continuousOn

theorem stages_tendsto_of_primeSum (E : ℕ → ℂ → ℂ) (hEc : ∀ N, ContinuousOn (E N) {s : ℂ | 1 / 2 < s.re})
    (D : ℂ → ℂ) (hD : TendstoLocallyUniformlyOn (fun N s => primeSum N s - E N s) D atTop {s : ℂ | 1 / 2 < s.re})
    (T : ℂ → ℂ) (hT : TendstoLocallyUniformlyOn (fun N s => ∑ n ∈ Finset.range N, tailTerm n s) T atTop
      {s : ℂ | 1 / 2 < s.re}) :
    TendstoLocallyUniformlyOn
      (fun N s => (∏ p ∈ N.primesBelow, (1 - ((p : ℕ) : ℂ) ^ (-s))) * Complex.exp (E N s))
      (fun s => Complex.exp (T s - D s)) atTop {s : ℂ | 1 / 2 < s.re} := by
  have hU : IsOpen {s : ℂ | 1 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hA : TendstoLocallyUniformlyOn
      (fun N s => (∑ n ∈ Finset.range N, tailTerm n s) - (primeSum N s - E N s)) (fun s => T s - D s) atTop
      {s : ℂ | 1 / 2 < s.re} := hT.sub hD
  have hAc : ∀ N, ContinuousOn (fun s => (∑ n ∈ Finset.range N, tailTerm n s) - (primeSum N s - E N s))
      {s : ℂ | 1 / 2 < s.re} := fun N => (continuousOn_tail N).sub ((continuousOn_primeSum N).sub (hEc N))
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU] at hA ⊢
  intro K hKU hK
  have hK' := hA K hKU hK
  have hac : ContinuousOn (fun s => T s - D s) K :=
    hK'.continuousOn (Frequently.of_forall fun N => (hAc N).mono hKU)
  obtain ⟨R, hR⟩ := (hK.image_of_continuousOn hac).isBounded.exists_norm_le
  set B : Set ℂ := Metric.closedBall 0 (R + 1)
  have huc : UniformContinuousOn Complex.exp B :=
    (isCompact_closedBall 0 (R + 1)).uniformContinuousOn_of_continuous Complex.continuous_exp.continuousOn
  have hfB : ∀ x ∈ K, T x - D x ∈ B := fun x hx => by
    simp only [B, Metric.mem_closedBall, dist_zero_right]
    linarith [hR _ ⟨x, hx, rfl⟩]
  have hFB : ∀ᶠ N in atTop, ∀ x ∈ K,
      (∑ n ∈ Finset.range N, tailTerm n x) - (primeSum N x - E N x) ∈ B := by
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hK') 1 one_pos] with N hN x hx
    simp only [B, Metric.mem_closedBall, dist_zero_right]
    have h1 := hN x hx
    rw [dist_eq_norm] at h1
    have h2 := hR _ ⟨x, hx, rfl⟩
    have h3 := norm_sub_le (T x - D x) ((T x - D x) - ((∑ n ∈ Finset.range N, tailTerm n x) - (primeSum N x - E N x)))
    rw [sub_sub_cancel] at h3
    linarith
  have hexp := huc.comp_tendstoUniformlyOn_eventually hFB hfB hK'
  refine hexp.congr ?_
  filter_upwards with N x hx
  have hx' : 0 < x.re := by have : 1 / 2 < x.re := hKU hx; linarith
  exact (stage_eq_exp E N hx').symm

/-- **The leaf from the prime sum.** If `Σ_{p<N} p^{−s} − E_N(s)` converges locally uniformly on `Re s > 1/2`
(`E_N` the pole correction of `ZetaPoleDoor`), then `ζ(s) ≠ 0` for every `Re s > 1/2`. -/
theorem zeta_ne_zero_of_primeSum (D : ℂ → ℂ)
    (hD : TendstoLocallyUniformlyOn (fun N s => primeSum N s - ZetaPoleDoor.EN N s) D atTop
      {s : ℂ | 1 / 2 < s.re}) :
    ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0 := by
  have hEc : ∀ N, ContinuousOn (ZetaPoleDoor.EN N) {s : ℂ | 1 / 2 < s.re} :=
    fun N s hs => (ZetaPoleDoor.differentiableAt_EN N hs).continuousAt.continuousWithinAt
  have h := stages_tendsto_of_primeSum ZetaPoleDoor.EN hEc D hD _ tail_tendstoLocallyUniformlyOn
  exact ZetaPoleDoor.zeta_pole_corrected_door _ h

end RH.DeepRH

#print axioms RH.DeepRH.zeta_ne_zero_of_primeSum
