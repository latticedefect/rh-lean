-- VENDORED from intake/raw/plans_2026-10-30/ZetaPoleDoor.lean@eb6d700d (whole file, sealed as it is; source sha256 932b68614884ade0201acb2590e743d22db01837788b4bcac87f4e02f8c9e978): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Mathlib
open MeasureTheory Set Filter Topology Asymptotics

namespace ZetaPoleDoor

noncomputable def kern (t : ℝ) : ℝ := (1 - t⁻¹) / Real.log t

lemma kern_nonneg {t : ℝ} (ht : 1 < t) : 0 ≤ kern t := by
  unfold kern
  apply div_nonneg
  · have : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht.le
    linarith
  · exact (Real.log_pos ht).le

lemma kern_le_one {t : ℝ} (ht : 1 < t) : kern t ≤ 1 := by
  unfold kern
  rw [div_le_one (Real.log_pos ht)]
  exact Real.one_sub_inv_le_log_of_pos (by linarith)

lemma kern_measurable : Measurable kern := by
  unfold kern; fun_prop

noncomputable def fK (N : ℝ) (t : ℝ) : ℂ := (Ioc 1 N).indicator (fun t => (kern t : ℂ)) t
noncomputable def fI (t : ℝ) : ℂ := (Ioi 1).indicator (fun t => (kern t : ℂ)) t

lemma norm_fI_le (t : ℝ) : ‖fI t‖ ≤ 1 := by
  unfold fI
  by_cases h : t ∈ Ioi 1
  · rw [indicator_of_mem h, Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [kern_nonneg (t := t) h], kern_le_one h⟩
  · rw [indicator_of_notMem h]; simp

lemma norm_fK_le (N t : ℝ) : ‖fK N t‖ ≤ 1 := by
  unfold fK
  by_cases h : t ∈ Ioc 1 N
  · rw [indicator_of_mem h, Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [kern_nonneg (t := t) h.1], kern_le_one h.1⟩
  · rw [indicator_of_notMem h]; simp

lemma fI_meas : Measurable fI := by
  unfold fI
  exact (Complex.measurable_ofReal.comp kern_measurable).indicator measurableSet_Ioi

lemma fK_meas (N : ℝ) : Measurable (fK N) := by
  unfold fK
  exact (Complex.measurable_ofReal.comp kern_measurable).indicator measurableSet_Ioc

lemma locInt_of_bdd {f : ℝ → ℂ} (hf : Measurable f) (hb : ∀ t, ‖f t‖ ≤ 1) :
    LocallyIntegrableOn f (Ioi 0) volume := by
  apply LocallyIntegrable.locallyIntegrableOn
  intro x
  refine ⟨Ioo (x-1) (x+1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
  exact Measure.integrableOn_of_bounded (M := 1) (by simp) hf.aestronglyMeasurable
    (Eventually.of_forall hb)

lemma fI_locInt : LocallyIntegrableOn fI (Ioi 0) volume := locInt_of_bdd fI_meas norm_fI_le
lemma fK_locInt (N : ℝ) : LocallyIntegrableOn (fK N) (Ioi 0) volume :=
  locInt_of_bdd (fK_meas N) (norm_fK_le N)

lemma fI_zero_near0 : fI =ᶠ[𝓝[>] (0:ℝ)] 0 := by
  have : Ioo (0:ℝ) 1 ∈ 𝓝[>] (0:ℝ) := Ioo_mem_nhdsGT zero_lt_one
  filter_upwards [this] with t ht
  unfold fI; rw [indicator_of_notMem]; · rfl
  simp only [mem_Ioi, not_lt]; exact ht.2.le

lemma fK_zero_near0 (N : ℝ) : fK N =ᶠ[𝓝[>] (0:ℝ)] 0 := by
  have : Ioo (0:ℝ) 1 ∈ 𝓝[>] (0:ℝ) := Ioo_mem_nhdsGT zero_lt_one
  filter_upwards [this] with t ht
  unfold fK; rw [indicator_of_notMem]; · rfl
  simp only [mem_Ioc, not_and, not_le]; intro h; exact absurd ht.2 (not_lt.mpr h.le)

lemma fK_zero_atTop (N : ℝ) : fK N =ᶠ[atTop] 0 := by
  filter_upwards [eventually_gt_atTop N] with t ht
  unfold fK; rw [indicator_of_notMem]; · rfl
  simp only [mem_Ioc, not_and, not_le]; intro _; exact ht

lemma fI_bigO (b : ℝ) : fI =O[𝓝[>] (0:ℝ)] fun x : ℝ => x ^ (-b) :=
  fI_zero_near0.trans_isBigO (isBigO_zero _ _)

lemma fK_bigO0 (N b : ℝ) : fK N =O[𝓝[>] (0:ℝ)] fun x : ℝ => x ^ (-b) :=
  (fK_zero_near0 N).trans_isBigO (isBigO_zero _ _)

lemma fK_bigOtop (N a : ℝ) : fK N =O[atTop] fun x : ℝ => x ^ (-a) :=
  (fK_zero_atTop N).trans_isBigO (isBigO_zero _ _)

lemma fI_bigOtop : fI =O[atTop] fun x : ℝ => x ^ (-(0:ℝ)) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp only [neg_zero, Real.rpow_zero, norm_one, mul_one]
  exact norm_fI_le t

noncomputable def Einf (s : ℂ) : ℂ := ∫ t in Ioi (1:ℝ), (t:ℂ)^(-s) * kern t
noncomputable def corr (N : ℕ) (s : ℂ) : ℂ := ∫ t in Ioc (1:ℝ) N, (t:ℂ)^(-s) * kern t

lemma corr_eq_mellin (N : ℝ) (s : ℂ) :
    ∫ t in Ioc 1 N, (t:ℂ)^(-s) * kern t = mellin (fK N) (1 - s) := by
  unfold mellin fK
  have : (fun t : ℝ => (t:ℂ)^(1 - s - 1) • (Ioc 1 N).indicator (fun t => (kern t : ℂ)) t)
      = (Ioc 1 N).indicator (fun t : ℝ => (t:ℂ)^(-s) * kern t) := by
    ext t
    by_cases h : t ∈ Ioc 1 N
    · simp [indicator_of_mem h]
    · simp [indicator_of_notMem h]
  rw [this, setIntegral_indicator measurableSet_Ioc]
  congr 1
  rw [inter_eq_right.mpr]
  intro t ht; exact lt_trans zero_lt_one ht.1

lemma Einf_eq_mellin (s : ℂ) : Einf s = mellin fI (1 - s) := by
  unfold Einf mellin fI
  have : (fun t : ℝ => (t:ℂ)^(1 - s - 1) • (Ioi 1).indicator (fun t => (kern t : ℂ)) t)
      = (Ioi 1).indicator (fun t : ℝ => (t:ℂ)^(-s) * kern t) := by
    ext t
    by_cases h : t ∈ Ioi (1:ℝ)
    · simp [indicator_of_mem h]
    · simp [indicator_of_notMem h]
  rw [this, setIntegral_indicator measurableSet_Ioi]
  congr 1
  rw [inter_eq_right.mpr]
  intro t ht; exact lt_trans zero_lt_one (mem_Ioi.mp ht)

lemma log_smul_fI (t : ℝ) :
    Real.log t • fI t = (Ioi 1).indicator (fun t : ℝ => ((1 - t⁻¹ : ℝ) : ℂ)) t := by
  unfold fI kern
  by_cases h : t ∈ Ioi (1:ℝ)
  · rw [indicator_of_mem h, indicator_of_mem h]
    have : Real.log t ≠ 0 := (Real.log_pos h).ne'
    have hc : (Real.log t : ℂ) ≠ 0 := by exact_mod_cast this
    rw [Complex.real_smul]; push_cast; field_simp
  · simp [indicator_of_notMem h]

lemma mellin_deriv_val (s : ℂ) (hs : 1 < s.re) :
    mellin (fun t => Real.log t • fI t) (1 - s) = 1 / (s - 1) - 1 / s := by
  simp_rw [log_smul_fI]
  unfold mellin
  have : (fun t : ℝ => (t:ℂ)^(1 - s - 1) • (Ioi 1).indicator (fun t : ℝ => ((1 - t⁻¹ : ℝ) : ℂ)) t)
      = (Ioi 1).indicator (fun t : ℝ => (t:ℂ)^(-s) - (t:ℂ)^(-s-1)) := by
    ext t
    by_cases h : t ∈ Ioi (1:ℝ)
    · rw [indicator_of_mem h, indicator_of_mem h]
      have ht : (t:ℂ) ≠ 0 := by
        have : (0:ℝ) < t := lt_trans zero_lt_one h
        exact_mod_cast this.ne'
      have e : (1 - s - 1) = -s := by ring
      rw [e, Complex.cpow_sub _ _ ht, Complex.cpow_one]
      simp only [smul_eq_mul]
      push_cast
      field_simp
    · simp [indicator_of_notMem h]
  rw [this, setIntegral_indicator measurableSet_Ioi]
  rw [show Ioi (0:ℝ) ∩ Ioi 1 = Ioi 1 from
    inter_eq_right.mpr (fun t ht => lt_trans zero_lt_one (mem_Ioi.mp ht))]
  have h1 : (-s).re < -1 := by simp; linarith
  have h2 : (-s-1).re < -1 := by simp; linarith
  rw [integral_sub (integrableOn_Ioi_cpow_of_lt h1 zero_lt_one)
      (integrableOn_Ioi_cpow_of_lt h2 zero_lt_one),
    integral_Ioi_cpow_of_lt h1 zero_lt_one, integral_Ioi_cpow_of_lt h2 zero_lt_one]
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs; linarith
  have hs1 : s - 1 ≠ 0 := by intro h; rw [sub_eq_zero] at h; rw [h] at hs; simp at hs
  have hs1' : -s + 1 ≠ 0 := by intro h; apply hs1; linear_combination -h
  simp
  field_simp
  ring

lemma hasDerivAt_Einf (s : ℂ) (hs : 1 < s.re) : HasDerivAt Einf (-(1 / (s - 1) - 1 / s)) s := by
  have hE : Einf = fun s => mellin fI (1 - s) := funext Einf_eq_mellin
  rw [hE]
  have h := (mellin_hasDerivAt_of_isBigO_rpow (s := 1 - s) (b := (1 - s).re - 1) fI_locInt
    fI_bigOtop (by simp; linarith) (fI_bigO _) (by linarith)).2
  rw [mellin_deriv_val s hs] at h
  have h2 : HasDerivAt (fun s : ℂ => 1 - s) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub 1
  have := h.comp s h2
  rw [show -(1 / (s - 1) - 1 / s) = (1 / (s - 1) - 1 / s) * -1 by ring]
  exact this

lemma Einf_integrable (s : ℂ) (hs : 1 < s.re) :
    IntegrableOn (fun t : ℝ => (t:ℂ)^(-s) * kern t) (Ioi 1) := by
  have h := mellinConvergent_of_isBigO_rpow (s := 1 - s) (b := (1 - s).re - 1) fI_locInt
    fI_bigOtop (by simp; linarith) (fI_bigO _) (by linarith)
  have h' := h.mono_set (Ioi_subset_Ioi zero_le_one)
  refine h'.congr_fun ?_ measurableSet_Ioi
  intro t ht
  simp only [fI, indicator_of_mem ht, smul_eq_mul]
  congr 2; ring

lemma corr_tendsto (s : ℂ) (hs : 1 < s.re) :
    Tendsto (fun N : ℕ => corr N s) atTop (𝓝 (Einf s)) := by
  have h := intervalIntegral_tendsto_integral_Ioi 1 (Einf_integrable s hs)
    tendsto_natCast_atTop_atTop
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [intervalIntegral.integral_of_le (by exact_mod_cast hN)]
  rfl

lemma corr_differentiable (N : ℕ) : Differentiable ℂ (corr N) := by
  intro s
  have hE : corr N = fun s => mellin (fK N) (1 - s) := funext (fun s => corr_eq_mellin N s)
  rw [hE]
  have h := mellin_differentiableAt_of_isBigO_rpow (s := 1 - s) (a := (1 - s).re + 1)
    (b := (1 - s).re - 1) (fK_locInt N) (fK_bigOtop N _) (by linarith) (fK_bigO0 N _)
    (by linarith)
  exact h.comp s (differentiableAt_id.const_sub 1)

noncomputable def FF (s : ℂ) : ℂ := Complex.exp (Einf s) * (1 - s⁻¹)

lemma hasDerivAt_FF (s : ℂ) (hs : 1 < s.re) : HasDerivAt FF 0 s := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs; linarith
  have hs1 : s - 1 ≠ 0 := by intro h; rw [sub_eq_zero] at h; rw [h] at hs; simp at hs
  have h1 := (hasDerivAt_Einf s hs).cexp
  have h2 := ((hasDerivAt_inv hs0).const_sub 1)
  have := h1.mul h2
  have e : Complex.exp (Einf s) * -(1 / (s - 1) - 1 / s) * (1 - s⁻¹)
      + Complex.exp (Einf s) * -(-(s ^ 2)⁻¹) = 0 := by
    field_simp
    ring
  rw [e] at this
  exact this

lemma FF_const {s : ℂ} (hs : 1 < s.re) : FF s = FF 2 := by
  have hU : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hc : Convex ℝ {s : ℂ | 1 < s.re} := convex_halfSpace_re_gt 1
  refine hU.is_const_of_deriv_eq_zero hc.isPreconnected ?_ ?_ hs (by simp)
  · intro z hz; exact (hasDerivAt_FF z hz).differentiableAt.differentiableWithinAt
  · intro z hz; exact (hasDerivAt_FF z hz).deriv

noncomputable def CC (N : ℕ) (s : ℂ) : ℂ :=
  (∏ p ∈ N.primesBelow, (1 - (p:ℂ) ^ (-s))) * Complex.exp (corr N s)

lemma CC_differentiable (N : ℕ) : Differentiable ℂ (CC N) := by
  intro s
  unfold CC
  apply DifferentiableAt.mul
  · apply DifferentiableAt.fun_finsetProd
    intro p hp
    have hp' : (p:ℂ) ≠ 0 := by
      have := (Nat.prime_of_mem_primesBelow hp).pos
      exact_mod_cast this.ne'
    exact (differentiableAt_id.neg.const_cpow (Or.inl hp')).const_sub 1
  · exact (corr_differentiable N s).cexp

lemma CC_tendsto {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun N => CC N s) atTop (𝓝 ((riemannZeta s)⁻¹ * Complex.exp (Einf s))) := by
  have h1 := (riemannZeta_eulerProduct hs).inv₀ (riemannZeta_ne_zero_of_one_le_re hs.le)
  have h2 := (corr_tendsto s hs).cexp
  refine (h1.mul h2).congr ?_
  intro N
  unfold CC
  rw [Finset.prod_inv_distrib, inv_inv]

theorem door (g : ℂ → ℂ) (hg : TendstoLocallyUniformlyOn CC g atTop {s | 1/2 < s.re})
    {s : ℂ} (hs : 1/2 < s.re) : riemannZeta s ≠ 0 := by
  rcases le_or_gt 1 s.re with h1 | h1
  · exact riemannZeta_ne_zero_of_one_le_re h1
  have hUo : IsOpen {s : ℂ | 1/2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hgd : DifferentiableOn ℂ g {s : ℂ | 1/2 < s.re} :=
    hg.differentiableOn (Eventually.of_forall fun N => (CC_differentiable N).differentiableOn) hUo
  have key : ∀ z : ℂ, 1 < z.re → g z * (z - 1) * riemannZeta z = FF 2 * z := by
    intro z hz
    have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz; linarith
    have hζ := riemannZeta_ne_zero_of_one_le_re hz.le
    have hgz : g z = (riemannZeta z)⁻¹ * Complex.exp (Einf z) :=
      tendsto_nhds_unique (hg.tendsto_at (show z ∈ {s : ℂ | 1/2 < s.re} by simp; linarith))
        (CC_tendsto hz)
    rw [hgz, ← FF_const hz]
    unfold FF
    field_simp
  set V : Set ℂ := {z | 1/2 < z.re ∧ (z.im ≠ 0 ∨ z.re < 1)} with hV
  have hVo : IsOpen V := by
    apply IsOpen.inter (isOpen_lt continuous_const Complex.continuous_re)
    exact IsOpen.union (isOpen_ne_fun Complex.continuous_im continuous_const)
      (isOpen_lt Complex.continuous_re continuous_const)
  have hVc : IsPreconnected V := by
    have : StarConvex ℝ ((3:ℂ)/4) V := by
      intro y hy a b ha hb hab
      simp only [hV, mem_ofPred_eq] at hy ⊢
      simp only [Complex.add_re, Complex.smul_re, Complex.add_im, Complex.smul_im, smul_eq_mul]
      have r34 : ((3:ℂ)/4).re = 3/4 := by norm_num
      have i34 : ((3:ℂ)/4).im = 0 := by norm_num
      rw [r34, i34]
      have hpos : 0 < a * (3/4) + b * y.re - 1/2 := by
        rcases eq_or_lt_of_le hb with hb0 | hb0
        · subst hb0; nlinarith
        · nlinarith [mul_pos hb0 (sub_pos.2 hy.1)]
      refine ⟨by linarith, ?_⟩
      rcases hy.2 with h | h
      · rcases eq_or_lt_of_le hb with hb0 | hb0
        · right; subst hb0; nlinarith
        · left; simp; exact ⟨hb0.ne', h⟩
      · right; nlinarith
    have hmem : (3:ℂ)/4 ∈ V := by simp [hV]; norm_num
    exact (this.isPathConnected hmem).isConnected.isPreconnected
  have hVsub : V ⊆ {s : ℂ | 1/2 < s.re} := fun z hz => hz.1
  have hne1 : ∀ z ∈ V, z ≠ 1 := by
    intro z hz h; rw [h] at hz; simp [hV] at hz
  have hL : AnalyticOnNhd ℂ (fun z => g z * (z - 1) * riemannZeta z) V := by
    apply DifferentiableOn.analyticOnNhd _ hVo
    intro z hz
    apply DifferentiableWithinAt.mul
    · exact ((hgd.mono hVsub) z hz).mul (differentiableWithinAt_id.sub_const 1)
    · exact (differentiableAt_riemannZeta (hne1 z hz)).differentiableWithinAt
  have hR : AnalyticOnNhd ℂ (fun z => FF 2 * z) V := by
    apply DifferentiableOn.analyticOnNhd _ hVo
    exact (differentiableOn_id.const_mul _)
  have z0 : (2 + Complex.I) ∈ V := by simp [hV]; norm_num
  have hev : (fun z => g z * (z - 1) * riemannZeta z) =ᶠ[𝓝 (2 + Complex.I)]
      (fun z => FF 2 * z) := by
    have : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 + Complex.I) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [this] with z hz using key z hz
  have hEq := hL.eqOn_of_preconnected_of_eventuallyEq hR hVc z0 hev
  have hsV : s ∈ V := ⟨hs, Or.inr h1⟩
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs; linarith
  have hFF : FF 2 ≠ 0 := by
    unfold FF
    exact mul_ne_zero (Complex.exp_ne_zero _) (by norm_num)
  intro hz
  have := hEq hsV
  simp only [hz, mul_zero] at this
  exact mul_ne_zero hFF hs0 this.symm

theorem zeta_pole_corrected_door (g : ℂ → ℂ)
    (hg : TendstoLocallyUniformlyOn
      (fun (N : ℕ) (s : ℂ) => (∏ p ∈ N.primesBelow, (1 - (p : ℂ) ^ (-s))) *
        Complex.exp (∫ t in Ioc (1 : ℝ) N, (t : ℂ) ^ (-s) * (((1 - t⁻¹) / Real.log t : ℝ) : ℂ)))
      g atTop {s : ℂ | 1 / 2 < s.re}) :
    ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0 :=
  fun _ hs => door g hg hs

end ZetaPoleDoor

#print axioms ZetaPoleDoor.zeta_pole_corrected_door
