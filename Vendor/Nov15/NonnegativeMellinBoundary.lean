-- VENDORED from intake/raw/lattice_collab/src/research/candidates/v305-one-sided-projected-rh-bridge/NonnegativeMellinBoundary.lean@be609d42 (lines 1-2, 31-590; commit be609d42, Seth Schultz's Landau lemma on nonnegative Mellin transforms, his file as it is apart from its header comment): the module laid out at Gate A as Plans.Nov15.NonnegativeMellinBoundary, minus the
-- declarations frozen in ['Def_NonnegativeMellinBoundary'], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit62. Do not edit; regenerate.
import Mathlib
import Definitions.Def_NonnegativeMellinBoundary

open MeasureTheory Set Filter Topology

namespace DesertTargetAudit.V305

/-! ## Definitions -/













/-! ## Elementary facts -/

theorem re_tailExp_vendored (s : ℂ) : (-s - (1 / 2 : ℂ)).re = -s.re - 1 / 2 := by
  have h2 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h2, Complex.sub_re, Complex.neg_re, Complex.ofReal_re]

theorem ofReal_cpow_eq_exp'_vendored (z : ℂ) {y : ℝ} (hy : 0 < y) :
    (y : ℂ) ^ z = Complex.exp ((Real.log y : ℂ) * z) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
    Complex.ofReal_log hy.le]

/-- Copied pattern from the compiled V298 `cpow_hasDerivAt`. -/
theorem ofReal_cpow_hasDerivAt_vendored (z : ℂ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun y : ℝ => (y : ℂ) ^ z) ((u : ℂ) ^ z * (((u⁻¹ : ℝ) : ℂ) * z)) u := by
  have h := (((Real.hasDerivAt_log hu.ne').ofReal_comp).mul_const z).cexp
  rw [← ofReal_cpow_eq_exp'_vendored z hu] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hu] with y hy
  exact ofReal_cpow_eq_exp'_vendored z hy

theorem norm_tailFun_vendored (h : ℝ → ℝ) (s : ℂ) {x : ℝ} (hx : 0 < x) :
    ‖tailFun h s x‖ = x ^ (-s.re - 1 / 2) * |h x| := by
  show ‖(x : ℂ) ^ (-s - (1 / 2 : ℂ)) * (h x : ℂ)‖ = _
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.norm_real, Real.norm_eq_abs,
    re_tailExp_vendored]

theorem dist_ofReal_ofReal_vendored (a b : ℝ) : dist (a : ℂ) (b : ℂ) = |a - b| := by
  rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

/-! ## Measurability -/

theorem aesm_tailFun_vendored (h : ℝ → ℝ) (hh : AEStronglyMeasurable h (volume.restrict (Ioi (1 : ℝ))))
    (s : ℂ) : AEStronglyMeasurable (tailFun h s) (volume.restrict (Ioi (1 : ℝ))) := by
  have hc : ContinuousOn (fun x : ℝ => (x : ℂ) ^ (-s - (1 / 2 : ℂ))) (Ioi 1) := by
    intro x hx
    have hx1 : (1 : ℝ) < x := hx
    exact (ofReal_cpow_hasDerivAt_vendored (-s - (1 / 2 : ℂ))
      (lt_trans zero_lt_one hx1)).continuousAt.continuousWithinAt
  -- UNCERTAIN: product of AEStronglyMeasurable functions unifies with the abbrev
  exact (hc.aestronglyMeasurable measurableSet_Ioi).mul
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hh)

theorem aesm_logWeight_vendored (h : ℝ → ℝ) (hh : AEStronglyMeasurable h (volume.restrict (Ioi (1 : ℝ)))) :
    AEStronglyMeasurable (fun y => -Real.log y * h y) (volume.restrict (Ioi (1 : ℝ))) :=
  (Real.measurable_log.neg.aestronglyMeasurable).mul hh

theorem aesm_logPow_vendored (h : ℝ → ℝ) (hh : AEStronglyMeasurable h (volume.restrict (Ioi (1 : ℝ))))
    (n : ℕ) : AEStronglyMeasurable (logPow h n) (volume.restrict (Ioi (1 : ℝ))) := by
  unfold logPow
  exact ((Real.measurable_log.neg.pow_const n).aestronglyMeasurable).mul hh

theorem logPow_zero_vendored (h : ℝ → ℝ) : logPow h 0 = h := by
  funext y
  simp [logPow]

theorem logPow_succ_vendored (h : ℝ → ℝ) (n : ℕ) :
    logPow h (n + 1) = fun y => -Real.log y * logPow h n y := by
  funext y
  simp only [logPow]
  ring

/-! ## Integrability along the upper ray -/

theorem integrableOn_tailFun_mono_vendored (h : ℝ → ℝ)
    (hh : AEStronglyMeasurable h (volume.restrict (Ioi (1 : ℝ)))) {s s' : ℂ}
    (hs : IntegrableOn (tailFun h s) (Ioi 1)) (hle : s.re ≤ s'.re) :
    IntegrableOn (tailFun h s') (Ioi 1) := by
  refine Integrable.mono' (Integrable.norm hs) (aesm_tailFun_vendored h hh s') ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx1 : (1 : ℝ) < x := hx
  have hx0 : (0 : ℝ) < x := lt_trans zero_lt_one hx1
  rw [norm_tailFun_vendored h s' hx0, norm_tailFun_vendored h s hx0]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)) (abs_nonneg _)

theorem integrableOn_logWeight_vendored (h : ℝ → ℝ) (b : ℝ)
    (hh : AEStronglyMeasurable h (volume.restrict (Ioi (1 : ℝ))))
    (hint : ∀ s : ℂ, b < s.re → IntegrableOn (tailFun h s) (Ioi 1)) :
    ∀ s : ℂ, b < s.re → IntegrableOn (tailFun (fun y => -Real.log y * h y) s) (Ioi 1) := by
  intro s hs
  obtain ⟨σ, hσb, hσs⟩ : ∃ σ : ℝ, b < σ ∧ σ < s.re :=
    ⟨(b + s.re) / 2, by linarith, by linarith⟩
  have hδ : 0 < s.re - σ := by linarith
  have hσint : IntegrableOn (tailFun h (σ : ℂ)) (Ioi 1) :=
    hint _ (by rw [Complex.ofReal_re]; exact hσb)
  refine Integrable.mono' ((Integrable.norm hσint).const_mul (1 / (s.re - σ)))
    (aesm_tailFun_vendored _ (aesm_logWeight_vendored h hh) s) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx1 : (1 : ℝ) < x := hx
  have hx0 : (0 : ℝ) < x := lt_trans zero_lt_one hx1
  rw [norm_tailFun_vendored _ s hx0, norm_tailFun_vendored h _ hx0, Complex.ofReal_re]
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1.le
  have hlog : Real.log x ≤ x ^ (s.re - σ) / (s.re - σ) := Real.log_le_rpow_div hx0.le hδ
  have habs : |-Real.log x * h x| = Real.log x * |h x| := by
    rw [abs_mul, abs_neg, abs_of_nonneg hlog0]
  have hpow : x ^ (-σ - 1 / 2) = x ^ (-s.re - 1 / 2) * x ^ (s.re - σ) := by
    rw [← Real.rpow_add hx0]
    congr 1
    ring
  rw [habs, hpow]
  calc x ^ (-s.re - 1 / 2) * (Real.log x * |h x|)
      ≤ x ^ (-s.re - 1 / 2) * (x ^ (s.re - σ) / (s.re - σ) * |h x|) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlog (abs_nonneg _))
          (Real.rpow_pos_of_pos hx0 _).le
    _ = 1 / (s.re - σ) * (x ^ (-s.re - 1 / 2) * x ^ (s.re - σ) * |h x|) := by ring

theorem hint_logPow_vendored (h : ℝ → ℝ) (b : ℝ)
    (hh : AEStronglyMeasurable h (volume.restrict (Ioi (1 : ℝ))))
    (hint : ∀ s : ℂ, b < s.re → IntegrableOn (tailFun h s) (Ioi 1)) :
    ∀ n : ℕ, ∀ s : ℂ, b < s.re → IntegrableOn (tailFun (logPow h n) s) (Ioi 1) := by
  intro n
  induction n with
  | zero => rw [logPow_zero_vendored]; exact hint
  | succ n ih =>
    rw [logPow_succ_vendored]
    exact integrableOn_logWeight_vendored (logPow h n) b (aesm_logPow_vendored h hh n) ih

theorem integrableOn_tailFun_of_real_vendored (h : ℝ → ℝ)
    (hh : AEStronglyMeasurable h (volume.restrict (Ioi (1 : ℝ)))) {σ : ℝ}
    (hg : IntegrableOn (fun x : ℝ => x ^ (-σ - 1 / 2) * h x) (Ioi 1)) :
    IntegrableOn (tailFun h (σ : ℂ)) (Ioi 1) := by
  refine Integrable.mono' (Integrable.norm hg) (aesm_tailFun_vendored h hh _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx1 : (1 : ℝ) < x := hx
  have hx0 : (0 : ℝ) < x := lt_trans zero_lt_one hx1
  refine le_of_eq ?_
  rw [norm_tailFun_vendored _ _ hx0, Complex.ofReal_re, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hx0 _)]

theorem integrableOn_moment_vendored (h : ℝ → ℝ)
    (hh : AEStronglyMeasurable h (volume.restrict (Ioi (1 : ℝ)))) (n : ℕ) (s₀ : ℝ)
    (hi : IntegrableOn (tailFun (logPow h n) (s₀ : ℂ)) (Ioi 1)) :
    IntegrableOn (fun x : ℝ => Real.log x ^ n * (x ^ (-s₀ - 1 / 2) * h x)) (Ioi 1) := by
  refine Integrable.mono' (Integrable.norm hi) ?_ ?_
  · exact ((Real.measurable_log.pow_const n).aestronglyMeasurable).mul
      (((measurable_id.pow_const _).aestronglyMeasurable).mul hh)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : (1 : ℝ) < x := hx
    have hx0 : (0 : ℝ) < x := lt_trans zero_lt_one hx1
    rw [norm_tailFun_vendored _ _ hx0, Complex.ofReal_re, Real.norm_eq_abs]
    simp only [logPow, abs_mul, abs_pow, abs_neg]
    rw [abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
    exact le_of_eq (by ring)

/-! ## Holomorphy (A2) -/

theorem hasDerivAt_tailFun_vendored (h : ℝ → ℝ) {x : ℝ} (hx : 0 < x) (s : ℂ) :
    HasDerivAt (fun z : ℂ => tailFun h z x) (tailFun (fun y => -Real.log y * h y) s x) s := by
  have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hinner : HasDerivAt (fun z : ℂ => -z - (1 / 2 : ℂ)) (-1) s :=
    (hasDerivAt_id' s).neg.sub_const _
  have hcomp : HasDerivAt (fun z : ℂ => (x : ℂ) ^ (-z - (1 / 2 : ℂ)))
      ((x : ℂ) ^ (-s - (1 / 2 : ℂ)) * Complex.log (x : ℂ) * (-1)) s := by
    exact hinner.const_cpow (Or.inl hx')
  have hmul := hcomp.mul_const ((h x : ℝ) : ℂ)
  have heq : tailFun (fun y => -Real.log y * h y) s x =
      (x : ℂ) ^ (-s - (1 / 2 : ℂ)) * Complex.log (x : ℂ) * (-1) * ((h x : ℝ) : ℂ) := by
    show (x : ℂ) ^ (-s - (1 / 2 : ℂ)) * (((-Real.log x * h x : ℝ)) : ℂ) = _
    rw [← Complex.ofReal_log hx.le]
    push_cast
    ring
  rw [heq]
  exact hmul

theorem hasDerivAt_tailMellin_vendored (h : ℝ → ℝ) (b : ℝ)
    (hh : AEStronglyMeasurable h (volume.restrict (Ioi (1 : ℝ))))
    (hint : ∀ s : ℂ, b < s.re → IntegrableOn (tailFun h s) (Ioi 1))
    {s₀ : ℂ} (hs₀ : b < s₀.re) :
    HasDerivAt (tailMellin h) (tailMellin (fun y => -Real.log y * h y) s₀) s₀ := by
  obtain ⟨ε, hε, hεb⟩ : ∃ ε : ℝ, 0 < ε ∧ b < s₀.re - ε :=
    ⟨(s₀.re - b) / 2, by linarith, by linarith⟩
  have hlogint := integrableOn_logWeight_vendored h b hh hint
  have hmeas : ∀ᶠ z in 𝓝 s₀,
      AEStronglyMeasurable (fun x => tailFun h z x) (volume.restrict (Ioi (1 : ℝ))) :=
    Eventually.of_forall (fun z => aesm_tailFun_vendored h hh z)
  have hmeas' : AEStronglyMeasurable (fun x => tailFun (fun y => -Real.log y * h y) s₀ x)
      (volume.restrict (Ioi (1 : ℝ))) :=
    aesm_tailFun_vendored _ (aesm_logWeight_vendored h hh) s₀
  have hbound : ∀ᵐ x ∂(volume.restrict (Ioi (1 : ℝ))), ∀ z ∈ Metric.ball s₀ ε,
      ‖tailFun (fun y => -Real.log y * h y) z x‖ ≤
        ‖tailFun (fun y => -Real.log y * h y) ((s₀.re - ε : ℝ) : ℂ) x‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    intro z hz
    have hx1 : (1 : ℝ) < x := hx
    have hx0 : (0 : ℝ) < x := lt_trans zero_lt_one hx1
    rw [norm_tailFun_vendored _ z hx0, norm_tailFun_vendored _ _ hx0, Complex.ofReal_re]
    have hre : s₀.re - ε ≤ z.re := by
      have hd : ‖z - s₀‖ < ε := by
        have h0 := Metric.mem_ball.mp hz
        rwa [Complex.dist_eq] at h0
      have h1 := Complex.abs_re_le_norm (z - s₀)
      rw [Complex.sub_re] at h1
      have h3 := neg_abs_le (z.re - s₀.re)
      linarith
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)) (abs_nonneg _)
  have hbint : Integrable
      (fun x => ‖tailFun (fun y => -Real.log y * h y) ((s₀.re - ε : ℝ) : ℂ) x‖)
      (volume.restrict (Ioi (1 : ℝ))) :=
    Integrable.norm (hlogint _ (by rw [Complex.ofReal_re]; exact hεb))
  have hdiff : ∀ᵐ x ∂(volume.restrict (Ioi (1 : ℝ))), ∀ z ∈ Metric.ball s₀ ε,
      HasDerivAt (fun w => tailFun h w x) (tailFun (fun y => -Real.log y * h y) z x) z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    intro z _
    have hx1 : (1 : ℝ) < x := hx
    exact hasDerivAt_tailFun_vendored h (lt_trans zero_lt_one hx1) z
  -- UNCERTAIN: named implicit arguments `μ`, `F`, `F'` of the pinned lemma.
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (1 : ℝ)))
    (F := fun z x => tailFun h z x)
    (F' := fun z x => tailFun (fun y => -Real.log y * h y) z x)
    (Metric.ball_mem_nhds s₀ hε) hmeas (hint s₀ hs₀) hmeas' hbound hbint hdiff
  exact key.2

theorem differentiableOn_tailMellin_of_integrable_vendored
    (h : ℝ → ℝ) (b : ℝ)
    (hloc : MeasureTheory.LocallyIntegrableOn h (Set.Ioi 1))
    (hint : ∀ s : ℂ, b < s.re → MeasureTheory.IntegrableOn
      (fun x : ℝ => (x : ℂ) ^ (-s - (1 / 2 : ℂ)) * (h x : ℂ))
      (Set.Ioi 1)) :
    DifferentiableOn ℂ (tailMellin h) {s : ℂ | b < s.re} := by
  intro s hs
  exact (hasDerivAt_tailMellin_vendored h b hloc.aestronglyMeasurable hint hs).differentiableAt
    |>.differentiableWithinAt

/-! ## Iterated derivatives -/

theorem iteratedDeriv_tailMellin_vendored (h : ℝ → ℝ) (b : ℝ)
    (hh : AEStronglyMeasurable h (volume.restrict (Ioi (1 : ℝ))))
    (hint : ∀ s : ℂ, b < s.re → IntegrableOn (tailFun h s) (Ioi 1)) :
    ∀ n : ℕ, ∀ s : ℂ, b < s.re →
      iteratedDeriv n (tailMellin h) s = tailMellin (logPow h n) s := by
  intro n
  induction n with
  | zero => intro s _; rw [iteratedDeriv_zero, logPow_zero_vendored]
  | succ n ih =>
    intro s hs
    have hopen : IsOpen {z : ℂ | b < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hev : iteratedDeriv n (tailMellin h) =ᶠ[𝓝 s] tailMellin (logPow h n) := by
      filter_upwards [hopen.mem_nhds hs] with z hz using ih z hz
    have hd := hasDerivAt_tailMellin_vendored (logPow h n) b (aesm_logPow_vendored h hh n)
      (hint_logPow_vendored h b hh hint n) hs
    rw [← logPow_succ_vendored] at hd
    rw [iteratedDeriv_succ]
    exact (hd.congr_of_eventuallyEq hev).deriv

theorem iteratedDeriv_eqOn_of_eqOn_vendored {f g : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V)
    (hfg : Set.EqOn f g V) :
    ∀ n : ℕ, Set.EqOn (iteratedDeriv n f) (iteratedDeriv n g) V := by
  intro n
  induction n with
  | zero =>
    intro z hz
    simp only [iteratedDeriv_zero]
    exact hfg hz
  | succ n ih =>
    intro z hz
    have hev : iteratedDeriv n f =ᶠ[𝓝 z] iteratedDeriv n g := by
      filter_upwards [hV.mem_nhds hz] with w hw using ih hw
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    exact hev.deriv_eq

/-! ## Series and Tonelli -/

theorem hasSum_exp_real_vendored (u : ℝ) :
    HasSum (fun n : ℕ => u ^ n / (n.factorial : ℝ)) (Real.exp u) := by
  -- Pinned: `Real.exp_eq_exp_ℝ : Real.exp = NormedSpace.exp`,
  -- `NormedSpace.expSeries_div_hasSum_exp (x : 𝔸)`.
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp u

theorem hasSum_momentTerm_vendored (h : ℝ → ℝ) (s₀ t : ℝ) {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ => momentTerm h s₀ t n x) (x ^ (-(s₀ - t) - 1 / 2) * h x) := by
  have hE := (hasSum_exp_real_vendored (t * Real.log x)).mul_right (x ^ (-s₀ - 1 / 2) * h x)
  have hfun : (fun n : ℕ => momentTerm h s₀ t n x) =
      fun n : ℕ => (t * Real.log x) ^ n / (n.factorial : ℝ) * (x ^ (-s₀ - 1 / 2) * h x) := by
    funext n
    simp only [momentTerm]
    rw [mul_pow]
    ring
  have hval : x ^ (-(s₀ - t) - 1 / 2) * h x =
      Real.exp (t * Real.log x) * (x ^ (-s₀ - 1 / 2) * h x) := by
    rw [(by ring : -(s₀ - t) - 1 / 2 = (-s₀ - 1 / 2) + t), Real.rpow_add hx,
      Real.rpow_def_of_pos hx t, mul_comm (Real.log x) t]
    ring
  rw [hfun, hval]
  exact hE

theorem integral_momentTerm_vendored (h : ℝ → ℝ) (s₀ t : ℝ) (n : ℕ) :
    ∫ x in Ioi (1 : ℝ), momentTerm h s₀ t n x =
      t ^ n / (n.factorial : ℝ) *
        ∫ x in Ioi (1 : ℝ), Real.log x ^ n * (x ^ (-s₀ - 1 / 2) * h x) := by
  simp only [momentTerm]
  rw [integral_const_mul]

theorem integrableOn_real_of_summable_moments_vendored (h : ℝ → ℝ)
    (hh : AEStronglyMeasurable h (volume.restrict (Ioi (1 : ℝ))))
    (hpos : ∀ x : ℝ, 1 < x → 0 ≤ h x) {s₀ t : ℝ} (ht : 0 ≤ t)
    (hmom : ∀ n : ℕ, IntegrableOn
      (fun x : ℝ => Real.log x ^ n * (x ^ (-s₀ - 1 / 2) * h x)) (Ioi 1))
    (hsum : Summable (fun n : ℕ => ∫ x in Ioi (1 : ℝ), momentTerm h s₀ t n x)) :
    IntegrableOn (fun x : ℝ => x ^ (-(s₀ - t) - 1 / 2) * h x) (Ioi 1) := by
  have hterm_int : ∀ n : ℕ, Integrable (momentTerm h s₀ t n) (volume.restrict (Ioi (1 : ℝ))) :=
    fun n => Integrable.const_mul (hmom n) (t ^ n / (n.factorial : ℝ))
  have hterm_pt : ∀ n : ℕ, ∀ x : ℝ, 1 < x → 0 ≤ momentTerm h s₀ t n x := by
    intro n x hx1
    have hx0 : 0 < x := by linarith
    simp only [momentTerm]
    exact mul_nonneg (div_nonneg (pow_nonneg ht n) (Nat.cast_nonneg _))
      (mul_nonneg (pow_nonneg (Real.log_nonneg hx1.le) n)
        (mul_nonneg (Real.rpow_pos_of_pos hx0 _).le (hpos x hx1)))
  have hterm_nn : ∀ n : ℕ, 0 ≤ᵐ[volume.restrict (Ioi (1 : ℝ))] momentTerm h s₀ t n := by
    intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact hterm_pt n x hx
  have hg_meas : AEStronglyMeasurable (fun x : ℝ => x ^ (-(s₀ - t) - 1 / 2) * h x)
      (volume.restrict (Ioi (1 : ℝ))) :=
    ((measurable_id.pow_const _).aestronglyMeasurable).mul hh
  have hg_nn : 0 ≤ᵐ[volume.restrict (Ioi (1 : ℝ))]
      (fun x : ℝ => x ^ (-(s₀ - t) - 1 / 2) * h x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : (1 : ℝ) < x := hx
    exact mul_nonneg (Real.rpow_pos_of_pos (lt_trans zero_lt_one hx1) _).le (hpos x hx1)
  have hpt : ∀ᵐ x ∂(volume.restrict (Ioi (1 : ℝ))),
      ENNReal.ofReal (x ^ (-(s₀ - t) - 1 / 2) * h x) =
        ∑' n : ℕ, ENNReal.ofReal (momentTerm h s₀ t n x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : (1 : ℝ) < x := hx
    have hs := hasSum_momentTerm_vendored h s₀ t (lt_trans zero_lt_one hx1)
    rw [← hs.tsum_eq]
    exact ENNReal.ofReal_tsum_of_nonneg (fun n => hterm_pt n x hx1) hs.summable
  refine ⟨hg_meas, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal hg_nn]
  calc ∫⁻ x in Ioi (1 : ℝ), ENNReal.ofReal (x ^ (-(s₀ - t) - 1 / 2) * h x)
      = ∫⁻ x in Ioi (1 : ℝ), ∑' n : ℕ, ENNReal.ofReal (momentTerm h s₀ t n x) :=
        lintegral_congr_ae hpt
    _ = ∑' n : ℕ, ∫⁻ x in Ioi (1 : ℝ), ENNReal.ofReal (momentTerm h s₀ t n x) :=
        lintegral_tsum (fun n => (hterm_int n).aemeasurable.ennreal_ofReal)
    _ = ∑' n : ℕ, ENNReal.ofReal (∫ x in Ioi (1 : ℝ), momentTerm h s₀ t n x) :=
        tsum_congr fun n =>
          (ofReal_integral_eq_lintegral_ofReal (hterm_int n) (hterm_nn n)).symm
    _ = ENNReal.ofReal (∑' n : ℕ, ∫ x in Ioi (1 : ℝ), momentTerm h s₀ t n x) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg_of_ae (hterm_nn n)) hsum).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

theorem tailMellin_logPow_real_vendored (h : ℝ → ℝ) (n : ℕ) (s₀ : ℝ) :
    tailMellin (logPow h n) (s₀ : ℂ) =
      (((-1) ^ n * ∫ x in Ioi (1 : ℝ), Real.log x ^ n * (x ^ (-s₀ - 1 / 2) * h x) : ℝ) : ℂ) := by
  have hexp : (-(s₀ : ℂ) - (1 / 2 : ℂ)) = ((-s₀ - 1 / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  have hpt : ∀ x ∈ Ioi (1 : ℝ),
      (x : ℂ) ^ (-(s₀ : ℂ) - (1 / 2 : ℂ)) * ((logPow h n x : ℝ) : ℂ) =
        (((-1) ^ n * (Real.log x ^ n * (x ^ (-s₀ - 1 / 2) * h x)) : ℝ) : ℂ) := by
    intro x hx
    have hx1 : (1 : ℝ) < x := hx
    have hx0 : (0 : ℝ) < x := lt_trans zero_lt_one hx1
    rw [hexp, ← Complex.ofReal_cpow hx0.le, ← Complex.ofReal_mul]
    congr 1
    simp only [logPow]
    rw [neg_pow]
    ring
  have hae : (fun x : ℝ => (x : ℂ) ^ (-(s₀ : ℂ) - (1 / 2 : ℂ)) * ((logPow h n x : ℝ) : ℂ))
      =ᵐ[volume.restrict (Ioi (1 : ℝ))]
      (fun x : ℝ => (((-1) ^ n * (Real.log x ^ n * (x ^ (-s₀ - 1 / 2) * h x)) : ℝ) : ℂ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact hpt x hx
  calc tailMellin (logPow h n) (s₀ : ℂ)
      = ∫ x in Ioi (1 : ℝ),
          (((-1) ^ n * (Real.log x ^ n * (x ^ (-s₀ - 1 / 2) * h x)) : ℝ) : ℂ) :=
        integral_congr_ae hae
    _ = ((∫ x in Ioi (1 : ℝ), (-1) ^ n * (Real.log x ^ n * (x ^ (-s₀ - 1 / 2) * h x)) : ℝ) : ℂ) :=
        integral_complex_ofReal
    _ = _ := by rw [integral_const_mul]

theorem taylor_coeff_algebra_vendored (t m : ℝ) (n : ℕ) :
    ((n.factorial : ℂ))⁻¹ * ((-(t : ℂ)) ^ n * (((-1) ^ n * m : ℝ) : ℂ)) =
      ((t ^ n / (n.factorial : ℝ) * m : ℝ) : ℂ) := by
  have h1 : (-(t : ℂ)) ^ n * (-1) ^ n = (t : ℂ) ^ n := by
    rw [← mul_pow]
    congr 1
    ring
  -- UNCERTAIN: exact push_cast normal form.
  push_cast
  rw [div_eq_mul_inv, ← h1]
  ring

/-! ## The Taylor/nonnegative-moment step -/

theorem taylor_step_vendored (h : ℝ → ℝ) (hh : AEStronglyMeasurable h (volume.restrict (Ioi (1 : ℝ))))
    (hpos : ∀ x : ℝ, 1 < x → 0 ≤ h x) {c ρ : ℝ} (hρ : 0 < ρ)
    (hint : ∀ s : ℂ, c < s.re → IntegrableOn (tailFun h s) (Ioi 1))
    {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (Metric.ball (c : ℂ) ρ))
    (hGT : ∀ z ∈ Metric.ball (c : ℂ) ρ, c < z.re → G z = tailMellin h z) :
    IntegrableOn (tailFun h ((c - ρ / 8 : ℝ) : ℂ)) (Ioi 1) := by
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℝ, s₀ = c + ρ / 4 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 3 * ρ / 8 := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; linarith
  have hs₀re : c < ((s₀ : ℂ)).re := by rw [Complex.ofReal_re, hs₀]; linarith
  have hd₀ : dist (s₀ : ℂ) (c : ℂ) = ρ / 4 := by
    rw [dist_ofReal_ofReal_vendored, hs₀, show c + ρ / 4 - c = ρ / 4 by ring]
    exact abs_of_pos (by linarith)
  have hball : Metric.ball (s₀ : ℂ) (ρ / 2) ⊆ Metric.ball (c : ℂ) ρ := by
    intro z hz
    rw [Metric.mem_ball] at hz ⊢
    linarith [dist_triangle z (s₀ : ℂ) (c : ℂ)]
  have hGs : DifferentiableOn ℂ G (Metric.ball (s₀ : ℂ) (ρ / 2)) := hG.mono hball
  have hVo : IsOpen (Metric.ball (c : ℂ) ρ ∩ {z : ℂ | c < z.re}) :=
    Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
  have hEq : Set.EqOn G (tailMellin h) (Metric.ball (c : ℂ) ρ ∩ {z : ℂ | c < z.re}) :=
    fun z hz => hGT z hz.1 hz.2
  have hs₀V : (s₀ : ℂ) ∈ Metric.ball (c : ℂ) ρ ∩ {z : ℂ | c < z.re} := by
    refine ⟨?_, hs₀re⟩
    rw [Metric.mem_ball, hd₀]
    linarith
  have hiter : ∀ n : ℕ, iteratedDeriv n G (s₀ : ℂ) = tailMellin (logPow h n) (s₀ : ℂ) := by
    intro n
    rw [iteratedDeriv_eqOn_of_eqOn_vendored hVo hEq n hs₀V]
    exact iteratedDeriv_tailMellin_vendored h c hh hint n (s₀ : ℂ) hs₀re
  have hz : ((c - ρ / 8 : ℝ) : ℂ) ∈ Metric.ball (s₀ : ℂ) (ρ / 2) := by
    rw [Metric.mem_ball, dist_ofReal_ofReal_vendored, hs₀,
      show c - ρ / 8 - (c + ρ / 4) = -(3 * ρ / 8) by ring, abs_neg,
      abs_of_pos (show (0 : ℝ) < 3 * ρ / 8 by linarith)]
    linarith
  -- Pinned signature: radius `r : ℝ`, `hf` and `hz` explicit.
  have hT := Complex.hasSum_taylorSeries_on_ball hGs hz
  have hterm : ∀ n : ℕ,
      ((n.factorial : ℂ))⁻¹ • (((c - ρ / 8 : ℝ) : ℂ) - (s₀ : ℂ)) ^ n •
          iteratedDeriv n G (s₀ : ℂ) =
        (((∫ x in Ioi (1 : ℝ), momentTerm h s₀ t n x) : ℝ) : ℂ) := by
    intro n
    have hdiff : ((c - ρ / 8 : ℝ) : ℂ) - (s₀ : ℂ) = -((t : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sub, ← Complex.ofReal_neg, hs₀, ht]
      congr 1
      ring
    rw [hiter n, tailMellin_logPow_real_vendored h n s₀, hdiff, integral_momentTerm_vendored]
    simp only [smul_eq_mul]
    exact taylor_coeff_algebra_vendored t _ n
  have hsumC : Summable (fun n : ℕ => (((∫ x in Ioi (1 : ℝ), momentTerm h s₀ t n x) : ℝ) : ℂ)) :=
    hT.summable.congr hterm
  have hsumR : Summable (fun n : ℕ => ∫ x in Ioi (1 : ℝ), momentTerm h s₀ t n x) :=
    Complex.summable_ofReal.mp hsumC
  have hmom : ∀ n : ℕ, IntegrableOn
      (fun x : ℝ => Real.log x ^ n * (x ^ (-s₀ - 1 / 2) * h x)) (Ioi 1) := fun n =>
    integrableOn_moment_vendored h hh n s₀ (hint_logPow_vendored h c hh hint n (s₀ : ℂ) hs₀re)
  have hreal := integrableOn_real_of_summable_moments_vendored h hh hpos ht0 hmom hsumR
  have hst : s₀ - t = c - ρ / 8 := by rw [hs₀, ht]; ring
  rw [hst] at hreal
  exact integrableOn_tailFun_of_real_vendored h hh hreal

/-! ## Supplier A1 -/

theorem nonnegative_mellin_integrable_of_entire_relation_vendored
    (h : ℝ → ℝ) (P Q : ℂ → ℂ) (b r0 : ℝ)
    (hloc : MeasureTheory.LocallyIntegrableOn h (Set.Ioi 1))
    (hpos : ∀ x : ℝ, 1 < x → 0 ≤ h x)
    (hP : Differentiable ℂ P) (hQ : Differentiable ℂ Q)
    (hnz : ∀ r : ℝ, b < r → P (r : ℂ) ≠ 0)
    (hinit : MeasureTheory.IntegrableOn
      (fun x : ℝ => (x : ℂ) ^ (-(r0 : ℂ) - (1 / 2 : ℂ)) * (h x : ℂ))
      (Set.Ioi 1))
    (hrel : ∀ s : ℂ, max b r0 < s.re →
      P s * tailMellin h s = Q s) :
    ∀ s : ℂ, b < s.re → MeasureTheory.IntegrableOn
      (fun x : ℝ => (x : ℂ) ^ (-s - (1 / 2 : ℂ)) * (h x : ℂ))
      (Set.Ioi 1) := by
  have hh : AEStronglyMeasurable h (volume.restrict (Ioi (1 : ℝ))) := hloc.aestronglyMeasurable
  intro s₁ hs₁b
  by_contra hs₁
  -- The real convergence set of the upper ray.
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, S = {σ : ℝ | IntegrableOn (tailFun h (σ : ℂ)) (Ioi 1)} :=
    ⟨_, rfl⟩
  have memS : ∀ σ : ℝ, σ ∈ S ↔ IntegrableOn (tailFun h (σ : ℂ)) (Ioi 1) := by
    intro σ
    simp only [hS, Set.mem_setOf_eq]
  have hr0S : r0 ∈ S := (memS r0).mpr hinit
  have hlb : ∀ σ ∈ S, s₁.re < σ := by
    intro σ hσ
    by_contra hle
    exact hs₁ (integrableOn_tailFun_mono_vendored h hh (s := (σ : ℂ)) (s' := s₁) ((memS σ).mp hσ)
      (by rw [Complex.ofReal_re]; exact not_lt.mp hle))
  have hBdd : BddBelow S := ⟨s₁.re, fun σ hσ => (hlb σ hσ).le⟩
  have hSne : S.Nonempty := ⟨r0, hr0S⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = sInf S := ⟨_, rfl⟩
  have hbc : b < c := by
    rw [hc]
    exact lt_of_lt_of_le hs₁b (le_csInf hSne fun σ hσ => (hlb σ hσ).le)
  have hupper : ∀ s : ℂ, c < s.re → IntegrableOn (tailFun h s) (Ioi 1) := by
    intro s hs
    obtain ⟨σ, hσS, hσs⟩ := exists_lt_of_csInf_lt hSne (by rw [← hc]; exact hs)
    exact integrableOn_tailFun_mono_vendored h hh (s := (σ : ℂ)) (s' := s) ((memS σ).mp hσS)
      (by rw [Complex.ofReal_re]; exact hσs.le)
  -- Holomorphy on the convergence half-plane (A2).
  have hholo : DifferentiableOn ℂ (tailMellin h) {z : ℂ | c < z.re} :=
    differentiableOn_tailMellin_of_integrable_vendored h c hloc hupper
  -- Identity theorem on the convex half-plane.
  have hUo : IsOpen {z : ℂ | c < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected {z : ℂ | c < z.re} := (convex_halfSpace_re_gt c).isPreconnected
  have ha1 : AnalyticOnNhd ℂ (fun z => P z * tailMellin h z) {z : ℂ | c < z.re} :=
    (hP.differentiableOn.mul hholo).analyticOnNhd hUo
  have ha2 : AnalyticOnNhd ℂ Q {z : ℂ | c < z.re} := hQ.differentiableOn.analyticOnNhd hUo
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = max (max b r0) c + 1 := ⟨_, rfl⟩
  have hmU : (m : ℂ) ∈ {z : ℂ | c < z.re} := by
    show c < (m : ℂ).re
    rw [Complex.ofReal_re, hm]
    linarith [le_max_right (max b r0) c]
  have hWo : IsOpen {z : ℂ | max b r0 < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hmW : (m : ℂ) ∈ {z : ℂ | max b r0 < z.re} := by
    show max b r0 < (m : ℂ).re
    rw [Complex.ofReal_re, hm]
    linarith [le_max_left (max b r0) c]
  have hev : (fun z => P z * tailMellin h z) =ᶠ[𝓝 (m : ℂ)] Q := by
    filter_upwards [hWo.mem_nhds hmW] with z hz using hrel z hz
  have hEqU : Set.EqOn (fun z => P z * tailMellin h z) Q {z : ℂ | c < z.re} :=
    ha1.eqOn_of_preconnected_of_eventuallyEq ha2 hUc hmU hev
  -- `P c ≠ 0`, hence `P ≠ 0` on a ball around `c`.
  have hPc : P (c : ℂ) ≠ 0 := hnz c hbc
  have hPev : ∀ᶠ z in 𝓝 (c : ℂ), P z ≠ 0 := hP.continuous.continuousAt.eventually_ne hPc
  obtain ⟨ρ, hρ, hρP⟩ := Metric.eventually_nhds_iff_ball.mp hPev
  have hG : DifferentiableOn ℂ (fun z => Q z / P z) (Metric.ball (c : ℂ) ρ) :=
    hQ.differentiableOn.div hP.differentiableOn (fun z hz => hρP z hz)
  have hGT : ∀ z ∈ Metric.ball (c : ℂ) ρ, c < z.re → Q z / P z = tailMellin h z := by
    intro z hz hzre
    have hPz : P z ≠ 0 := hρP z hz
    have he : P z * tailMellin h z = Q z := hEqU (show z ∈ {z : ℂ | c < z.re} from hzre)
    rw [div_eq_iff hPz, ← he, mul_comm]
  -- The Taylor/nonnegative-moment step contradicts the abscissa.
  have hlow := taylor_step_vendored h hh hpos hρ hupper hG hGT
  have hmem : c - ρ / 8 ∈ S := (memS _).mpr hlow
  have hle : sInf S ≤ c - ρ / 8 := csInf_le hBdd hmem
  rw [← hc] at hle
  linarith

end DesertTargetAudit.V305
