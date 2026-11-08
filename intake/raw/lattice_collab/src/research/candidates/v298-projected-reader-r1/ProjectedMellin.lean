import ProjectedContinuum
import OriginalMellinRH

/-!
Actual projected-reader Mellin development. The hypotheses below retain every
positive epsilon in `ProjectedTwoWidthBound`. The finite correction uses the
literal positive integers below the width, including the n = 1 compensation.
This development source is checked by bounded compilation. Integrated axiom
audit and independent intended-object review remain required for release.
-/

noncomputable section
open Complex Filter Topology Set MeasureTheory Asymptotics

namespace DesertTargetAudit.V298.Mellin
open Continuum

/-- Zero below the fixed Mellin cutoff, without changing the actual reader. -/
def cutY (w x : ℝ) : ℂ := if 1 < x then (Y x w : ℂ) else 0

def mellinReader (w : ℝ) (s : ℂ) : ℂ :=
  mellin (cutY w) ((1 / 2 : ℂ) - s)

/-- The actual integral multiplier, kept local until the independent
denominator-cleared dictionary module is available. -/
def integralMultiplier (w : ℝ) (z : ℂ) : ℂ :=
  ∫ u in (1 : ℝ)..w, (kappa w u : ℂ) * (u : ℂ) ^ z

/-- Every endpoint term below w; in particular the n = 1 term is present. -/
def correction (w : ℝ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Ico 1 ⌈w⌉₊,
    (V282.f n : ℂ) * (n : ℂ) ^ (-s) *
      ∫ u in (n : ℝ)..w, (kappa w u : ℂ) * (u : ℂ) ^ (s - 1)

def productContinuation (w : ℝ) (s : ℂ) : ℂ :=
  mellinReader w s + correction w s

theorem cutY_eq_zero {w x : ℝ} (hx : x ≤ 1) : cutY w x = 0 := by
  simp [cutY, not_lt.mpr hx]

theorem cutY_eq {w x : ℝ} (hx : 1 < x) : cutY w x = (Y x w : ℂ) := by
  simp [cutY, hx]

/-- The explicit error from the actual continuum comparison is uniformly
bounded on the stated range; no epsilon is consumed by this step. -/
theorem reader_error_bounded {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    |Dtilde x w V282.f - Y x w| ≤ 16 * Ckappa w := by
  have hx0 : 0 < x := by linarith
  have hs : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr (by linarith)
  have hs0 : 0 < Real.sqrt x := by linarith
  have hC := Ckappa_nonneg hw
  have hl4 : Real.log 4 ≤ 3 := by
    convert Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4) using 1
    norm_num
  have hls := Real.log_le_sub_one_of_pos hs0
  rw [Real.log_sqrt hx0.le] at hls
  have hlog : 1 + Real.log (4 * x) ≤ 4 * Real.sqrt x := by
    rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hx0.ne']
    linarith
  calc
    _ ≤ 4 * Ckappa w * (1 + Real.log (4 * x)) / Real.sqrt x :=
      actual_reader_error hx hw
    _ ≤ 4 * Ckappa w * (4 * Real.sqrt x) / Real.sqrt x :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 4 * Ckappa w)) hs0.le
    _ = 16 * Ckappa w := by field_simp; ring

/-- The literal two-width hypothesis supplies each width separately. -/
theorem projected_bound_at_width (h : ProjectedTwoWidthBound) {ε w : ℝ}
    (hε : 0 < ε) (hw : w = 2 ∨ w = 4) :
    ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → |Dtilde x w V282.f| ≤ C * x ^ ε := by
  obtain ⟨C, X0, hC⟩ := h ε hε
  refine ⟨C, X0, fun x hx => ?_⟩
  rcases hw with rfl | rfl
  · exact (le_add_of_nonneg_right (abs_nonneg _)).trans (hC x hx)
  · exact (le_add_of_nonneg_left (abs_nonneg _)).trans (hC x hx)

/-- All positive epsilon exponents transfer to the actual continuum reader. -/
theorem Y_isBigO_rpow (h : ProjectedTwoWidthBound) {w ε : ℝ}
    (hw : w = 2 ∨ w = 4) (hε : 0 < ε) :
    (fun x => Y x w) =O[atTop] (fun x : ℝ => x ^ ε) := by
  obtain ⟨C, X0, hC⟩ := projected_bound_at_width h hε hw
  have hK := Ckappa_nonneg hw
  apply IsBigO.of_bound (C + 16 * Ckappa w)
  filter_upwards [eventually_ge_atTop (max X0 256)] with x hx
  have hxX : X0 ≤ x := (le_max_left _ _).trans hx
  have hx256 : 256 ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 ≤ x := by linarith
  have hp : 1 ≤ x ^ ε := Real.one_le_rpow (by linarith) hε.le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0 _)]
  calc
    |Y x w| ≤ |Dtilde x w V282.f| + |Dtilde x w V282.f - Y x w| := by
      have ht := abs_add_le (Dtilde x w V282.f) (Y x w - Dtilde x w V282.f)
      rw [show Dtilde x w V282.f + (Y x w - Dtilde x w V282.f) = Y x w by ring,
        abs_sub_comm (Y x w)] at ht
      exact ht
    _ ≤ C * x ^ ε + 16 * Ckappa w :=
      add_le_add (hC x hxX) (reader_error_bounded hx256 hw)
    _ ≤ C * x ^ ε + (16 * Ckappa w) * x ^ ε := by
      exact add_le_add le_rfl
        (le_mul_of_one_le_right (show 0 ≤ 16 * Ckappa w by positivity) hp)
    _ = (C + 16 * Ckappa w) * x ^ ε := by ring

theorem cutY_isBigO_rpow (h : ProjectedTwoWidthBound) {w ε : ℝ}
    (hw : w = 2 ∨ w = 4) (hε : 0 < ε) :
    cutY w =O[atTop] (fun x : ℝ => x ^ ε) := by
  obtain ⟨C, hC⟩ := isBigO_iff.mp (Y_isBigO_rpow h hw hε)
  apply IsBigO.of_bound C
  filter_upwards [hC, eventually_gt_atTop 1] with x hCx hx
  simpa [cutY, hx] using hCx

theorem cutY_isBigO_zero (w b : ℝ) :
    cutY w =O[𝓝[>] 0] (fun x : ℝ => x ^ (-b)) := by
  refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with x hx
  exact (cutY_eq_zero hx.2.le).symm

theorem continuousOn_kappa (w : ℝ) : ContinuousOn (kappa w) (Ioi 0) := by
  intro u hu
  have hu0 : u ≠ 0 := ne_of_gt hu
  have hsu : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
  exact ((continuousWithinAt_const.div continuousWithinAt_id hu0).sub
    (continuousWithinAt_const.div Real.continuous_sqrt.continuousWithinAt hsu)).sub
    (continuousWithinAt_const.mul
      ((Real.continuousAt_log hu0).continuousWithinAt.sub continuousWithinAt_const))

theorem measurable_Y (w : ℝ) : Measurable (fun x => Y x w) := by
  have hsum : Measurable (fun p : (ℕ × ℕ) × ℝ =>
      ∑ n ∈ Finset.Ico p.1.1 p.1.2, V282.f n * kappa w ((n : ℝ) / p.2)) := by
    apply measurable_from_prod_countable_right
    intro q
    change Measurable (fun y : ℝ =>
      ∑ n ∈ Finset.Ico q.1 q.2, V282.f n * kappa w ((n : ℝ) / y))
    apply Finset.measurable_fun_sum
    intro n _
    unfold kappa
    fun_prop
  have hind : Measurable (fun x : ℝ => ((⌈x⌉₊, ⌈w * x⌉₊), x)) := by fun_prop
  have h := hsum.comp hind
  change Measurable (fun x : ℝ => (1 / Real.sqrt x) *
    ∑ n ∈ Finset.Ico ⌈x⌉₊ ⌈w * x⌉₊, V282.f n * kappa w ((n : ℝ) / x))
  exact (by fun_prop : Measurable (fun x : ℝ => 1 / Real.sqrt x)).mul h

theorem measurable_cutY (w : ℝ) : Measurable (cutY w) := by
  exact Measurable.ite measurableSet_Ioi
    (Complex.measurable_ofReal.comp (measurable_Y w)) measurable_const

theorem exists_kappa_bound {w : ℝ} (_hw : 1 ≤ w) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u ∈ Icc (1 : ℝ) w, |kappa w u| ≤ K := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuousOn_kappa w).mono (fun u hu => lt_of_lt_of_le zero_lt_one hu.1))
  refine ⟨max K 0, le_max_right _ _, fun u hu => ?_⟩
  simpa only [Real.norm_eq_abs] using (hK u hu).trans (le_max_left _ _)

/-- A finite uniform bound on every upper-bounded part of the cutoff reader. -/
theorem cutY_bound {w : ℝ} (hw : 1 ≤ w) (R : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, x ≤ R → ‖cutY w x‖ ≤ B := by
  obtain ⟨K, hK, hk⟩ := exists_kappa_bound hw
  let N : ℕ := ⌈w * R⌉₊
  let B : ℝ := ∑ n ∈ Finset.range N, |V282.f n| * K
  have hB : 0 ≤ B := Finset.sum_nonneg (fun n _ => mul_nonneg (abs_nonneg _) hK)
  refine ⟨B, hB, fun x hxR => ?_⟩
  by_cases hx : 1 < x
  · rw [cutY_eq hx, Complex.norm_real, Real.norm_eq_abs, Y, abs_mul]
    have hx0 : 0 < x := by linarith
    have hs : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx.le
    have hfac : |1 / Real.sqrt x| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      exact (div_le_one (by positivity : 0 < Real.sqrt x)).mpr hs
    have hsub : V282.blk x w ⊆ Finset.range N := by
      intro n hn
      apply Finset.mem_range.mpr
      apply Nat.lt_ceil.mpr
      exact ((V282.mem_blk x w n).mp hn).2.trans_le
        (mul_le_mul_of_nonneg_left hxR (by linarith))
    calc
      _ ≤ 1 * |∑ n ∈ V282.blk x w, V282.f n * kappa w ((n : ℝ) / x)| :=
        mul_le_mul_of_nonneg_right hfac (abs_nonneg _)
      _ ≤ ∑ n ∈ V282.blk x w, |V282.f n| * K := by
        rw [one_mul]
        apply (Finset.abs_sum_le_sum_abs _ _).trans
        apply Finset.sum_le_sum
        intro n hn
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (hk _ ⟨(block_ratio_bounds hx0 hn).1, (block_ratio_bounds hx0 hn).2.le⟩)
          (abs_nonneg _)
      _ ≤ B := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun n _ _ => mul_nonneg (abs_nonneg _) hK)
  · simpa [cutY, hx] using hB

theorem locallyIntegrable_cutY {w : ℝ} (hw : 1 ≤ w) : LocallyIntegrable (cutY w) := by
  intro x
  obtain ⟨B, _, hB⟩ := cutY_bound hw (x + 1)
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos, ?_⟩
  refine Measure.integrableOn_of_bounded (M := B) ?_
    (measurable_cutY w).aestronglyMeasurable ?_
  · rw [Real.volume_ball]
    exact ENNReal.ofReal_ne_top
  · apply ae_restrict_of_forall_mem measurableSet_ball
    intro y hy
    apply hB
    have ht := Metric.mem_ball.mp hy
    rw [Real.dist_eq] at ht
    linarith [(abs_lt.mp ht).2]

theorem differentiableAt_mellinReader (h : ProjectedTwoWidthBound) {w : ℝ}
    (hw : w = 2 ∨ w = 4) {s : ℂ} (hs : 1 / 2 < s.re) :
    DifferentiableAt ℂ (mellinReader w) s := by
  let ε : ℝ := (s.re - 1 / 2) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hw1 : 1 ≤ w := by rcases hw with rfl | rfl <;> norm_num
  have htop : cutY w =O[atTop] (fun x : ℝ => x ^ (-(-ε))) := by
    simpa using cutY_isBigO_rpow h hw hε
  have hre : ((1 / 2 : ℂ) - s).re = 1 / 2 - s.re := by norm_num
  have hm := mellin_differentiableAt_of_isBigO_rpow
    ((locallyIntegrable_cutY hw1).locallyIntegrableOn (Ioi 0)) htop
    (show ((1 / 2 : ℂ) - s).re < -ε by rw [hre]; dsimp [ε]; linarith)
    (cutY_isBigO_zero w (((1 / 2 : ℂ) - s).re - 1)) (by linarith)
  exact hm.comp s ((differentiableAt_const (1 / 2 : ℂ)).sub differentiableAt_id)

theorem differentiableOn_mellinReader (h : ProjectedTwoWidthBound) {w : ℝ}
    (hw : w = 2 ∨ w = 4) :
    DifferentiableOn ℂ (mellinReader w) {s | 1 / 2 < s.re} := by
  intro s hs
  exact (differentiableAt_mellinReader h hw hs).differentiableWithinAt

/-- A compact interval kernel, with the same half-open convention as the
original reader. Varying the lower endpoint records the finite correction. -/
def intervalKernel (w a : ℝ) : ℝ → ℂ :=
  (Ico a w).indicator (fun u => (kappa w u : ℂ))

theorem integrable_intervalKernel (w : ℝ) {a : ℝ} (ha : 0 < a) :
    Integrable (intervalKernel w a) := by
  apply (integrable_indicator_iff measurableSet_Ico).mpr
  have hc : ContinuousOn (fun u => (kappa w u : ℂ)) (Icc a w) :=
    Complex.continuous_ofReal.comp_continuousOn
      ((continuousOn_kappa w).mono (fun u hu => ha.trans_le hu.1))
  exact (hc.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self

theorem intervalKernel_isBigO_top (w a b : ℝ) :
    intervalKernel w a =O[atTop] (fun x : ℝ => x ^ (-b)) := by
  refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop w] with x hx
  exact (Set.indicator_of_notMem (fun h : x ∈ Ico a w => (not_lt.mpr hx.le) h.2) _).symm

theorem intervalKernel_isBigO_zero (w b : ℝ) {a : ℝ} (ha : 0 < a) :
    intervalKernel w a =O[𝓝[>] 0] (fun x : ℝ => x ^ (-b)) := by
  refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
  filter_upwards [Ioo_mem_nhdsGT ha] with x hx
  exact (Set.indicator_of_notMem
    (fun h : x ∈ Ico a w => (not_le.mpr hx.2) h.1) _).symm

theorem mellinConvergent_intervalKernel (w : ℝ) {a : ℝ} (ha : 0 < a) (s : ℂ) :
    MellinConvergent (intervalKernel w a) s := by
  exact mellinConvergent_of_isBigO_rpow
    ((integrable_intervalKernel w ha).locallyIntegrable.locallyIntegrableOn (Ioi 0))
    (intervalKernel_isBigO_top w a (s.re + 1)) (by linarith)
    (intervalKernel_isBigO_zero w (s.re - 1) ha) (by linarith)

theorem differentiable_mellin_intervalKernel (w : ℝ) {a : ℝ} (ha : 0 < a) :
    Differentiable ℂ (mellin (intervalKernel w a)) := by
  intro s
  exact mellin_differentiableAt_of_isBigO_rpow
    ((integrable_intervalKernel w ha).locallyIntegrable.locallyIntegrableOn (Ioi 0))
    (intervalKernel_isBigO_top w a (s.re + 1)) (by linarith)
    (intervalKernel_isBigO_zero w (s.re - 1) ha) (by linarith)

/-- The literal half-open kernel and usual interval integral agree, including
both endpoint conventions through the Lebesgue singleton-zero identities. -/
theorem mellin_intervalKernel {w a : ℝ} (ha : 0 < a) (haw : a ≤ w) (s : ℂ) :
    mellin (intervalKernel w a) s =
      ∫ u in a..w, (kappa w u : ℂ) * (u : ℂ) ^ (s - 1) := by
  unfold mellin intervalKernel
  have he : (fun u : ℝ => (u : ℂ) ^ (s - 1) •
      (Ico a w).indicator (fun u => (kappa w u : ℂ)) u) =
      (Ico a w).indicator (fun u => (kappa w u : ℂ) * (u : ℂ) ^ (s - 1)) := by
    funext u
    by_cases hu : u ∈ Ico a w
    · simp [hu, smul_eq_mul, mul_comm]
    · simp [hu]
  have hsub : Ico a w ⊆ Ioi (0 : ℝ) := fun u hu => ha.trans_le hu.1
  rw [he, setIntegral_indicator measurableSet_Ico,
    Set.inter_eq_right.mpr hsub,
    integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le haw]

theorem differentiable_kernelIntegral {w a : ℝ} (ha : 0 < a) (haw : a ≤ w) :
    Differentiable ℂ (fun s : ℂ =>
      ∫ u in a..w, (kappa w u : ℂ) * (u : ℂ) ^ (s - 1)) := by
  have heq : mellin (intervalKernel w a) = (fun s : ℂ =>
      ∫ u in a..w, (kappa w u : ℂ) * (u : ℂ) ^ (s - 1)) :=
    funext (mellin_intervalKernel ha haw)
  rw [← heq]
  exact differentiable_mellin_intervalKernel w ha

/-- Entirety of the actual finite endpoint correction, including n = 1. -/
theorem differentiable_correction (w : ℝ) : Differentiable ℂ (correction w) := by
  apply Differentiable.fun_sum
  intro n hn
  have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
  have hn0 : n ≠ 0 := by omega
  have hnr : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hnw : (n : ℝ) < w := Nat.lt_ceil.mp (Finset.mem_Ico.mp hn).2
  exact ((differentiable_const (V282.f n : ℂ)).mul
    (differentiable_id.neg.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hn0)))).mul
      (differentiable_kernelIntegral hnr hnw.le)

/-- Entirety of the literal multiplier, independently of its polynomial
dictionary or the separate common-zero exclusion. -/
theorem differentiable_integralMultiplier {w : ℝ} (hw : 1 ≤ w) :
    Differentiable ℂ (integralMultiplier w) := by
  have hd := (differentiable_kernelIntegral (by norm_num : (0 : ℝ) < 1) hw).comp
    (differentiable_id.add_const (1 : ℂ))
  simpa only [Function.comp_def, id_eq, add_sub_cancel_right, integralMultiplier] using hd

theorem differentiableOn_productContinuation (h : ProjectedTwoWidthBound) {w : ℝ}
    (hw : w = 2 ∨ w = 4) :
    DifferentiableOn ℂ (productContinuation w) {s | 1 / 2 < s.re} :=
  (differentiableOn_mellinReader h hw).add (differentiable_correction w).differentiableOn

/-- Exact inversion followed by positive dilation; no endpoint assumptions or
convergence premise are suppressed in this change of variables. -/
theorem mellin_dilate_inv (K : ℝ → ℂ) {n : ℝ} (hn : 0 < n) (s : ℂ) :
    mellin (fun x : ℝ => K (n / x)) (-s) = (n : ℂ) ^ (-s) * mellin K s := by
  change mellin (fun x : ℝ => (fun t : ℝ => K (n * t)) x⁻¹) (-s) = _
  calc
    _ = mellin (fun t : ℝ => K (n * t)) s := by
      simpa only [neg_neg] using mellin_comp_inv (fun t : ℝ => K (n * t)) (-s)
    _ = _ := by simpa only [smul_eq_mul] using mellin_comp_mul_left K s hn

theorem mellinConvergent_dilate_inv {K : ℝ → ℂ} {n : ℝ} (hn : 0 < n)
    {s : ℂ} (hK : MellinConvergent K s) :
    MellinConvergent (fun x : ℝ => K (n / x)) (-s) := by
  have hm : MellinConvergent (fun t : ℝ => K (n * t)) s :=
    (MellinConvergent.comp_mul_left hn).mpr hK
  have he : (-s) / (-1 : ℝ) = s := by simp
  have hi := (MellinConvergent.comp_rpow
    (f := fun t : ℝ => K (n * t)) (s := -s) (a := -1) (by norm_num)).mpr
      (he.symm ▸ hm)
  simpa only [Real.rpow_neg_one, div_eq_mul_inv] using hi

/-- Norm-integral scaling uses the same exact Mellin change of variables.
It is not an assumed domination estimate. -/
theorem normIntegral_dilate_inv (K : ℝ → ℂ) (c s : ℂ) {n : ℝ} (hn : 0 < n) :
    (∫ x : ℝ in Ioi 0, ‖(x : ℂ) ^ (-s - 1) * c * K (n / x)‖) =
      ‖c‖ * n ^ (-s.re) * (mellin (fun u => (‖K u‖ : ℂ)) (s.re : ℂ)).re := by
  have he : ((∫ x : ℝ in Ioi 0,
      ‖(x : ℂ) ^ (-s - 1) * c * K (n / x)‖ : ℝ) : ℂ) =
      (‖c‖ : ℂ) * mellin (fun x : ℝ => (‖K (n / x)‖ : ℂ)) (-(s.re : ℂ)) := by
    rw [← integral_complex_ofReal, mellin, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp only
    rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hx]
    have hpow : (x : ℂ) ^ (-(s.re : ℂ) - 1) = ((x ^ (-s.re - 1) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow hx.le]
      push_cast
      rfl
    simp only [neg_re, sub_re, one_re, Complex.ofReal_mul, smul_eq_mul, hpow]
    ring
  rw [mellin_dilate_inv (fun u => (‖K u‖ : ℂ)) hn (s.re : ℂ)] at he
  have hp : (n : ℂ) ^ (-(s.re : ℂ)) = ((n ^ (-s.re) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hn.le, Complex.ofReal_neg]
  rw [hp] at he
  have hr := congrArg Complex.re he
  simpa only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    zero_mul, mul_zero, sub_zero, mul_assoc] using hr

theorem LSeriesSummable_actual {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (V282.f n : ℂ)) s := by
  have hf : (fun n => (V282.f n : ℂ)) = Generations.vonM - 1 := by
    funext n
    simp [V282.f, Generations.vonM]
  rw [hf]
  exact (Generations.LSeriesSummable_vonM hs).sub (Generations.LSeriesSummable_one' hs)

theorem LSeries_actual {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (V282.f n : ℂ)) s =
      LSeries Generations.vonM s - LSeries 1 s := by
  have hf : (fun n => (V282.f n : ℂ)) = Generations.vonM - 1 := by
    funext n
    simp [V282.f, Generations.vonM]
  rw [hf, LSeries_sub (Generations.LSeriesSummable_vonM hs)
    (Generations.LSeriesSummable_one' hs)]

/-- Absolute interchange for a Mellin kernel against a genuinely summable
Dirichlet series. The zero index is handled by the kernel value at zero. -/
theorem integral_tsum_dilate_inv {K : ℝ → ℂ} (hK0 : K 0 = 0)
    {c : ℕ → ℂ} {s : ℂ} (hK : MellinConvergent K s) (hc : LSeriesSummable c s) :
    (∫ x : ℝ in Ioi 0, (x : ℂ) ^ (-s - 1) * ∑' n : ℕ, c n * K ((n : ℝ) / x)) =
      LSeries c s * mellin K s := by
  let F (n : ℕ) (x : ℝ) : ℂ := (x : ℂ) ^ (-s - 1) * c n * K ((n : ℝ) / x)
  have hF (n : ℕ) : IntegrableOn (F n) (Ioi 0) := by
    by_cases hn : n = 0
    · subst n
      simp [F, hK0]
    · have hnr : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hi := (mellinConvergent_dilate_inv hnr hK).const_smul (c n)
      simpa only [MellinConvergent, F, smul_eq_mul, mul_left_comm, mul_assoc] using hi
  let J : ℝ := (mellin (fun u => (‖K u‖ : ℂ)) (s.re : ℂ)).re
  have hnorm (n : ℕ) : (∫ x : ℝ in Ioi 0, ‖F n x‖) = ‖LSeries.term c s n‖ * J := by
    by_cases hn : n = 0
    · subst n
      simp [F, hK0]
    · have hnr : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      rw [show (∫ x : ℝ in Ioi 0, ‖F n x‖) = ‖c n‖ * (n : ℝ) ^ (-s.re) * J from
        normIntegral_dilate_inv K (c n) s hnr]
      rw [LSeries.norm_term_eq, if_neg hn, Real.rpow_neg hnr.le, div_eq_mul_inv]
  have hsum : Summable (fun n : ℕ => ∫ x : ℝ in Ioi 0, ‖F n x‖) := by
    simp_rw [hnorm]
    exact hc.norm.mul_right J
  have hint (n : ℕ) : (∫ x : ℝ in Ioi 0, F n x) = LSeries.term c s n * mellin K s := by
    by_cases hn : n = 0
    · subst n
      simp [F, hK0]
    · have hnr : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have he : (∫ x : ℝ in Ioi 0, F n x) =
          c n * mellin (fun x : ℝ => K ((n : ℝ) / x)) (-s) := by
        rw [mellin, ← integral_const_mul]
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x _
        simp only [F, smul_eq_mul]
        ring
      rw [he, mellin_dilate_inv K hnr s, LSeries.term_of_ne_zero hn,
        Complex.cpow_neg, div_eq_mul_inv]
      push_cast
      ring
  calc
    _ = ∫ x : ℝ in Ioi 0, ∑' n : ℕ, F n x := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x _
      simp only [F, ← tsum_mul_left, mul_assoc]
    _ = ∑' n : ℕ, ∫ x : ℝ in Ioi 0, F n x :=
      (integral_tsum_of_summable_integral_norm hF hsum).symm
    _ = ∑' n : ℕ, LSeries.term c s n * mellin K s := tsum_congr hint
    _ = LSeries c s * mellin K s := by rw [tsum_mul_right]; rfl

def kernelSum (w x : ℝ) : ℂ :=
  ∑' n : ℕ, (V282.f n : ℂ) * intervalKernel w 1 ((n : ℝ) / x)

def lowerKernelSum (w x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ico 1 ⌈w⌉₊,
    (V282.f n : ℂ) * intervalKernel w (n : ℝ) ((n : ℝ) / x)

theorem intervalKernel_one_eq_if {x w : ℝ} (hx : 0 < x) (n : ℕ) :
    intervalKernel w 1 ((n : ℝ) / x) =
      if n ∈ V282.blk x w then (kappa w ((n : ℝ) / x) : ℂ) else 0 := by
  have hm : (n : ℝ) / x ∈ Ico 1 w ↔ n ∈ V282.blk x w := by
    rw [V282.mem_blk]
    change (1 ≤ (n : ℝ) / x ∧ (n : ℝ) / x < w) ↔ _
    rw [le_div_iff₀ hx, div_lt_iff₀ hx, one_mul]
  simp only [intervalKernel, Set.indicator_apply, hm]

theorem kernelSum_eq_sum {x w : ℝ} (hx : 0 < x) :
    kernelSum w x = ∑ n ∈ V282.blk x w,
      (V282.f n : ℂ) * (kappa w ((n : ℝ) / x) : ℂ) := by
  unfold kernelSum
  rw [tsum_eq_sum (s := V282.blk x w) (fun n hn => by
    simp [intervalKernel_one_eq_if hx n, hn])]
  apply Finset.sum_congr rfl
  intro n hn
  rw [intervalKernel_one_eq_if hx n, if_pos hn]

/-- This is equality with the original finite reader, not a new sequence
whose zero coefficient has been altered. -/
theorem Y_eq_cpow_kernelSum {x w : ℝ} (hx : 0 < x) :
    (Y x w : ℂ) = (x : ℂ) ^ (-(1 / 2 : ℂ)) * kernelSum w x := by
  rw [Y, ← rpow_neg_half_eq_inv_sqrt hx, Complex.ofReal_mul,
    Complex.ofReal_cpow hx.le, kernelSum_eq_sum hx]
  push_cast
  rfl

theorem lowerKernelSum_eq_zero {x w : ℝ} (hx : 1 < x) : lowerKernelSum w x = 0 := by
  apply Finset.sum_eq_zero
  intro n hn
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).1
  have hu : ¬(n : ℝ) / x ∈ Ico (n : ℝ) w := fun h =>
    (not_le.mpr (div_lt_self hn0 hx)) h.1
  simp [intervalKernel, hu]

theorem intervalKernel_lower_eq {x w : ℝ} (hx : 0 < x) (hx1 : x ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) :
    intervalKernel w 1 ((n : ℝ) / x) =
      intervalKernel w (n : ℝ) ((n : ℝ) / x) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hun : (n : ℝ) ≤ (n : ℝ) / x := le_div_self (Nat.cast_nonneg n) hx hx1
  simp only [intervalKernel, Set.indicator_apply, Set.mem_Ico, hun, hn1.trans hun,
    true_and]

/-- Below x = 1 the whole reader is exactly the finite n < w correction.
The positive-n range includes n = 1 and excludes n = 0 explicitly. -/
theorem kernelSum_eq_lower {x w : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hw : 0 ≤ w) :
    kernelSum w x = lowerKernelSum w x := by
  have hsub : V282.blk x w ⊆ Finset.Ico 1 ⌈w⌉₊ := by
    intro n hn
    have hnr := V282.pos_of_mem_blk hx hn
    have hn1 : 1 ≤ n := by exact_mod_cast hnr
    have hnw : (n : ℝ) < w := ((V282.mem_blk x w n).mp hn).2.trans_le
      (by simpa using mul_le_mul_of_nonneg_left hx1 hw)
    exact Finset.mem_Ico.mpr ⟨hn1, Nat.lt_ceil.mpr hnw⟩
  unfold kernelSum lowerKernelSum
  rw [tsum_eq_sum (s := Finset.Ico 1 ⌈w⌉₊) (fun n hn => by
    have hb : n ∉ V282.blk x w := fun h => hn (hsub h)
    simp [intervalKernel_one_eq_if hx n, hb])]
  apply Finset.sum_congr rfl
  intro n hn
  rw [intervalKernel_lower_eq hx hx1 (Finset.mem_Ico.mp hn).1]

theorem reader_integrand_eq {x w : ℝ} (hx : 0 < x) (s : ℂ) :
    (x : ℂ) ^ ((1 / 2 : ℂ) - s - 1) * (Y x w : ℂ) =
      (x : ℂ) ^ (-s - 1) * kernelSum w x := by
  rw [Y_eq_cpow_kernelSum hx, ← mul_assoc,
    ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx.ne')]
  congr 1
  congr 1
  ring

theorem split_reader_integrand {x w : ℝ} (hx : 0 < x) (hw : 0 ≤ w) (s : ℂ) :
    (x : ℂ) ^ (-s - 1) * kernelSum w x =
      (x : ℂ) ^ ((1 / 2 : ℂ) - s - 1) * cutY w x +
        (x : ℂ) ^ (-s - 1) * lowerKernelSum w x := by
  by_cases hx1 : 1 < x
  · rw [cutY_eq hx1, lowerKernelSum_eq_zero hx1, mul_zero, add_zero,
      reader_integrand_eq hx s]
  · rw [cutY_eq_zero (not_lt.mp hx1), mul_zero, zero_add,
      kernelSum_eq_lower hx (not_lt.mp hx1) hw]

theorem mellinConvergent_cutY (h : ProjectedTwoWidthBound) {w : ℝ}
    (hw : w = 2 ∨ w = 4) {s : ℂ} (hs : 1 / 2 < s.re) :
    MellinConvergent (cutY w) ((1 / 2 : ℂ) - s) := by
  let ε : ℝ := (s.re - 1 / 2) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hw1 : 1 ≤ w := by rcases hw with rfl | rfl <;> norm_num
  have htop : cutY w =O[atTop] (fun x : ℝ => x ^ (-(-ε))) := by
    simpa using cutY_isBigO_rpow h hw hε
  have hre : ((1 / 2 : ℂ) - s).re = 1 / 2 - s.re := by norm_num
  exact mellinConvergent_of_isBigO_rpow
    ((locallyIntegrable_cutY hw1).locallyIntegrableOn (Ioi 0)) htop
    (show ((1 / 2 : ℂ) - s).re < -ε by rw [hre]; dsimp [ε]; linarith)
    (cutY_isBigO_zero w (((1 / 2 : ℂ) - s).re - 1)) (by linarith)

theorem integrable_lower_term (w : ℝ) (s : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-s - 1) *
      ((V282.f n : ℂ) * intervalKernel w (n : ℝ) ((n : ℝ) / x))) (Ioi 0) := by
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  have hi := (mellinConvergent_dilate_inv hnr
    (mellinConvergent_intervalKernel w hnr s)).const_smul (V282.f n : ℂ)
  simpa only [MellinConvergent, smul_eq_mul] using hi

theorem integrable_lower_integrand (w : ℝ) (s : ℂ) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-s - 1) * lowerKernelSum w x) (Ioi 0) := by
  simp_rw [lowerKernelSum, Finset.mul_sum]
  apply integrable_finset_sum
  intro n hn
  exact integrable_lower_term w s (Finset.mem_Ico.mp hn).1

theorem integral_mul_dilate_inv (K : ℝ → ℂ) (c s : ℂ) {n : ℝ} (hn : 0 < n) :
    (∫ x : ℝ in Ioi 0, (x : ℂ) ^ (-s - 1) * (c * K (n / x))) =
      c * (n : ℂ) ^ (-s) * mellin K s := by
  have he : (∫ x : ℝ in Ioi 0, (x : ℂ) ^ (-s - 1) * (c * K (n / x))) =
      c * mellin (fun x : ℝ => K (n / x)) (-s) := by
    rw [mellin, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x _
    simp only [smul_eq_mul]
    ring
  rw [he, mellin_dilate_inv K hn s]
  ring

/-- The complete finite correction, not just an asymptotic endpoint error. -/
theorem lower_integral_eq_correction (w : ℝ) (s : ℂ) :
    (∫ x : ℝ in Ioi 0, (x : ℂ) ^ (-s - 1) * lowerKernelSum w x) = correction w s := by
  simp_rw [lowerKernelSum, Finset.mul_sum]
  rw [integral_finset_sum _ (fun n hn =>
    integrable_lower_term w s (Finset.mem_Ico.mp hn).1)]
  apply Finset.sum_congr rfl
  intro n hn
  have hnr : 0 < (n : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).1
  have hnw : (n : ℝ) < w := Nat.lt_ceil.mp (Finset.mem_Ico.mp hn).2
  rw [integral_mul_dilate_inv (intervalKernel w (n : ℝ)) (V282.f n : ℂ) s hnr,
    mellin_intervalKernel hnr hnw.le]
  push_cast
  rfl

theorem productContinuation_eq_integral (h : ProjectedTwoWidthBound) {w : ℝ}
    (hw : w = 2 ∨ w = 4) {s : ℂ} (hs : 1 / 2 < s.re) :
    productContinuation w s =
      ∫ x : ℝ in Ioi 0, (x : ℂ) ^ (-s - 1) * kernelSum w x := by
  have hc : IntegrableOn (fun x : ℝ => (x : ℂ) ^ ((1 / 2 : ℂ) - s - 1) * cutY w x)
      (Ioi 0) := by
    simpa only [MellinConvergent, smul_eq_mul] using mellinConvergent_cutY h hw hs
  have hw0 : 0 ≤ w := by rcases hw with rfl | rfl <;> norm_num
  rw [productContinuation, ← lower_integral_eq_correction w s, mellinReader, mellin]
  simp only [smul_eq_mul]
  rw [← integral_add hc (integrable_lower_integrand w s)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  exact (split_reader_integrand hx hw0 s).symm

/-- Product agreement for the actual projected reader and literal finite
endpoint correction. The only arithmetic premise is the stated all-epsilon H. -/
theorem productContinuation_eq_LSeries (h : ProjectedTwoWidthBound) {w : ℝ}
    (hw : w = 2 ∨ w = 4) {s : ℂ} (hs : 1 < s.re) :
    productContinuation w s = integralMultiplier w (s - 1) *
      (LSeries Generations.vonM s - LSeries 1 s) := by
  have hw1 : 1 ≤ w := by rcases hw with rfl | rfl <;> norm_num
  have hK0 : intervalKernel w 1 0 = 0 := by simp [intervalKernel]
  rw [productContinuation_eq_integral h hw (by linarith : 1 / 2 < s.re)]
  unfold kernelSum
  rw [integral_tsum_dilate_inv hK0
    (mellinConvergent_intervalKernel w (by norm_num : (0 : ℝ) < 1) s)
    (LSeriesSummable_actual hs), LSeries_actual hs,
    mellin_intervalKernel (by norm_num : (0 : ℝ) < 1) hw1]
  exact mul_comm _ _

end DesertTargetAudit.V298.Mellin
