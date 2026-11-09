import ProjectedMellin

/-!
V305 preparation. Incremental typechecking is not release acceptance.
The literal one-sided arithmetic premise remains open. This module preserves
the V298 objects and factors initial Fubini from the old absolute hypothesis.
The complete composition is provided in OneSidedProjectedRH.
-/

noncomputable section
open Complex Filter Topology Set MeasureTheory Asymptotics

namespace DesertTargetAudit.V305
open V298 V298.Continuum V298.Mellin

/-- One fixed sign is chosen outside every epsilon, cutoff and width quantifier.
The intended endpoint additionally requires `sigma = 1 ∨ sigma = -1`. -/
def OneSidedProjectedTwoWidthBound (sigma : ℝ) : Prop :=
  ∀ epsilon : ℝ, 0 < epsilon → ∃ C X0 : ℝ, 0 ≤ C ∧ 256 ≤ X0 ∧
    ∀ x : ℝ, X0 ≤ x → ∀ w : ℝ, (w = 2 ∨ w = 4) →
      sigma * V298.Dtilde x w V282.f ≤ C * x ^ epsilon

/-- The proved uniform comparison transfers a one-sided bound without
changing its sign, its real cutoffs, or its positive epsilon. -/
theorem oneSided_Y_bound {sigma epsilon w : ℝ}
    (hsigma : sigma = 1 ∨ sigma = -1)
    (h : OneSidedProjectedTwoWidthBound sigma) (hepsilon : 0 < epsilon)
    (hw : w = 2 ∨ w = 4) :
    ∃ C A : ℝ, 0 ≤ C ∧ 256 ≤ A ∧
      ∀ x : ℝ, A ≤ x → sigma * Y x w ≤ C * x ^ epsilon := by
  obtain ⟨C, A, hC, hA, hbound⟩ := h epsilon hepsilon
  have hK := Ckappa_nonneg hw
  refine ⟨C + 16 * Ckappa w, A, by positivity, hA, ?_⟩
  intro x hx
  have hx256 : 256 ≤ x := hA.trans hx
  have hpow : 1 ≤ x ^ epsilon :=
    Real.one_le_rpow (by linarith) hepsilon.le
  have hsign : sigma * Y x w ≤
      sigma * V298.Dtilde x w V282.f +
        |V298.Dtilde x w V282.f - Y x w| := by
    rcases hsigma with rfl | rfl
    · simp only [one_mul]
      linarith [neg_le_abs (V298.Dtilde x w V282.f - Y x w)]
    · simp only [neg_one_mul]
      linarith [le_abs_self (V298.Dtilde x w V282.f - Y x w)]
  calc
    sigma * Y x w ≤ sigma * V298.Dtilde x w V282.f +
        |V298.Dtilde x w V282.f - Y x w| := hsign
    _ ≤ C * x ^ epsilon + 16 * Ckappa w :=
      add_le_add (hbound x hx w hw) (reader_error_bounded hx256 hw)
    _ ≤ C * x ^ epsilon + (16 * Ckappa w) * x ^ epsilon :=
      add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hpow)
    _ = (C + 16 * Ckappa w) * x ^ epsilon := by ring

/-- H-free version of V298's integral splitting: integrability is explicit.
The eventual endpoint must discharge it; this is not an assumed supplier. -/
theorem productContinuation_eq_integral_of_integrable {w : ℝ} {s : ℂ}
    (hw : w = 2 ∨ w = 4)
    (hc : IntegrableOn
      (fun x : ℝ => (x : ℂ) ^ ((1 / 2 : ℂ) - s - 1) * cutY w x)
      (Ioi 0)) :
    productContinuation w s =
      ∫ x : ℝ in Ioi 0, (x : ℂ) ^ (-s - 1) * kernelSum w x := by
  have hw0 : 0 ≤ w := by rcases hw with rfl | rfl <;> norm_num
  rw [productContinuation, ← lower_integral_eq_correction w s, mellinReader, mellin]
  simp only [smul_eq_mul]
  rw [← integral_add hc (integrable_lower_integrand w s)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  exact (split_reader_integrand hx hw0 s).symm

/-- The initial L-series identity uses genuine convergence, not the old H.
The finite endpoint correction includes the n=1 compensation unchanged. -/
theorem productContinuation_eq_LSeries_of_integrable {w : ℝ} {s : ℂ}
    (hw : w = 2 ∨ w = 4) (hs : 1 < s.re)
    (hc : IntegrableOn
      (fun x : ℝ => (x : ℂ) ^ ((1 / 2 : ℂ) - s - 1) * cutY w x)
      (Ioi 0)) :
    productContinuation w s = integralMultiplier w (s - 1) *
      (LSeries Generations.vonM s - LSeries 1 s) := by
  have hw1 : 1 ≤ w := by rcases hw with rfl | rfl <;> norm_num
  have hK0 : intervalKernel w 1 0 = 0 := by simp [intervalKernel]
  rw [productContinuation_eq_integral_of_integrable hw hc]
  unfold kernelSum
  rw [integral_tsum_dilate_inv hK0
    (mellinConvergent_intervalKernel w (by norm_num : (0 : ℝ) < 1) s)
    (LSeriesSummable_actual hs), LSeries_actual hs,
    mellin_intervalKernel (by norm_num : (0 : ℝ) < 1) hw1]
  exact mul_comm _ _

/-- A deliberately coarse initial-growth estimate, independent of either
signed arithmetic hypothesis. It is used only to start the Mellin identity. -/
theorem Y_coarse_bound {w : ℝ} (hw : w = 2 ∨ w = 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 256 ≤ x → |Y x w| ≤ C * x := by
  have hw1 : 1 ≤ w := by rcases hw with rfl | rfl <;> norm_num
  obtain ⟨K, hK, hk⟩ := exists_kappa_bound hw1
  refine ⟨16 * K, by positivity, ?_⟩
  intro x hx
  have hx0 : 0 < x := by linarith
  have hs0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hl4 : Real.log 4 ≤ 3 := by
    convert Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4) using 1
    norm_num
  have hls := Real.log_le_sub_one_of_pos hs0
  rw [Real.log_sqrt hx0.le] at hls
  have hlog : 1 + Real.log (4 * x) ≤ 4 * Real.sqrt x := by
    rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hx0.ne']
    have hs : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr (by linarith)
    linarith
  have hc : ((V282.blk x w).card : ℝ) ≤ 4 * x := by
    have h := V291.block_card_le_seven_halves (by linarith : 128 ≤ x) hw
    linarith
  rw [Y, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / Real.sqrt x)]
  calc
    _ ≤ (1 / Real.sqrt x) *
        (∑ n ∈ V282.blk x w, |V282.f n * kappa w ((n : ℝ) / x)|) :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / Real.sqrt x) *
        (∑ _n ∈ V282.blk x w, (4 * Real.sqrt x) * K) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro n hn
      rw [abs_mul]
      exact mul_le_mul ((actual_f_abs_le hx hw hn).trans hlog)
        (hk _ ⟨(block_ratio_bounds hx0 hn).1, (block_ratio_bounds hx0 hn).2.le⟩)
        (abs_nonneg _) (by positivity)
    _ = (1 / Real.sqrt x) * (((V282.blk x w).card : ℝ) *
        ((4 * Real.sqrt x) * K)) := by simp
    _ ≤ (1 / Real.sqrt x) * ((4 * x) * ((4 * Real.sqrt x) * K)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity)
    _ = (16 * K) * x := by field_simp; ring

theorem cutY_coarse_isBigO {w : ℝ} (hw : w = 2 ∨ w = 4) :
    cutY w =O[atTop] (fun x : ℝ => x ^ (1 : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := Y_coarse_bound hw
  apply IsBigO.of_bound C
  filter_upwards [eventually_ge_atTop (256 : ℝ)] with x hx
  rw [cutY_eq (by linarith : 1 < x), Complex.norm_real, Real.norm_eq_abs,
    Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ x)]
  exact hbound x hx

theorem mellinConvergent_cutY_initial {w : ℝ} {s : ℂ}
    (hw : w = 2 ∨ w = 4) (hs : 3 / 2 < s.re) :
    MellinConvergent (cutY w) ((1 / 2 : ℂ) - s) := by
  have hw1 : 1 ≤ w := by rcases hw with rfl | rfl <;> norm_num
  refine mellinConvergent_of_isBigO_rpow
    ((locallyIntegrable_cutY hw1).locallyIntegrableOn (Ioi 0))
    (a := -1) (b := ((1 / 2 : ℂ) - s).re - 1) ?_ ?_
    (cutY_isBigO_zero _ _) ?_
  · simpa using cutY_coarse_isBigO hw
  · norm_num [Complex.sub_re]
    linarith
  · linarith

/-- Literal finite-cutoff part, with the boundary point assigned to the tail. -/
def compactCutY (w A : ℝ) : ℝ → ℂ := (Iio A).indicator (cutY w)

theorem locallyIntegrable_compactCutY {w : ℝ} (hw : 1 ≤ w) (A : ℝ) :
    LocallyIntegrable (compactCutY w A) := by
  exact (locallyIntegrable_cutY hw).indicator measurableSet_Iio

theorem compactCutY_isBigO_top (w A b : ℝ) :
    compactCutY w A =O[atTop] (fun x : ℝ => x ^ (-b)) := by
  refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop A] with x hx
  simp [compactCutY, not_lt.mpr hx]

theorem compactCutY_isBigO_zero (w A b : ℝ) :
    compactCutY w A =O[𝓝[>] 0] (fun x : ℝ => x ^ (-b)) := by
  refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with x hx
  by_cases hA : x < A <;> simp [compactCutY, hA, cutY_eq_zero hx.2.le]

theorem mellinConvergent_compactCutY {w : ℝ} (hw : 1 ≤ w) (A : ℝ) (s : ℂ) :
    MellinConvergent (compactCutY w A) ((1 / 2 : ℂ) - s) := by
  exact mellinConvergent_of_isBigO_rpow
    ((locallyIntegrable_compactCutY hw A).locallyIntegrableOn (Ioi 0))
    (compactCutY_isBigO_top w A (((1 / 2 : ℂ) - s).re + 1)) (by linarith)
    (compactCutY_isBigO_zero w A (((1 / 2 : ℂ) - s).re - 1)) (by linarith)

theorem differentiable_compactJ {w : ℝ} (hw : 1 ≤ w) (A : ℝ) :
    Differentiable ℂ
      (fun s : ℂ => mellin (compactCutY w A) ((1 / 2 : ℂ) - s)) := by
  intro s
  let z : ℂ := (1 / 2 : ℂ) - s
  have hm := mellin_differentiableAt_of_isBigO_rpow
    ((locallyIntegrable_compactCutY hw A).locallyIntegrableOn (Ioi 0))
    (compactCutY_isBigO_top w A (z.re + 1)) (by linarith)
    (compactCutY_isBigO_zero w A (z.re - 1)) (by linarith)
  exact hm.comp s
    ((differentiableAt_const (1 / 2 : ℂ)).sub differentiableAt_id)

theorem compactCutY_add_tail (w A x : ℝ) :
    compactCutY w A x + (Ici A).indicator (cutY w) x = cutY w x := by
  by_cases h : x < A
  · simp [compactCutY, h, not_le.mpr h]
  · simp [compactCutY, h, not_lt.mp h]

end DesertTargetAudit.V305
