import Mathlib
import Definitions.Def_RH_Thesis_WeilForm

/-!
# Cutoff: smooth cutoffs turn even smooth functions into windows, and the cosine transform decays like `1/τ`

Tom: "the smooth cutoff give the polynomials like the banach fixed point", "Yes, start it".

The level-3 certificate (`compute/receipts/2026-11-08_level_three_block`, VERDICT positive) works on polynomial pieces on
`[−a, a]`, which are not windows. A polynomial times a smooth cutoff is one, so the sealed window identities apply to it; the
limit as the cutoff sharpens carries them to the polynomial. This file is the first step of that limit.

* **The cutoff** `χ_{r,s}(w) = smoothTransition((r² − w²)/(r² − s²))`: smooth, even, `= 1` on `|w| ≤ s`, `= 0` on `|w| ≥ r`, values
  in `[0, 1]` (`cutoff_contDiff`, `cutoff_even`, `cutoff_eq_one`, `cutoff_eq_zero`, `cutoff_nonneg`, `cutoff_le_one`).
* **Cutoff windows**: for `p` smooth and even and `r ≤ (log x)/2`, `p · χ_{r,s}` is a level-`x` window (`isWindow_mul_cutoff`).
* **The `1/τ` decay**: a `C¹` function vanishing on `|w| ≥ R` has `|ĝ(τ)| ≤ (∫_{−R}^{R} |g′|)/|τ|` for `τ ≠ 0`
  (`abs_cosTransform_le`), the bound that makes the limit pass through the Fourier integral once `∫ |g′|` is bounded uniformly.
* **Uniform in the cutoff**: `χ` rises on `w ≤ 0` and falls on `w ≥ 0` (`deriv_cutoff_nonneg`, `deriv_cutoff_nonpos`), so its total
  variation is `2` (`integral_abs_deriv_cutoff`); hence `∫ |(p χ_{r,s})′| ≤ ∫ |p′| + 2 sup|p|` (`integral_abs_deriv_mul_cutoff_le`)
  and `|(p χ_{r,s})^(τ)| ≤ (∫ |p′| + 2 sup|p|)/|τ|` for every `s` (`abs_cosTransform_mul_cutoff_le`): one dominating function
  for the whole family.

Intake (not built). Compile: `lake env lean intake/raw/plans_2026-11-08/level_three/Cutoff.lean`.
-/

open MeasureTheory

namespace RH.LevelThree

/-- The cutoff `χ_{r,s}(w) = smoothTransition((r² − w²)/(r² − s²))`. -/
noncomputable def cutoff (r s w : ℝ) : ℝ := Real.smoothTransition ((r ^ 2 - w ^ 2) / (r ^ 2 - s ^ 2))

/-- The cutoff is smooth. -/
theorem cutoff_contDiff (r s : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (cutoff r s) := by
  unfold cutoff
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)

/-- The cutoff is even. -/
theorem cutoff_even (r s w : ℝ) : cutoff r s (-w) = cutoff r s w := by
  simp [cutoff]

/-- The cutoff vanishes on `|w| ≥ r` (for `s² < r²`). -/
theorem cutoff_eq_zero {r s w : ℝ} (hsr : s ^ 2 < r ^ 2) (hr : 0 ≤ r) (hw : r ≤ |w|) : cutoff r s w = 0 := by
  unfold cutoff
  apply Real.smoothTransition.zero_of_nonpos
  apply div_nonpos_of_nonpos_of_nonneg _ (by linarith)
  have : r ^ 2 ≤ w ^ 2 := by
    rw [← sq_abs w]; exact pow_le_pow_left₀ hr hw 2
  linarith

/-- The cutoff is `1` on `|w| ≤ s` (for `s² < r²`). -/
theorem cutoff_eq_one {r s w : ℝ} (hsr : s ^ 2 < r ^ 2) (hw : |w| ≤ s) : cutoff r s w = 1 := by
  unfold cutoff
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ (by linarith), one_mul]
  have : w ^ 2 ≤ s ^ 2 := by
    rw [← sq_abs w]; exact pow_le_pow_left₀ (abs_nonneg w) hw 2
  linarith

/-- The cutoff takes values in `[0, 1]`. -/
theorem cutoff_nonneg (r s w : ℝ) : 0 ≤ cutoff r s w := Real.smoothTransition.nonneg _

/-- The cutoff takes values in `[0, 1]`. -/
theorem cutoff_le_one (r s w : ℝ) : cutoff r s w ≤ 1 := Real.smoothTransition.le_one _

/-- **Cutoff windows**: for `p` smooth and even, `s² < r²`, `0 ≤ r ≤ (log x)/2`, the function `p · χ_{r,s}` is a level-`x` window. -/
theorem isWindow_mul_cutoff {x r s : ℝ} {p : ℝ → ℝ} (hp : ContDiff ℝ (⊤ : ℕ∞) p) (hev : ∀ w, p (-w) = p w)
    (hsr : s ^ 2 < r ^ 2) (hr : 0 ≤ r) (hrx : r ≤ Real.log x / 2) :
    RH.Thesis.IsWindow x (fun w => p w * cutoff r s w) where
  smooth := hp.mul (cutoff_contDiff r s)
  even w := by simp only [hev, cutoff_even]
  support w hw := by
    simp only [cutoff_eq_zero hsr hr (by linarith), mul_zero]

/-- **The cosine transform decays like `1/τ`**: if `g` is `C¹` and vanishes on `|w| ≥ R`, then for `τ ≠ 0`,
`|ĝ(τ)| ≤ (∫_{−R}^{R} |g′|)/|τ|`. -/
theorem abs_cosTransform_le {g : ℝ → ℝ} {R τ : ℝ} (hg : ContDiff ℝ 1 g) (hR : 0 ≤ R)
    (hsupp : ∀ w, R ≤ |w| → g w = 0) (hτ : τ ≠ 0) :
    |RH.Thesis.cosTransform g τ| ≤ (∫ w in (-R)..R, |deriv g w|) / |τ| := by
  have hgc : Continuous g := hg.continuous
  have hdc : Continuous (deriv g) := hg.continuous_deriv le_rfl
  have hR' : -R ≤ R := by linarith
  -- the integral over ℝ is the integral over [−R, R]
  have hset : ∫ w, g w * Real.cos (τ * w) = ∫ w in (-R)..R, g w * Real.cos (τ * w) := by
    rw [intervalIntegral.integral_of_le hR', ← integral_Icc_eq_integral_Ioc]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro w hw
    have : R ≤ |w| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hw
      rcases hw with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    rw [hsupp w this, zero_mul]
  -- integration by parts with v = sin(τ w)/τ
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -R) (b := R) (u := g) (u' := deriv g)
    (v := fun w => Real.sin (τ * w) / τ) (v' := fun w => Real.cos (τ * w))
    (fun w _ => (hg.differentiable one_ne_zero w).hasDerivAt)
    (fun w _ => by
      have := ((Real.hasDerivAt_sin (τ * w)).comp w ((hasDerivAt_id w).const_mul τ)).div_const τ
      convert this using 1
      · rfl
      · field_simp)
    (hdc.intervalIntegrable _ _) ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
  have hgR : g R = 0 := hsupp R (by rw [abs_of_nonneg hR])
  have hgmR : g (-R) = 0 := hsupp (-R) (by rw [abs_neg, abs_of_nonneg hR])
  unfold RH.Thesis.cosTransform
  rw [hset, hparts, hgR, hgmR, zero_mul, zero_mul, sub_zero, zero_sub, abs_neg]
  have hbound : ∀ w ∈ Set.Icc (-R) R, |deriv g w * (Real.sin (τ * w) / τ)| ≤ |deriv g w| / |τ| := by
    intro w _
    rw [abs_mul, abs_div]
    have := Real.abs_sin_le_one (τ * w)
    calc |deriv g w| * (|Real.sin (τ * w)| / |τ|) ≤ |deriv g w| * (1 / |τ|) := by
          gcongr
      _ = |deriv g w| / |τ| := by ring
  calc |∫ w in (-R)..R, deriv g w * (Real.sin (τ * w) / τ)|
      ≤ ∫ w in (-R)..R, |deriv g w * (Real.sin (τ * w) / τ)| :=
        intervalIntegral.abs_integral_le_integral_abs hR'
    _ ≤ ∫ w in (-R)..R, |deriv g w| / |τ| := by
        apply intervalIntegral.integral_mono_on hR'
        · exact ((hdc.mul ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).div_const τ)).abs).intervalIntegrable _ _
        · exact (hdc.abs.div_const _).intervalIntegrable _ _
        · exact hbound
    _ = (∫ w in (-R)..R, |deriv g w|) / |τ| := by
        rw [intervalIntegral.integral_div]

/-- The cutoff's derivative: `χ′(w) = st′((r² − w²)/(r² − s²)) · (−2w/(r² − s²))`, `st = smoothTransition`. -/
theorem deriv_cutoff (r s w : ℝ) :
    deriv (cutoff r s) w =
      deriv Real.smoothTransition ((r ^ 2 - w ^ 2) / (r ^ 2 - s ^ 2)) * (-(2 * w) / (r ^ 2 - s ^ 2)) := by
  have hq : HasDerivAt (fun w : ℝ => (r ^ 2 - w ^ 2) / (r ^ 2 - s ^ 2)) (-(2 * w) / (r ^ 2 - s ^ 2)) w := by
    have := ((hasDerivAt_pow 2 w).const_sub (r ^ 2)).div_const (r ^ 2 - s ^ 2)
    simpa using this
  have hst : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition ((r ^ 2 - w ^ 2) / (r ^ 2 - s ^ 2)))
      ((r ^ 2 - w ^ 2) / (r ^ 2 - s ^ 2)) :=
    (Real.smoothTransition.contDiff (n := 1).differentiable one_ne_zero _).hasDerivAt
  exact (hst.comp w hq).deriv

/-- The cutoff falls on `w ≥ 0`: `χ′(w) ≤ 0`. -/
theorem deriv_cutoff_nonpos {r s w : ℝ} (hsr : s ^ 2 < r ^ 2) (hw : 0 ≤ w) : deriv (cutoff r s) w ≤ 0 := by
  rw [deriv_cutoff]
  exact mul_nonpos_of_nonneg_of_nonpos Real.smoothTransition.monotone.deriv_nonneg
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

/-- The cutoff rises on `w ≤ 0`: `0 ≤ χ′(w)`. -/
theorem deriv_cutoff_nonneg {r s w : ℝ} (hsr : s ^ 2 < r ^ 2) (hw : w ≤ 0) : 0 ≤ deriv (cutoff r s) w := by
  rw [deriv_cutoff]
  exact mul_nonneg Real.smoothTransition.monotone.deriv_nonneg
    (div_nonneg (by linarith) (by linarith))

/-- **The cutoff's total variation is `2`**: for `0 ≤ s`, `s² < r²`, `0 ≤ r ≤ R`, `∫_{−R}^{R} |χ′| = 2`. -/
theorem integral_abs_deriv_cutoff {r s R : ℝ} (hs : 0 ≤ s) (hsr : s ^ 2 < r ^ 2) (hr : 0 ≤ r) (hrR : r ≤ R) :
    ∫ w in (-R)..R, |deriv (cutoff r s) w| = 2 := by
  have hc : ContDiff ℝ 1 (cutoff r s) := (cutoff_contDiff r s).of_le (by exact_mod_cast le_top)
  have hdc : Continuous (deriv (cutoff r s)) := hc.continuous_deriv le_rfl
  have hdiff : ∀ w, DifferentiableAt ℝ (cutoff r s) w := fun w => hc.differentiable one_ne_zero w
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun w => |deriv (cutoff r s) w|) volume a b :=
    fun a b => hdc.abs.intervalIntegrable a b
  have hR : 0 ≤ R := hr.trans hrR
  have h0 : cutoff r s 0 = 1 := cutoff_eq_one hsr (by rw [abs_zero]; exact hs)
  have hRz : cutoff r s R = 0 := cutoff_eq_zero hsr hr (by rw [abs_of_nonneg hR]; exact hrR)
  have hmRz : cutoff r s (-R) = 0 := cutoff_eq_zero hsr hr (by rw [abs_neg, abs_of_nonneg hR]; exact hrR)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint (-R) 0) (hint 0 R)]
  have hleft : ∫ w in (-R)..0, |deriv (cutoff r s) w| = 1 := by
    rw [intervalIntegral.integral_congr (g := deriv (cutoff r s)) (fun w hw => by
      rw [Set.uIcc_of_le (by linarith)] at hw
      exact abs_of_nonneg (deriv_cutoff_nonneg hsr hw.2))]
    rw [intervalIntegral.integral_deriv_eq_sub (fun w _ => hdiff w) (hdc.intervalIntegrable _ _), h0, hmRz]
    norm_num
  have hright : ∫ w in (0 : ℝ)..R, |deriv (cutoff r s) w| = 1 := by
    rw [intervalIntegral.integral_congr (g := fun w => -deriv (cutoff r s) w) (fun w hw => by
      rw [Set.uIcc_of_le hR] at hw
      exact abs_of_nonpos (deriv_cutoff_nonpos hsr hw.1))]
    rw [intervalIntegral.integral_neg,
      intervalIntegral.integral_deriv_eq_sub (fun w _ => hdiff w) (hdc.intervalIntegrable _ _), h0, hRz]
    norm_num
  rw [hleft, hright]; norm_num

/-- **The variation of a cutoff window is bounded uniformly in the cutoff**: for `p` of class `C¹` with `|p| ≤ M` on
`[−R, R]`, `∫_{−R}^{R} |(p χ_{r,s})′| ≤ ∫_{−R}^{R} |p′| + 2M`, for every `0 ≤ s`, `s² < r²`, `0 ≤ r ≤ R`. -/
theorem integral_abs_deriv_mul_cutoff_le {p : ℝ → ℝ} (hp : ContDiff ℝ 1 p) {r s R M : ℝ} (hs : 0 ≤ s)
    (hsr : s ^ 2 < r ^ 2) (hr : 0 ≤ r) (hrR : r ≤ R) (hM : ∀ w ∈ Set.Icc (-R) R, |p w| ≤ M) :
    ∫ w in (-R)..R, |deriv (fun w => p w * cutoff r s w) w| ≤ (∫ w in (-R)..R, |deriv p w|) + 2 * M := by
  have hc : ContDiff ℝ 1 (cutoff r s) := (cutoff_contDiff r s).of_le (by exact_mod_cast le_top)
  have hR : -R ≤ R := by linarith
  have hpd : Continuous (deriv p) := hp.continuous_deriv le_rfl
  have hcd : Continuous (deriv (cutoff r s)) := hc.continuous_deriv le_rfl
  have hprod : ∀ w, deriv (fun w => p w * cutoff r s w) w = deriv p w * cutoff r s w + p w * deriv (cutoff r s) w :=
    fun w => deriv_mul (hp.differentiable one_ne_zero w) (hc.differentiable one_ne_zero w)
  have hcont : Continuous (fun w => deriv (fun w => p w * cutoff r s w) w) := by
    simp_rw [hprod]; exact (hpd.mul hc.continuous).add (hp.continuous.mul hcd)
  calc ∫ w in (-R)..R, |deriv (fun w => p w * cutoff r s w) w|
      ≤ ∫ w in (-R)..R, (|deriv p w| + M * |deriv (cutoff r s) w|) := by
        apply intervalIntegral.integral_mono_on hR (hcont.abs.intervalIntegrable _ _)
          ((hpd.abs.add (continuous_const.mul hcd.abs)).intervalIntegrable _ _)
        intro w hw
        rw [hprod]
        calc |deriv p w * cutoff r s w + p w * deriv (cutoff r s) w|
            ≤ |deriv p w * cutoff r s w| + |p w * deriv (cutoff r s) w| := abs_add_le _ _
          _ = |deriv p w| * cutoff r s w + |p w| * |deriv (cutoff r s) w| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (cutoff_nonneg r s w)]
          _ ≤ |deriv p w| * 1 + M * |deriv (cutoff r s) w| := by
            gcongr
            · exact cutoff_le_one r s w
            · exact hM w hw
          _ = |deriv p w| + M * |deriv (cutoff r s) w| := by ring
    _ = (∫ w in (-R)..R, |deriv p w|) + M * ∫ w in (-R)..R, |deriv (cutoff r s) w| := by
        have h1 : Continuous fun w => |deriv p w| := hpd.abs
        have h2 : Continuous fun w => M * |deriv (cutoff r s) w| := continuous_const.mul hcd.abs
        rw [intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
          intervalIntegral.integral_const_mul]
    _ = (∫ w in (-R)..R, |deriv p w|) + 2 * M := by
        rw [integral_abs_deriv_cutoff hs hsr hr hrR]; ring

/-- **Uniform `1/τ` decay of the cutoff windows**: for `p` of class `C¹` with `|p| ≤ M` on `[−R, R]`, every cutoff window
`p χ_{r,s}` (`0 ≤ s`, `s² < r²`, `0 ≤ r ≤ R`) has `|ĝ(τ)| ≤ (∫_{−R}^{R} |p′| + 2M)/|τ|` for `τ ≠ 0`, the same bound for every
`s`: the dominating function for the limit `s → r`. -/
theorem abs_cosTransform_mul_cutoff_le {p : ℝ → ℝ} (hp : ContDiff ℝ 1 p) {r s R M τ : ℝ} (hs : 0 ≤ s)
    (hsr : s ^ 2 < r ^ 2) (hr : 0 ≤ r) (hrR : r ≤ R) (hM : ∀ w ∈ Set.Icc (-R) R, |p w| ≤ M) (hτ : τ ≠ 0) :
    |RH.Thesis.cosTransform (fun w => p w * cutoff r s w) τ| ≤ ((∫ w in (-R)..R, |deriv p w|) + 2 * M) / |τ| := by
  have hc : ContDiff ℝ 1 (cutoff r s) := (cutoff_contDiff r s).of_le (by exact_mod_cast le_top)
  refine (abs_cosTransform_le (hp.mul hc) (hr.trans hrR) (fun w hw => ?_) hτ).trans ?_
  · rw [cutoff_eq_zero hsr hr (hrR.trans hw), mul_zero]
  · gcongr
    exact integral_abs_deriv_mul_cutoff_le hp hs hsr hr hrR hM

end RH.LevelThree
