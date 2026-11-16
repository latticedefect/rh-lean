-- VENDORED from intake/raw/plans_2026-11-08/level_three/Cutoff.lean@50c78592 (whole file, sealed as it is; source sha256 ca19e8e5586ffee0ef6e9e8c063ac297a8eaa8cf3e26e85a7a6d424467b30c17): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Mathlib
import Definitions.Def_RH_Thesis_WeilForm
import Theorems.Thm_RH_Thesis_CC_plancherel_window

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
* **The limit, Plancherel.** With the sharpening `s_k = r(1 − 1/(k + 2)) → r`, `p χ_{r,s_k} → p 1_{(−r,r)}` (the *piece*) pointwise
  (`tendsto_mul_cutoff_sharp`), the transforms converge pointwise (`tendsto_cosTransform_sharp`) under one majorant
  `ĝ² ≤ 2(A² + B²)/(1 + τ²)` (`sq_cosTransform_le`, `sharp_family`), and the sealed `plancherel_window` passes to the limit:
  `∫₀^∞ (piece)^² = π ∫ piece²` (`plancherel_piece`). Same-level windows form a vector space (`window_add`, `window_sub`), which
  polarises it: `∫₀^∞ ĝ₁ ĝ₂ = π ∫ g₁ g₂` (`plancherel_window_mul`); the limit against a piece gives
  `∫₀^∞ ĝ · (piece)^ = π ∫ g · piece` (`plancherel_window_piece`), and so, for `h = g − piece`, `∫₀^∞ ĥ² = π ∫ h²`
  (`plancherel_window_sub_piece`): Plancherel for the complement part of the level-3 split.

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

/-! ## The limit: Plancherel for a polynomial piece -/

open Filter Topology

/-- The piece `p · 1_{(−r, r)}`. -/
noncomputable def piece (p : ℝ → ℝ) (r : ℝ) : ℝ → ℝ := Set.indicator (Set.Ioo (-r) r) p

/-- The sharpening sequence `s_k = r(1 − 1/(k + 2))`, increasing to `r`. -/
noncomputable def sharp (r : ℝ) (k : ℕ) : ℝ := r * (1 - 1 / ((k : ℝ) + 2))

theorem sharp_nonneg {r : ℝ} (hr : 0 ≤ r) (k : ℕ) : 0 ≤ sharp r k := by
  unfold sharp
  apply mul_nonneg hr
  rw [sub_nonneg, div_le_one (by positivity)]; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]

theorem sharp_lt {r : ℝ} (hr : 0 < r) (k : ℕ) : sharp r k < r := by
  unfold sharp
  have : 0 < 1 / ((k : ℝ) + 2) := by positivity
  nlinarith

theorem sharp_sq_lt {r : ℝ} (hr : 0 < r) (k : ℕ) : sharp r k ^ 2 < r ^ 2 :=
  pow_lt_pow_left₀ (sharp_lt hr k) (sharp_nonneg hr.le k) two_ne_zero

theorem tendsto_sharp (r : ℝ) : Tendsto (sharp r) atTop (𝓝 r) := by
  have h : Tendsto (fun k : ℕ => ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have := (tendsto_const_nhds (x := r)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h)
  rw [sub_zero, mul_one] at this
  refine this.congr fun k => ?_
  simp [sharp, one_div]

/-- The sharpened cutoffs converge pointwise to `1_{(−r, r)}`. -/
theorem tendsto_cutoff_sharp {r : ℝ} (hr : 0 < r) (w : ℝ) :
    Tendsto (fun k => cutoff r (sharp r k) w) atTop (𝓝 (Set.indicator (Set.Ioo (-r) r) 1 w)) := by
  by_cases hw : |w| < r
  · have hmem : w ∈ Set.Ioo (-r) r := ⟨by linarith [neg_abs_le w], by linarith [le_abs_self w]⟩
    rw [Set.indicator_of_mem hmem]
    have hev : ∀ᶠ k in atTop, |w| ≤ sharp r k := (tendsto_sharp r).eventually (Ici_mem_nhds hw)
    exact tendsto_const_nhds.congr' (hev.mono fun k hk => (cutoff_eq_one (sharp_sq_lt hr k) hk).symm)
  · have hnot : w ∉ Set.Ioo (-r) r := fun h => hw (abs_lt.2 ⟨by linarith [h.1], h.2⟩)
    rw [Set.indicator_of_notMem hnot]
    exact tendsto_const_nhds.congr fun k => (cutoff_eq_zero (sharp_sq_lt hr k) hr.le (not_lt.1 hw)).symm

/-- `p · χ_{r, s_k} → p · 1_{(−r, r)}` pointwise. -/
theorem tendsto_mul_cutoff_sharp {r : ℝ} (hr : 0 < r) (p : ℝ → ℝ) (w : ℝ) :
    Tendsto (fun k => p w * cutoff r (sharp r k) w) atTop (𝓝 (piece p r w)) := by
  have := (tendsto_cutoff_sharp hr w).const_mul (p w)
  convert this using 2
  unfold piece
  by_cases h : w ∈ Set.Ioo (-r) r
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

/-- The integrable bound `|p| · 1_{[−r, r]}` dominates every `|p χ_{r,s}|`. -/
theorem abs_mul_cutoff_le {r s : ℝ} (hsr : s ^ 2 < r ^ 2) (hr : 0 ≤ r) (p : ℝ → ℝ) (w : ℝ) :
    |p w * cutoff r s w| ≤ Set.indicator (Set.Icc (-r) r) (fun w => |p w|) w := by
  by_cases h : w ∈ Set.Icc (-r) r
  · rw [Set.indicator_of_mem h, abs_mul, abs_of_nonneg (cutoff_nonneg r s w)]
    exact mul_le_of_le_one_right (abs_nonneg _) (cutoff_le_one r s w)
  · rw [Set.indicator_of_notMem h]
    have : r ≤ |w| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at h
      rcases h with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    rw [cutoff_eq_zero hsr hr this, mul_zero, abs_zero]

/-- The cosine transforms of the sharpened cutoff windows converge pointwise to the piece's. -/
theorem tendsto_cosTransform_sharp {r : ℝ} (hr : 0 < r) {p : ℝ → ℝ} (hp : Continuous p) (τ : ℝ) :
    Tendsto (fun k => RH.Thesis.cosTransform (fun w => p w * cutoff r (sharp r k) w) τ) atTop
      (𝓝 (RH.Thesis.cosTransform (piece p r) τ)) := by
  unfold RH.Thesis.cosTransform
  have hc : ∀ s, Continuous (cutoff r s) := fun s => (cutoff_contDiff r s).continuous
  refine tendsto_integral_of_dominated_convergence (fun w => Set.indicator (Set.Icc (-r) r) (fun w => |p w|) w)
    (fun k => ((hp.mul (hc _)).mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).aestronglyMeasurable)
    ((hp.abs.integrableOn_Icc).integrable_indicator measurableSet_Icc) (fun k => ?_) ?_
  · refine Filter.Eventually.of_forall fun w => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
      (abs_mul_cutoff_le (sharp_sq_lt hr k) hr.le p w)
  · exact Filter.Eventually.of_forall fun w => (tendsto_mul_cutoff_sharp hr p w).mul_const _

/-- A `C¹` function vanishing on `|w| ≥ R` has compact support. -/
theorem hasCompactSupport_of_vanish {g : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R) (hsupp : ∀ w, R ≤ |w| → g w = 0) :
    HasCompactSupport g :=
  HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R)) fun w hw => hsupp w (by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hw
    rcases hw with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith)

/-- `τ ↦ f^(τ)` is continuous when `|f| ≤ b` with `b` integrable. -/
theorem continuous_cosTransform_of_le {f b : ℝ → ℝ} (hfm : AEStronglyMeasurable f volume) (hb : Integrable b)
    (hfb : ∀ w, |f w| ≤ b w) : Continuous (RH.Thesis.cosTransform f) := by
  unfold RH.Thesis.cosTransform
  refine continuous_of_dominated (bound := b)
    (fun τ => hfm.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
    (fun τ => Filter.Eventually.of_forall fun w => ?_) hb (Filter.Eventually.of_forall fun w => ?_)
  · rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (hfb w)
  · exact continuous_const.mul (Real.continuous_cos.comp (continuous_id.mul continuous_const))

/-- **The square-integrable majorant**: for `g` of class `C¹` vanishing on `|w| ≥ R`, with `∫ |g| ≤ A` and `∫_{−R}^{R} |g′| ≤ B`,
`ĝ(τ)² ≤ 2(A² + B²)/(1 + τ²)` for `τ > 0`. -/
theorem sq_cosTransform_le {g : ℝ → ℝ} {R A B τ : ℝ} (hg : ContDiff ℝ 1 g) (hR : 0 ≤ R)
    (hsupp : ∀ w, R ≤ |w| → g w = 0) (hA : ∫ w, |g w| ≤ A) (hB : ∫ w in (-R)..R, |deriv g w| ≤ B) (hτ : 0 < τ) :
    RH.Thesis.cosTransform g τ ^ 2 ≤ 2 * (A ^ 2 + B ^ 2) * (1 + τ ^ 2)⁻¹ := by
  have hint : Integrable g := hg.continuous.integrable_of_hasCompactSupport (hasCompactSupport_of_vanish hR hsupp)
  have h1 : |RH.Thesis.cosTransform g τ| ≤ A := by
    unfold RH.Thesis.cosTransform
    calc |∫ w, g w * Real.cos (τ * w)| = ‖∫ w, g w * Real.cos (τ * w)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ w, ‖g w * Real.cos (τ * w)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ w, |g w| := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun w => norm_nonneg _) hint.abs
          (Filter.Eventually.of_forall fun w => ?_)
        dsimp only
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
      _ ≤ A := hA
  have h2 := (abs_cosTransform_le hg hR hsupp hτ.ne').trans (div_le_div_of_nonneg_right hB (abs_nonneg τ))
  rw [abs_of_pos hτ] at h2
  have hA0 : 0 ≤ A := (abs_nonneg _).trans h1
  have hsq1 : RH.Thesis.cosTransform g τ ^ 2 ≤ A ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hB0 : 0 ≤ B := (intervalIntegral.integral_nonneg (by linarith) fun w _ => abs_nonneg _).trans hB
  have hsq2 : RH.Thesis.cosTransform g τ ^ 2 * τ ^ 2 ≤ B ^ 2 := by
    have : RH.Thesis.cosTransform g τ ^ 2 ≤ (B / τ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [div_pow, le_div_iff₀ (by positivity)] at this
    exact this
  rw [show 2 * (A ^ 2 + B ^ 2) * (1 + τ ^ 2)⁻¹ = 2 * (A ^ 2 + B ^ 2) / (1 + τ ^ 2) by ring,
    le_div_iff₀ (by positivity)]
  rcases le_or_gt τ 1 with ht | ht
  · have : τ ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg B, sq_nonneg (RH.Thesis.cosTransform g τ)]
  · nlinarith [sq_nonneg A, sq_nonneg (RH.Thesis.cosTransform g τ)]

/-- **The sharpened family**: for `p` of class `C¹` and `r > 0` there is one `C` with `(p χ_{r,s_k})^(τ)² ≤ C/(1 + τ²)` for every
`k` and `τ > 0`; each `(p χ_{r,s_k})^` and the piece's `(p 1_{(−r,r)})^` are continuous. -/
theorem sharp_family {p : ℝ → ℝ} (hp : ContDiff ℝ 1 p) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, (∀ k τ, 0 < τ →
        RH.Thesis.cosTransform (fun w => p w * cutoff r (sharp r k) w) τ ^ 2 ≤ C * (1 + τ ^ 2)⁻¹) ∧
      (∀ k, Continuous (RH.Thesis.cosTransform (fun w => p w * cutoff r (sharp r k) w))) ∧
      Continuous (RH.Thesis.cosTransform (piece p r)) := by
  have hpc : Continuous p := hp.continuous
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-r) r) hpc.continuousOn
  have hM' : ∀ w ∈ Set.Icc (-r) r, |p w| ≤ M := fun w hw => by simpa [Real.norm_eq_abs] using hM w hw
  set bnd : ℝ → ℝ := fun w => Set.indicator (Set.Icc (-r) r) (fun w => |p w|) w
  have hbnd : Integrable bnd := (hpc.abs.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hc : ContDiff ℝ 1 (cutoff r (sharp r 0)) := (cutoff_contDiff r _).of_le (by exact_mod_cast le_top)
  refine ⟨2 * ((∫ w, bnd w) ^ 2 + ((∫ w in (-r)..r, |deriv p w|) + 2 * M) ^ 2), fun k τ hτ => ?_, fun k => ?_, ?_⟩
  · have hck : ContDiff ℝ 1 (cutoff r (sharp r k)) := (cutoff_contDiff r _).of_le (by exact_mod_cast le_top)
    refine sq_cosTransform_le (hp.mul hck) hr.le (fun w hw => by rw [cutoff_eq_zero (sharp_sq_lt hr k) hr.le hw,
      mul_zero]) ?_ (integral_abs_deriv_mul_cutoff_le hp (sharp_nonneg hr.le k) (sharp_sq_lt hr k) hr.le le_rfl hM') hτ
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun w => abs_nonneg _) hbnd
      (Filter.Eventually.of_forall (abs_mul_cutoff_le (sharp_sq_lt hr k) hr.le p))
  · exact continuous_cosTransform_of_le ((hpc.mul (cutoff_contDiff r _).continuous).aestronglyMeasurable) hbnd
      (abs_mul_cutoff_le (sharp_sq_lt hr k) hr.le p)
  · refine continuous_cosTransform_of_le (hpc.aestronglyMeasurable.indicator measurableSet_Ioo) hbnd fun w => ?_
    by_cases h : w ∈ Set.Ioo (-r) r
    · rw [piece, Set.indicator_of_mem h]
      simp only [bnd, Set.indicator_of_mem (Set.Ioo_subset_Icc_self h), le_refl]
    · rw [piece, Set.indicator_of_notMem h, abs_zero]
      exact Set.indicator_nonneg (fun w _ => abs_nonneg (p w)) w

/-- `(p χ_{r,s_k})² → (p 1_{(−r,r)})²` in `L¹` (dominated by `p² 1_{[−r,r]}`), and the same against a bounded factor. -/
theorem abs_mul_cutoff_sq_le {r s : ℝ} (hsr : s ^ 2 < r ^ 2) (hr : 0 ≤ r) (p : ℝ → ℝ) (w : ℝ) :
    (p w * cutoff r s w) ^ 2 ≤ Set.indicator (Set.Icc (-r) r) (fun w => p w ^ 2) w := by
  have h := abs_mul_cutoff_le hsr hr p w
  by_cases hw : w ∈ Set.Icc (-r) r
  · rw [Set.indicator_of_mem hw] at h ⊢
    rw [← sq_abs, ← sq_abs (p w)]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  · rw [Set.indicator_of_notMem hw] at h ⊢
    rw [abs_nonpos_iff.1 h]; norm_num

/-- **Plancherel for a polynomial piece**, by the cutoff limit: for `p` smooth and even and `r > 0`,
`∫₀^∞ (p 1_{(−r,r)})^(τ)² dτ = π ∫ (p 1_{(−r,r)})²`. -/
theorem plancherel_piece {p : ℝ → ℝ} (hp : ContDiff ℝ (⊤ : ℕ∞) p) (hev : ∀ w, p (-w) = p w) {r : ℝ} (hr : 0 < r) :
    ∫ τ in Set.Ioi (0 : ℝ), RH.Thesis.cosTransform (piece p r) τ ^ 2 = Real.pi * ∫ w, piece p r w ^ 2 := by
  have hp1 : ContDiff ℝ 1 p := hp.of_le (by exact_mod_cast le_top)
  have hpc : Continuous p := hp.continuous
  obtain ⟨C, hdom, hFc, -⟩ := sharp_family hp1 hr
  have hwin : ∀ k, RH.Thesis.IsWindow (Real.exp (2 * r)) (fun w => p w * cutoff r (sharp r k) w) := fun k =>
    isWindow_mul_cutoff hp hev (sharp_sq_lt hr k) hr.le (by rw [Real.log_exp]; linarith)
  have hL : Tendsto (fun k => ∫ τ in Set.Ioi (0 : ℝ),
      RH.Thesis.cosTransform (fun w => p w * cutoff r (sharp r k) w) τ ^ 2) atTop
      (𝓝 (∫ τ in Set.Ioi (0 : ℝ), RH.Thesis.cosTransform (piece p r) τ ^ 2)) := by
    refine tendsto_integral_of_dominated_convergence (fun τ => C * (1 + τ ^ 2)⁻¹)
      (fun k => ((hFc k).pow 2).aestronglyMeasurable)
      (integrable_inv_one_add_sq.const_mul C).integrableOn (fun k => ?_) ?_
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun τ hτ => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hdom k τ hτ
    · exact Filter.Eventually.of_forall fun τ => (tendsto_cosTransform_sharp hr hpc τ).pow 2
  have hR : Tendsto (fun k => Real.pi * ∫ w, (p w * cutoff r (sharp r k) w) ^ 2) atTop
      (𝓝 (Real.pi * ∫ w, piece p r w ^ 2)) := by
    refine Tendsto.const_mul _ (tendsto_integral_of_dominated_convergence
      (fun w => Set.indicator (Set.Icc (-r) r) (fun w => p w ^ 2) w)
      (fun k => ((hpc.mul (cutoff_contDiff r _).continuous).pow 2).aestronglyMeasurable)
      (((hpc.pow 2).integrableOn_Icc).integrable_indicator measurableSet_Icc) (fun k => ?_) ?_)
    · refine Filter.Eventually.of_forall fun w => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact abs_mul_cutoff_sq_le (sharp_sq_lt hr k) hr.le p w
    · exact Filter.Eventually.of_forall fun w => (tendsto_mul_cutoff_sharp hr p w).pow 2
  exact tendsto_nhds_unique hL (hR.congr fun k => (RH.Thesis.CC.plancherel_window (hwin k)).symm)

/-! ## Mixed Plancherel: windows, and a window against a polynomial piece -/

/-- A window vanishes on `|w| ≥ |log x|/2 + 1`. -/
theorem window_vanish {x : ℝ} {g : ℝ → ℝ} (hg : RH.Thesis.IsWindow x g) (w : ℝ) (hw : |Real.log x| / 2 + 1 ≤ |w|) :
    g w = 0 :=
  hg.support w (by linarith [le_abs_self (Real.log x)])

theorem window_contDiff_one {x : ℝ} {g : ℝ → ℝ} (hg : RH.Thesis.IsWindow x g) : ContDiff ℝ 1 g :=
  hg.smooth.of_le (by exact_mod_cast le_top)

theorem window_hasCompactSupport {x : ℝ} {g : ℝ → ℝ} (hg : RH.Thesis.IsWindow x g) : HasCompactSupport g :=
  hasCompactSupport_of_vanish (by positivity) (window_vanish hg)

theorem window_integrable {x : ℝ} {g : ℝ → ℝ} (hg : RH.Thesis.IsWindow x g) : Integrable g :=
  hg.smooth.continuous.integrable_of_hasCompactSupport (window_hasCompactSupport hg)

/-- Same-level windows add. -/
theorem window_add {x : ℝ} {g₁ g₂ : ℝ → ℝ} (h₁ : RH.Thesis.IsWindow x g₁) (h₂ : RH.Thesis.IsWindow x g₂) :
    RH.Thesis.IsWindow x (fun w => g₁ w + g₂ w) where
  smooth := h₁.smooth.add h₂.smooth
  even w := by rw [h₁.even, h₂.even]
  support w hw := by rw [h₁.support w hw, h₂.support w hw, add_zero]

/-- Same-level windows subtract. -/
theorem window_sub {x : ℝ} {g₁ g₂ : ℝ → ℝ} (h₁ : RH.Thesis.IsWindow x g₁) (h₂ : RH.Thesis.IsWindow x g₂) :
    RH.Thesis.IsWindow x (fun w => g₁ w - g₂ w) where
  smooth := h₁.smooth.sub h₂.smooth
  even w := by rw [h₁.even, h₂.even]
  support w hw := by rw [h₁.support w hw, h₂.support w hw, sub_zero]

/-- `f · cos(τ ·)` is integrable for integrable `f`. -/
theorem integrable_mul_cos {f : ℝ → ℝ} (hf : Integrable f) (τ : ℝ) : Integrable fun w => f w * Real.cos (τ * w) :=
  hf.abs.mono' (hf.aestronglyMeasurable.mul
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))

/-- The cosine transform is additive on integrable functions. -/
theorem cosTransform_add {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) (τ : ℝ) :
    RH.Thesis.cosTransform (fun w => f w + g w) τ = RH.Thesis.cosTransform f τ + RH.Thesis.cosTransform g τ := by
  unfold RH.Thesis.cosTransform
  rw [← integral_add (integrable_mul_cos hf τ) (integrable_mul_cos hg τ)]
  congr 1; ext w; ring

/-- The cosine transform is subtractive on integrable functions. -/
theorem cosTransform_sub {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) (τ : ℝ) :
    RH.Thesis.cosTransform (fun w => f w - g w) τ = RH.Thesis.cosTransform f τ - RH.Thesis.cosTransform g τ := by
  unfold RH.Thesis.cosTransform
  rw [← integral_sub (integrable_mul_cos hf τ) (integrable_mul_cos hg τ)]
  congr 1; ext w; ring

/-- `ĝ²` is integrable on `(0, ∞)` for `g` of class `C¹` vanishing on `|w| ≥ R`. -/
theorem integrableOn_sq_cosTransform {g : ℝ → ℝ} {R : ℝ} (hg : ContDiff ℝ 1 g) (hR : 0 ≤ R)
    (hsupp : ∀ w, R ≤ |w| → g w = 0) :
    IntegrableOn (fun τ => RH.Thesis.cosTransform g τ ^ 2) (Set.Ioi 0) := by
  have hint : Integrable g := hg.continuous.integrable_of_hasCompactSupport (hasCompactSupport_of_vanish hR hsupp)
  have hcont : Continuous (RH.Thesis.cosTransform g) :=
    continuous_cosTransform_of_le hg.continuous.aestronglyMeasurable hint.abs fun w => le_rfl
  refine Integrable.mono' ((integrable_inv_one_add_sq.const_mul
    (2 * ((∫ w, |g w|) ^ 2 + (∫ w in (-R)..R, |deriv g w|) ^ 2))).integrableOn)
    (hcont.pow 2).aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).2
      (Filter.Eventually.of_forall fun τ hτ => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact sq_cosTransform_le hg hR hsupp le_rfl le_rfl hτ

theorem window_integrableOn_sq {x : ℝ} {g : ℝ → ℝ} (hg : RH.Thesis.IsWindow x g) :
    IntegrableOn (fun τ => RH.Thesis.cosTransform g τ ^ 2) (Set.Ioi 0) :=
  integrableOn_sq_cosTransform (window_contDiff_one hg) (by positivity) (window_vanish hg)

theorem window_integrable_sq {x : ℝ} {g : ℝ → ℝ} (hg : RH.Thesis.IsWindow x g) : Integrable fun w => g w ^ 2 :=
  (hg.smooth.continuous.pow 2).integrable_of_hasCompactSupport
    (hasCompactSupport_of_vanish (R := |Real.log x| / 2 + 1) (by positivity) fun w hw => by
      show g w ^ 2 = 0
      rw [window_vanish hg w hw]; norm_num)

/-- **Plancherel, bilinear**: for two windows of the same level, `∫₀^∞ ĝ₁ ĝ₂ = π ∫ g₁ g₂`. -/
theorem plancherel_window_mul {x : ℝ} {g₁ g₂ : ℝ → ℝ} (h₁ : RH.Thesis.IsWindow x g₁) (h₂ : RH.Thesis.IsWindow x g₂) :
    ∫ τ in Set.Ioi (0 : ℝ), RH.Thesis.cosTransform g₁ τ * RH.Thesis.cosTransform g₂ τ =
      Real.pi * ∫ w, g₁ w * g₂ w := by
  have ep : ∀ τ, RH.Thesis.cosTransform (fun w => g₁ w + g₂ w) τ =
      RH.Thesis.cosTransform g₁ τ + RH.Thesis.cosTransform g₂ τ :=
    cosTransform_add (window_integrable h₁) (window_integrable h₂)
  have em : ∀ τ, RH.Thesis.cosTransform (fun w => g₁ w - g₂ w) τ =
      RH.Thesis.cosTransform g₁ τ - RH.Thesis.cosTransform g₂ τ :=
    cosTransform_sub (window_integrable h₁) (window_integrable h₂)
  have hp : ∫ τ in Set.Ioi (0 : ℝ), (RH.Thesis.cosTransform g₁ τ + RH.Thesis.cosTransform g₂ τ) ^ 2 =
      Real.pi * ∫ w, (g₁ w + g₂ w) ^ 2 := by
    have := RH.Thesis.CC.plancherel_window (window_add h₁ h₂)
    simp only [ep] at this; exact this
  have hm : ∫ τ in Set.Ioi (0 : ℝ), (RH.Thesis.cosTransform g₁ τ - RH.Thesis.cosTransform g₂ τ) ^ 2 =
      Real.pi * ∫ w, (g₁ w - g₂ w) ^ 2 := by
    have := RH.Thesis.CC.plancherel_window (window_sub h₁ h₂)
    simp only [em] at this; exact this
  have ip : IntegrableOn (fun τ => (RH.Thesis.cosTransform g₁ τ + RH.Thesis.cosTransform g₂ τ) ^ 2) (Set.Ioi 0) := by
    have := window_integrableOn_sq (window_add h₁ h₂)
    simp only [ep] at this; exact this
  have im : IntegrableOn (fun τ => (RH.Thesis.cosTransform g₁ τ - RH.Thesis.cosTransform g₂ τ) ^ 2) (Set.Ioi 0) := by
    have := window_integrableOn_sq (window_sub h₁ h₂)
    simp only [em] at this; exact this
  have key : ∫ τ in Set.Ioi (0 : ℝ), RH.Thesis.cosTransform g₁ τ * RH.Thesis.cosTransform g₂ τ =
      ((∫ τ in Set.Ioi (0 : ℝ), (RH.Thesis.cosTransform g₁ τ + RH.Thesis.cosTransform g₂ τ) ^ 2) -
        ∫ τ in Set.Ioi (0 : ℝ), (RH.Thesis.cosTransform g₁ τ - RH.Thesis.cosTransform g₂ τ) ^ 2) / 4 := by
    rw [← integral_sub ip im, eq_div_iff (by norm_num : (4 : ℝ) ≠ 0), ← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
    ring
  have gkey : ∫ w, g₁ w * g₂ w = ((∫ w, (g₁ w + g₂ w) ^ 2) - ∫ w, (g₁ w - g₂ w) ^ 2) / 4 := by
    rw [← integral_sub (window_integrable_sq (window_add h₁ h₂)) (window_integrable_sq (window_sub h₁ h₂)),
      eq_div_iff (by norm_num : (4 : ℝ) ≠ 0), ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only; ring
  rw [key, gkey, hp, hm]; ring

theorem window_continuous_cosTransform {x : ℝ} {g : ℝ → ℝ} (hg : RH.Thesis.IsWindow x g) :
    Continuous (RH.Thesis.cosTransform g) :=
  continuous_cosTransform_of_le hg.smooth.continuous.aestronglyMeasurable (window_integrable hg).abs fun _ => le_rfl

theorem piece_integrable {p : ℝ → ℝ} (hpc : Continuous p) (r : ℝ) : Integrable (piece p r) :=
  (hpc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).integrable_indicator measurableSet_Ioo

/-- The piece's transform has the same square-integrable majorant as the sharpened family. -/
theorem piece_sq_le {p : ℝ → ℝ} (hp : ContDiff ℝ 1 p) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, ∀ τ, 0 < τ → RH.Thesis.cosTransform (piece p r) τ ^ 2 ≤ C * (1 + τ ^ 2)⁻¹ := by
  obtain ⟨C, hdom, -, -⟩ := sharp_family hp hr
  exact ⟨C, fun τ hτ => le_of_tendsto' ((tendsto_cosTransform_sharp hr hp.continuous τ).pow 2) fun k => hdom k τ hτ⟩

theorem piece_integrableOn_sq {p : ℝ → ℝ} (hp : ContDiff ℝ 1 p) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun τ => RH.Thesis.cosTransform (piece p r) τ ^ 2) (Set.Ioi 0) := by
  obtain ⟨C, hC⟩ := piece_sq_le hp hr
  obtain ⟨_, -, -, hcont⟩ := sharp_family hp hr
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul C).integrableOn (hcont.pow 2).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun τ hτ => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact hC τ hτ

/-- A product of two functions with square-integrable transforms is integrable on `(0, ∞)`. -/
theorem integrableOn_mul_of_sq {F G : ℝ → ℝ} (hF : Continuous F) (hG : Continuous G)
    (iF : IntegrableOn (fun τ => F τ ^ 2) (Set.Ioi 0)) (iG : IntegrableOn (fun τ => G τ ^ 2) (Set.Ioi 0)) :
    IntegrableOn (fun τ => F τ * G τ) (Set.Ioi 0) := by
  refine Integrable.mono' ((iF.add iG).div_const 2) (hF.mul hG).aestronglyMeasurable
    (Filter.Eventually.of_forall fun τ => ?_)
  show ‖F τ * G τ‖ ≤ (F τ ^ 2 + G τ ^ 2) / 2
  rw [Real.norm_eq_abs, abs_mul, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  nlinarith [sq_nonneg (|F τ| - |G τ|), sq_abs (F τ), sq_abs (G τ)]

/-- **Plancherel, a window against a polynomial piece**, by the cutoff limit: for `p` smooth and even, `r > 0` and `g` a
level-`e^{2r}` window, `∫₀^∞ ĝ · (p 1_{(−r,r)})^ = π ∫ g · p 1_{(−r,r)}`. -/
theorem plancherel_window_piece {p : ℝ → ℝ} (hp : ContDiff ℝ (⊤ : ℕ∞) p) (hev : ∀ w, p (-w) = p w) {r : ℝ}
    (hr : 0 < r) {g : ℝ → ℝ} (hg : RH.Thesis.IsWindow (Real.exp (2 * r)) g) :
    ∫ τ in Set.Ioi (0 : ℝ), RH.Thesis.cosTransform g τ * RH.Thesis.cosTransform (piece p r) τ =
      Real.pi * ∫ w, g w * piece p r w := by
  have hp1 : ContDiff ℝ 1 p := hp.of_le (by exact_mod_cast le_top)
  have hpc : Continuous p := hp.continuous
  obtain ⟨C, hdom, hFc, -⟩ := sharp_family hp1 hr
  have hwin : ∀ k, RH.Thesis.IsWindow (Real.exp (2 * r)) (fun w => p w * cutoff r (sharp r k) w) := fun k =>
    isWindow_mul_cutoff hp hev (sharp_sq_lt hr k) hr.le (by rw [Real.log_exp]; linarith)
  have hgc := window_continuous_cosTransform hg
  have hL : Tendsto (fun k => ∫ τ in Set.Ioi (0 : ℝ), RH.Thesis.cosTransform g τ *
      RH.Thesis.cosTransform (fun w => p w * cutoff r (sharp r k) w) τ) atTop
      (𝓝 (∫ τ in Set.Ioi (0 : ℝ), RH.Thesis.cosTransform g τ * RH.Thesis.cosTransform (piece p r) τ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun τ => (RH.Thesis.cosTransform g τ ^ 2 + C * (1 + τ ^ 2)⁻¹) / 2)
      (fun k => (hgc.mul (hFc k)).aestronglyMeasurable)
      (((window_integrableOn_sq hg).add (integrable_inv_one_add_sq.const_mul C).integrableOn).div_const 2)
      (fun k => ?_) ?_
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun τ hτ => ?_)
      have h := hdom k τ hτ
      rw [Real.norm_eq_abs, abs_mul, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      nlinarith [sq_nonneg (|RH.Thesis.cosTransform g τ| -
        |RH.Thesis.cosTransform (fun w => p w * cutoff r (sharp r k) w) τ|),
        sq_abs (RH.Thesis.cosTransform g τ), sq_abs (RH.Thesis.cosTransform (fun w => p w * cutoff r (sharp r k) w) τ)]
    · exact Filter.Eventually.of_forall fun τ => tendsto_const_nhds.mul (tendsto_cosTransform_sharp hr hpc τ)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-r) r) hpc.continuousOn
  have hM' : ∀ w ∈ Set.Icc (-r) r, |p w| ≤ M := fun w hw => by simpa [Real.norm_eq_abs] using hM w hw
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM' 0 ⟨by linarith, by linarith⟩)
  have hR : Tendsto (fun k => Real.pi * ∫ w, g w * (p w * cutoff r (sharp r k) w)) atTop
      (𝓝 (Real.pi * ∫ w, g w * piece p r w)) := by
    refine Tendsto.const_mul _ (tendsto_integral_of_dominated_convergence (fun w => M * |g w|)
      (fun k => (hg.smooth.continuous.mul (hpc.mul (cutoff_contDiff r _).continuous)).aestronglyMeasurable)
      ((window_integrable hg).abs.const_mul M) (fun k => Filter.Eventually.of_forall fun w => ?_) ?_)
    · rw [Real.norm_eq_abs, abs_mul, mul_comm M]
      refine mul_le_mul_of_nonneg_left ((abs_mul_cutoff_le (sharp_sq_lt hr k) hr.le p w).trans ?_) (abs_nonneg _)
      by_cases hw : w ∈ Set.Icc (-r) r
      · rw [Set.indicator_of_mem hw]; exact hM' w hw
      · rw [Set.indicator_of_notMem hw]; exact hM0
    · exact Filter.Eventually.of_forall fun w => (tendsto_mul_cutoff_sharp hr p w).const_mul (g w)
  exact tendsto_nhds_unique hL (hR.congr fun k => (plancherel_window_mul hg (hwin k)).symm)

/-- **Plancherel for a window minus a polynomial piece**: for `p` smooth and even, `r > 0`, `g` a level-`e^{2r}` window and
`h = g − p 1_{(−r,r)}`, `∫₀^∞ ĥ² = π ∫ h²`. -/
theorem plancherel_window_sub_piece {p : ℝ → ℝ} (hp : ContDiff ℝ (⊤ : ℕ∞) p) (hev : ∀ w, p (-w) = p w) {r : ℝ}
    (hr : 0 < r) {g : ℝ → ℝ} (hg : RH.Thesis.IsWindow (Real.exp (2 * r)) g) :
    ∫ τ in Set.Ioi (0 : ℝ), RH.Thesis.cosTransform (fun w => g w - piece p r w) τ ^ 2 =
      Real.pi * ∫ w, (g w - piece p r w) ^ 2 := by
  have hp1 : ContDiff ℝ 1 p := hp.of_le (by exact_mod_cast le_top)
  have hpc : Continuous p := hp.continuous
  obtain ⟨_, -, -, hqc⟩ := sharp_family hp1 hr
  have hgc := window_continuous_cosTransform hg
  have e : ∀ τ, RH.Thesis.cosTransform (fun w => g w - piece p r w) τ =
      RH.Thesis.cosTransform g τ - RH.Thesis.cosTransform (piece p r) τ :=
    cosTransform_sub (window_integrable hg) (piece_integrable hpc r)
  simp only [e]
  have iG := window_integrableOn_sq hg
  have iQ := piece_integrableOn_sq hp1 hr
  have iGQ := integrableOn_mul_of_sq hgc hqc iG iQ
  have i1 : IntegrableOn (fun τ => RH.Thesis.cosTransform g τ ^ 2 -
      2 * (RH.Thesis.cosTransform g τ * RH.Thesis.cosTransform (piece p r) τ)) (Set.Ioi 0) := iG.sub (iGQ.const_mul 2)
  have i2 : IntegrableOn (fun τ => 2 * (RH.Thesis.cosTransform g τ * RH.Thesis.cosTransform (piece p r) τ))
      (Set.Ioi 0) := iGQ.const_mul 2
  have lhs : ∫ τ in Set.Ioi (0 : ℝ), (RH.Thesis.cosTransform g τ - RH.Thesis.cosTransform (piece p r) τ) ^ 2 =
      (∫ τ in Set.Ioi (0 : ℝ), RH.Thesis.cosTransform g τ ^ 2)
        - 2 * (∫ τ in Set.Ioi (0 : ℝ), RH.Thesis.cosTransform g τ * RH.Thesis.cosTransform (piece p r) τ)
        + ∫ τ in Set.Ioi (0 : ℝ), RH.Thesis.cosTransform (piece p r) τ ^ 2 := by
    have : ∫ τ in Set.Ioi (0 : ℝ), (RH.Thesis.cosTransform g τ - RH.Thesis.cosTransform (piece p r) τ) ^ 2 =
        ∫ τ in Set.Ioi (0 : ℝ), ((RH.Thesis.cosTransform g τ ^ 2 -
          2 * (RH.Thesis.cosTransform g τ * RH.Thesis.cosTransform (piece p r) τ)) +
          RH.Thesis.cosTransform (piece p r) τ ^ 2) := by
      congr 1; ext τ; ring
    rw [this, integral_add i1 iQ, integral_sub iG i2, integral_const_mul]
  have hgi := window_integrable hg
  have hqi := piece_integrable hpc r
  have ig2 := window_integrable_sq hg
  have iq2 : Integrable fun w => piece p r w ^ 2 := by
    have : (fun w => piece p r w ^ 2) = Set.indicator (Set.Ioo (-r) r) (fun w => p w ^ 2) := by
      ext w; by_cases h : w ∈ Set.Ioo (-r) r
      · simp [piece, Set.indicator_of_mem h]
      · simp [piece, Set.indicator_of_notMem h]
    rw [this]
    exact ((hpc.pow 2).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).integrable_indicator measurableSet_Ioo
  have igq : Integrable fun w => g w * piece p r w := by
    obtain ⟨G, hG⟩ := hg.smooth.continuous.bounded_above_of_compact_support (window_hasCompactSupport hg)
    refine (hqi.abs.const_mul G).mono' (hg.smooth.continuous.aestronglyMeasurable.mul hqi.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun w => ?_)
    rw [norm_mul, Real.norm_eq_abs (piece p r w)]
    exact mul_le_mul_of_nonneg_right (hG w) (abs_nonneg _)
  have j1 : Integrable fun w => g w ^ 2 - 2 * (g w * piece p r w) := ig2.sub (igq.const_mul 2)
  have j2 : Integrable fun w => 2 * (g w * piece p r w) := igq.const_mul 2
  have rhs : ∫ w, (g w - piece p r w) ^ 2 =
      (∫ w, g w ^ 2) - 2 * (∫ w, g w * piece p r w) + ∫ w, piece p r w ^ 2 := by
    have : ∫ w, (g w - piece p r w) ^ 2 = ∫ w, ((g w ^ 2 - 2 * (g w * piece p r w)) + piece p r w ^ 2) := by
      congr 1; ext w; ring
    rw [this, integral_add j1 iq2, integral_sub ig2 j2, integral_const_mul]
  rw [lhs, rhs, RH.Thesis.CC.plancherel_window hg, plancherel_window_piece hp hev hr hg, plancherel_piece hp hev hr]
  ring

end RH.LevelThree
