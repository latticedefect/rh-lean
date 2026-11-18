-- VENDORED from intake/raw/plans_2026-11-17/real_axis_door/KernelLimit.lean@81dd688a8 (whole file, sealed as it is; source sha256 0822f525fd0c5f9b0e714cab97d771fab90c315a18547fb6df4502a407e8c8e2): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
/-
The whole-line form of the cut kernel against a window tends to that of the kernel (step 4 of `NOTES.md` §8), and
with step 3 the kernel of `ξ` is a null vector of the whole-line form (`kernelNull`).

`B_∞(g, h)` has three parts. For `g = Φ_X → Φ`:
* the pole moment converges by dominated convergence (`|Φ| e^{|w|/2}` is integrable);
* the archimedean pairing converges by dominated convergence in `τ`: `|Φ̂_X| ≤ ∫ |Φ|` for every `X`, and for a window
  `h` the product `ĥ · k` is integrable on `(0, ∞)` (`ĥ` decays like `τ⁻⁴`, `k` grows at most linearly);
* the comb is an infinite sum for `Φ`; its term at `n` is at most a constant times `n⁻²`, uniformly in `X`, because
  `h` has compact support and `∫ |Φ| e^{3|w|}` is finite.

Compiled as a module with the folder's `test.sh` (it imports `KernelCut` by stem).
-/
import Vendor.Whole.Nov17.KernelCut
import Theorems.Thm_RH_OddPrimeTwo_isWindow_deriv2
import Theorems.Thm_RH_Thesis_CC_window_hasCompactSupport

namespace RH.Connections.NullWindow

open MeasureTheory Set Filter Topology RH.Thesis RH.Thesis.Xi RH.ConnectWeil RH.EFBridge
open scoped ArithmeticFunction

/-! ### Dominated convergence for the cuts -/

theorem xiKernel_integrable : Integrable xiKernel := by
  have h := xiKernel_integrable_mul_exp_abs 0
  simpa using h

/-- The integral of the cut against a weight of at most exponential size tends to that of the kernel. -/
theorem integral_xiCut_mul_tendsto {φ : ℝ → ℝ} (hφ : Measurable φ) {c B : ℝ}
    (hB : ∀ w, |φ w| ≤ B * Real.exp (c * |w|)) :
    Tendsto (fun X : ℝ => ∫ w, xiCut X w * φ w) atTop (𝓝 (∫ w, xiKernel w * φ w)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun w : ℝ => B * (|xiKernel w| * Real.exp (c * |w|))) ?_ ?_
    ((xiKernel_abs_integrable c).const_mul B) ?_
  · exact Eventually.of_forall fun X => ((xiCut_measurable X).mul hφ).aestronglyMeasurable
  · refine Eventually.of_forall fun X => Eventually.of_forall fun w => ?_
    rw [Real.norm_eq_abs, abs_mul]
    calc |xiCut X w| * |φ w| ≤ |xiKernel w| * (B * Real.exp (c * |w|)) :=
          mul_le_mul (abs_xiCut_le X w) (hB w) (abs_nonneg _) (abs_nonneg _)
      _ = B * (|xiKernel w| * Real.exp (c * |w|)) := by ring
  · exact Eventually.of_forall fun w => (xiCut_tendsto w).mul_const _

/-! ### The pole moment -/

theorem poleMoment_xiCut_tendsto :
    Tendsto (fun X : ℝ => poleMoment (xiCut X)) atTop (𝓝 (poleMoment xiKernel)) := by
  unfold poleMoment
  refine integral_xiCut_mul_tendsto (c := 1 / 2) (B := 1) (by fun_prop) fun w => ?_
  rw [Real.abs_exp, one_mul]
  refine Real.exp_le_exp.mpr ?_
  have := neg_abs_le w
  linarith

/-! ### The archimedean pairing -/

theorem cosTransform_xiCut_tendsto (τ : ℝ) :
    Tendsto (fun X : ℝ => cosTransform (xiCut X) τ) atTop (𝓝 (cosTransform xiKernel τ)) := by
  unfold cosTransform
  refine integral_xiCut_mul_tendsto (c := 0) (B := 1) (by fun_prop) fun w => ?_
  rw [zero_mul, Real.exp_zero, mul_one]
  exact Real.abs_cos_le_one _

/-- The cosine transforms of the cuts are bounded by `∫ |Φ|`, uniformly in the cut. -/
theorem abs_cosTransform_xiCut_le (X τ : ℝ) : |cosTransform (xiCut X) τ| ≤ ∫ u, |xiKernel u| := by
  have hpt : ∀ w, ‖xiCut X w * Real.cos (τ * w)‖ ≤ |xiKernel w| := by
    intro w
    rw [Real.norm_eq_abs, abs_mul]
    calc |xiCut X w| * |Real.cos (τ * w)| ≤ |xiKernel w| * 1 :=
          mul_le_mul (abs_xiCut_le X w) (Real.abs_cos_le_one _) (abs_nonneg _) (abs_nonneg _)
      _ = |xiKernel w| := mul_one _
  exact norm_integral_le_of_norm_le (f := fun w => xiCut X w * Real.cos (τ * w)) xiKernel_integrable.abs
    (Eventually.of_forall hpt)

/-- For a window, the cosine transform at `τ` is the real part of the transform at `iτ`. -/
theorem cosTransform_eq_re {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (τ : ℝ) :
    cosTransform g τ = (cTransform g ((τ : ℂ) * Complex.I)).re := by
  have hρ : ((1 / 2 : ℂ) + (τ : ℂ) * Complex.I).re = 1 / 2 := by simp
  have him : ((1 / 2 : ℂ) + (τ : ℂ) * Complex.I).im = τ := by simp
  have h1 := cosTransform_eq_coshPart g hρ
  rw [him] at h1
  rw [h1, coshPart_eq_re hg]
  congr 2
  ring

/-- **A window's cosine transform decays like `τ⁻⁴`**: `|ĥ(τ)| (1 + τ⁴) ≤ D`. On the route: with the linear growth of
the archimedean kernel it makes `ĥ · k` integrable. -/
theorem cosTransform_decay4 {y : ℝ} {h : ℝ → ℝ} (hh : IsWindow y h) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ τ : ℝ, |cosTransform h τ| * (1 + τ ^ 4) ≤ D := by
  have hh2 : IsWindow y (deriv (deriv h)) := RH.OddPrimeTwo.isWindow_deriv2 hh
  have hd1 := contDiff_infty_iff_deriv.mp hh2.smooth
  have hd2 := contDiff_infty_iff_deriv.mp hd1.2
  set a : ℝ := Real.log y / 2 with ha
  set h4 : ℝ → ℝ := deriv (deriv (deriv (deriv h))) with hh4
  have hs4 : ∀ t, a < |t| → h4 t = 0 := deriv_zero_of_support (deriv_zero_of_support hh2.support)
  set C0 : ℝ := Real.exp (a / 2) * ∫ t, |h t| with hC0
  set C4 : ℝ := Real.exp (a / 2) * ∫ t, |h4 t| with hC4
  have hC0n : 0 ≤ C0 := mul_nonneg (Real.exp_pos _).le (integral_nonneg fun t => abs_nonneg _)
  have hC4n : 0 ≤ C4 := mul_nonneg (Real.exp_pos _).le (integral_nonneg fun t => abs_nonneg _)
  refine ⟨C0 + C4, by linarith, fun τ => ?_⟩
  set z : ℂ := (τ : ℂ) * Complex.I with hz
  have hzre : z.re = 0 := by simp [hz]
  have hzabs : |z.re| ≤ 1 / 2 := by rw [hzre, abs_zero]; norm_num
  have hzn : ‖z‖ = |τ| := by simp [hz]
  set T : ℂ := cTransform h z with hT
  have hT0 : ‖T‖ ≤ C0 := norm_cTransform_le hh.smooth.continuous hh.support hzabs
  have hre : |cosTransform h τ| ≤ ‖T‖ := by
    rw [cosTransform_eq_re hh τ]
    exact Complex.abs_re_le_norm _
  have hT4 : ‖T‖ * τ ^ 4 ≤ C4 := by
    by_cases hτ : τ = 0
    · rw [hτ]; simpa using hC4n
    · have hz0 : z ≠ 0 := by
        intro h0
        have : ‖z‖ = 0 := by rw [h0, norm_zero]
        rw [hzn] at this
        exact hτ (abs_eq_zero.mp this)
      have h3 : ‖cTransform h4 z‖ ≤ C4 := norm_cTransform_le hd2.2.continuous hs4 hzabs
      have hτ4 : (0 : ℝ) < τ ^ 4 := by positivity
      have e : T = (1 / z ^ 2) * ((1 / z ^ 2) * cTransform h4 z) := by
        rw [hT, cTransform_eq_deriv2 hh hz0, cTransform_eq_deriv2 hh2 hz0]
      have hn : ‖T‖ = ‖cTransform h4 z‖ / τ ^ 4 := by
        rw [e, norm_mul, norm_mul, norm_div, norm_one, norm_pow, hzn, sq_abs]
        field_simp
      rw [hn, div_mul_cancel₀ _ hτ4.ne']
      exact h3
  have hTn : 0 ≤ ‖T‖ := norm_nonneg T
  have hτ4n : (0 : ℝ) ≤ τ ^ 4 := by positivity
  calc |cosTransform h τ| * (1 + τ ^ 4) ≤ ‖T‖ * (1 + τ ^ 4) :=
        mul_le_mul_of_nonneg_right hre (by linarith)
    _ = ‖T‖ + ‖T‖ * τ ^ 4 := by ring
    _ ≤ C0 + C4 := add_le_add hT0 hT4

/-- **For a window `h`, `ĥ · k` is integrable on `(0, ∞)`** (`k` the archimedean kernel). On the route: the
dominating function for the archimedean pairing of the cuts. -/
theorem window_cos_arch_integrable {y : ℝ} {h : ℝ → ℝ} (hh : IsWindow y h) :
    IntegrableOn (fun τ : ℝ => cosTransform h τ * archKernel τ) (Ioi 0) := by
  obtain ⟨D, hD0, hD⟩ := cosTransform_decay4 hh
  set Ck : ℝ := ∑' n : ℕ, 4 / ((n : ℝ) + 1) ^ 2 with hCk
  have hCk0 : 0 ≤ Ck := tsum_nonneg fun n => by positivity
  set K1 : ℝ := |archKernel 0| + Ck with hK1
  have hK10 : 0 ≤ K1 := by positivity
  have hmeas : AEStronglyMeasurable (fun τ => cosTransform h τ * archKernel τ) volume :=
    ((RH.ConnectWeil.cosTransform_continuous hh).measurable.mul
      RH.ConnectWeil.archKernel_measurable).aestronglyMeasurable
  have hint : IntegrableOn (fun τ : ℝ => (4 * D * K1) * (1 + τ ^ 2)⁻¹) (Ioi 0) :=
    (integrable_inv_one_add_sq.const_mul _).integrableOn
  refine Integrable.mono' hint hmeas.restrict ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun τ hτ => ?_)
  have hτ' : 0 < τ := hτ
  have habs : |archKernel τ| ≤ K1 * (1 + τ) := by
    have := RH.ConnectWeil.archKernel_abs_le τ
    rw [abs_of_pos hτ'] at this
    rw [hK1]; nlinarith [abs_nonneg (archKernel 0)]
  have hpoly : (1 + τ) * (1 + τ ^ 2) ≤ 4 * (1 + τ ^ 4) := by
    have h4 : (0 : ℝ) ≤ τ ^ 4 := by positivity
    rcases le_total τ 1 with h1 | h1
    · have a1 : τ ^ 2 ≤ 1 := by nlinarith
      have a2 : (1 + τ) * (1 + τ ^ 2) ≤ 2 * 2 :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
      linarith
    · have b1 : 1 ≤ τ ^ 2 := by nlinarith
      have b2 : (1 + τ) * (1 + τ ^ 2) ≤ (2 * τ) * (2 * τ ^ 2) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      have b3 : τ ^ 3 ≤ τ ^ 4 := by
        have := mul_nonneg (pow_nonneg hτ'.le 3) (sub_nonneg.mpr h1)
        nlinarith
      have b4 : (2 * τ) * (2 * τ ^ 2) = 4 * τ ^ 3 := by ring
      linarith
  have hc0 : 0 ≤ |cosTransform h τ| := abs_nonneg _
  rw [Real.norm_eq_abs, abs_mul, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc |cosTransform h τ| * |archKernel τ| * (1 + τ ^ 2)
      ≤ |cosTransform h τ| * (K1 * (1 + τ)) * (1 + τ ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habs hc0) (by positivity)
    _ = (|cosTransform h τ| * K1) * ((1 + τ) * (1 + τ ^ 2)) := by ring
    _ ≤ (|cosTransform h τ| * K1) * (4 * (1 + τ ^ 4)) :=
        mul_le_mul_of_nonneg_left hpoly (mul_nonneg hc0 hK10)
    _ = 4 * K1 * (|cosTransform h τ| * (1 + τ ^ 4)) := by ring
    _ ≤ 4 * K1 * D := mul_le_mul_of_nonneg_left (hD τ) (by positivity)
    _ = 4 * D * K1 := by ring

/-- The archimedean pairing of the cut with a window tends to that of the kernel. -/
theorem arch_xiCut_tendsto {y : ℝ} {h : ℝ → ℝ} (hh : IsWindow y h) :
    Tendsto (fun X : ℝ => ∫ τ in Ioi (0 : ℝ), cosTransform (xiCut X) τ * cosTransform h τ * archKernel τ) atTop
      (𝓝 (∫ τ in Ioi (0 : ℝ), cosTransform xiKernel τ * cosTransform h τ * archKernel τ)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun τ : ℝ => (∫ u, |xiKernel u|) * |cosTransform h τ * archKernel τ|) ?_ ?_
    ((Integrable.abs (window_cos_arch_integrable hh)).const_mul _) ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with X hX
    exact (((RH.ConnectWeil.cosTransform_continuous (xiCut_isWindow hX)).mul
      (RH.ConnectWeil.cosTransform_continuous hh)).measurable.mul
        RH.ConnectWeil.archKernel_measurable).aestronglyMeasurable
  · refine Eventually.of_forall fun X => Eventually.of_forall fun τ => ?_
    rw [Real.norm_eq_abs, mul_assoc, abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_cosTransform_xiCut_le X τ) (abs_nonneg _)
  · exact Eventually.of_forall fun τ => ((cosTransform_xiCut_tendsto τ).mul_const _).mul_const _

/-! ### The comb -/

/-- `∫ h(w) g(w + t) dw = ∫ g(w) h(w − t) dw`. -/
theorem crossAutocorr_swap (g h : ℝ → ℝ) (t : ℝ) : crossAutocorr h g t = crossAutocorr g h (-t) := by
  unfold crossAutocorr
  have e := integral_add_right_eq_self (μ := (volume : Measure ℝ)) (fun w => g w * h (w + -t)) t
  rw [← e]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  show h w * g (w + t) = g (w + t) * h (w + t + -t)
  rw [add_neg_cancel_right, mul_comm]

/-- A window is bounded. -/
theorem window_bounded {y : ℝ} {h : ℝ → ℝ} (hh : IsWindow y h) : ∃ H : ℝ, ∀ w, |h w| ≤ H :=
  hh.smooth.continuous.bounded_above_of_compact_support (RH.Thesis.CC.window_hasCompactSupport hh)

theorem crossAutocorr_xiCut_tendsto {y : ℝ} {h : ℝ → ℝ} (hh : IsWindow y h) (s : ℝ) :
    Tendsto (fun X : ℝ => crossAutocorr (xiCut X) h s) atTop (𝓝 (crossAutocorr xiKernel h s)) := by
  obtain ⟨H, hH⟩ := window_bounded hh
  unfold crossAutocorr
  refine integral_xiCut_mul_tendsto (c := 0) (B := H)
    (hh.smooth.continuous.comp (continuous_id.add continuous_const)).measurable fun w => ?_
  rw [zero_mul, Real.exp_zero, mul_one]
  exact hH _

/-- **The cross-correlation of a function under the kernel with a window decays exponentially in the shift.** For
`|g| ≤ |Φ|`, a window `h` of level `y` bounded by `H`, and `c ≥ 0`:
`|∫ g(w) h(w + s) dw| ≤ H e^{c (log y)/2} e^{−c|s|} ∫ |Φ| e^{c|w|}`. On the route: the summable bound for the comb. -/
theorem abs_crossAutocorr_le {g : ℝ → ℝ} (hg : ∀ w, |g w| ≤ |xiKernel w|) {y : ℝ} {h : ℝ → ℝ}
    (hh : IsWindow y h) {H : ℝ} (hH : ∀ w, |h w| ≤ H) {c : ℝ} (hc : 0 ≤ c) (s : ℝ) :
    |crossAutocorr g h s| ≤ H * Real.exp (c * (Real.log y / 2)) * Real.exp (-(c * |s|))
      * ∫ w, |xiKernel w| * Real.exp (c * |w|) := by
  have hH0 : 0 ≤ H := (abs_nonneg (h 0)).trans (hH 0)
  set A : ℝ := H * Real.exp (c * (Real.log y / 2)) * Real.exp (-(c * |s|)) with hA
  have hA0 : 0 ≤ A := by positivity
  have hpt : ∀ w, ‖g w * h (w + s)‖ ≤ A * (|xiKernel w| * Real.exp (c * |w|)) := by
    intro w
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hw : Real.log y / 2 < |w + s|
    · rw [hh.support _ hw, abs_zero, mul_zero]
      exact mul_nonneg hA0 (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
    · have hw' : |w + s| ≤ Real.log y / 2 := not_lt.mp hw
      have h0 : |s| ≤ |w + s| + |w| := by
        have := abs_sub (w + s) w
        simpa using this
      have h1 : |s| ≤ |w| + Real.log y / 2 := by linarith
      have h1' : c * |s| ≤ c * |w| + c * (Real.log y / 2) := by
        calc c * |s| ≤ c * (|w| + Real.log y / 2) := mul_le_mul_of_nonneg_left h1 hc
          _ = c * |w| + c * (Real.log y / 2) := by ring
      have h2 : (1 : ℝ) ≤ Real.exp (c * (Real.log y / 2)) * Real.exp (-(c * |s|)) * Real.exp (c * |w|) := by
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.one_le_exp
        linarith
      calc |g w| * |h (w + s)| ≤ |xiKernel w| * H :=
            mul_le_mul (hg w) (hH _) (abs_nonneg _) (abs_nonneg _)
        _ = H * |xiKernel w| * 1 := by ring
        _ ≤ H * |xiKernel w| *
              (Real.exp (c * (Real.log y / 2)) * Real.exp (-(c * |s|)) * Real.exp (c * |w|)) :=
            mul_le_mul_of_nonneg_left h2 (mul_nonneg hH0 (abs_nonneg _))
        _ = A * (|xiKernel w| * Real.exp (c * |w|)) := by rw [hA]; ring
  have key := norm_integral_le_of_norm_le ((xiKernel_abs_integrable c).const_mul A)
    (Eventually.of_forall hpt)
  rw [integral_const_mul] at key
  exact key

/-- The comb of the cut against a window tends to the comb of the kernel, an infinite sum. -/
theorem comb_xiCut_tendsto {y : ℝ} {h : ℝ → ℝ} (hh : IsWindow y h) :
    Tendsto (fun X : ℝ => ∑' n : ℕ, Λ n / Real.sqrt (n : ℝ) *
        (crossAutocorr (xiCut X) h (Real.log (n : ℝ)) + crossAutocorr h (xiCut X) (Real.log (n : ℝ)))) atTop
      (𝓝 (∑' n : ℕ, Λ n / Real.sqrt (n : ℝ) *
        (crossAutocorr xiKernel h (Real.log (n : ℝ)) + crossAutocorr h xiKernel (Real.log (n : ℝ))))) := by
  obtain ⟨H, hH⟩ := window_bounded hh
  have hH0 : 0 ≤ H := (abs_nonneg (h 0)).trans (hH 0)
  set K : ℝ := H * Real.exp (3 * (Real.log y / 2)) * ∫ w, |xiKernel w| * Real.exp (3 * |w|) with hK
  have hK0 : 0 ≤ K := mul_nonneg (mul_nonneg hH0 (Real.exp_pos _).le)
    (integral_nonneg fun w => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
  have hcross : ∀ g : ℝ → ℝ, (∀ w, |g w| ≤ |xiKernel w|) → ∀ s : ℝ,
      |crossAutocorr g h s| ≤ K * Real.exp (-(3 * |s|)) := by
    intro g hg s
    have h1 := abs_crossAutocorr_le hg hh hH (c := 3) (by norm_num) s
    calc |crossAutocorr g h s|
        ≤ H * Real.exp (3 * (Real.log y / 2)) * Real.exp (-(3 * |s|))
            * ∫ w, |xiKernel w| * Real.exp (3 * |w|) := h1
      _ = K * Real.exp (-(3 * |s|)) := by rw [hK]; ring
  have hterm : ∀ g : ℝ → ℝ, (∀ w, |g w| ≤ |xiKernel w|) → ∀ n : ℕ,
      |Λ n / Real.sqrt (n : ℝ) *
        (crossAutocorr g h (Real.log (n : ℝ)) + crossAutocorr h g (Real.log (n : ℝ)))|
        ≤ 2 * K * (1 / (n : ℝ) ^ 2) := by
    intro g hg n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hnpos : (0 : ℝ) < n := by linarith
    have hlog0 : 0 ≤ Real.log n := Real.log_nonneg hn1
    have hΛ0 : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
    have hΛ : Λ n ≤ n :=
      ArithmeticFunction.vonMangoldt_le_log.trans ((Real.log_le_sub_one_of_pos hnpos).trans (by linarith))
    have hsqrt : (1 : ℝ) ≤ Real.sqrt n := Real.one_le_sqrt.mpr hn1
    have hcoef0 : 0 ≤ Λ n / Real.sqrt n := div_nonneg hΛ0 (Real.sqrt_nonneg _)
    have hcoef : Λ n / Real.sqrt n ≤ n := (div_le_self hΛ0 hsqrt).trans hΛ
    have hexp : Real.exp (-(3 * Real.log n)) = 1 / (n : ℝ) ^ 3 := by
      rw [Real.exp_neg, show (3 : ℝ) * Real.log n = ((3 : ℕ) : ℝ) * Real.log n by norm_num,
        Real.exp_nat_mul, Real.exp_log hnpos, one_div]
    have c1 : |crossAutocorr g h (Real.log n)| ≤ K * (1 / (n : ℝ) ^ 3) := by
      have := hcross g hg (Real.log n)
      rwa [abs_of_nonneg hlog0, hexp] at this
    have c2 : |crossAutocorr h g (Real.log n)| ≤ K * (1 / (n : ℝ) ^ 3) := by
      rw [crossAutocorr_swap g h]
      have := hcross g hg (-Real.log n)
      rwa [abs_neg, abs_of_nonneg hlog0, hexp] at this
    rw [abs_mul, abs_of_nonneg hcoef0]
    calc Λ n / Real.sqrt n * |crossAutocorr g h (Real.log n) + crossAutocorr h g (Real.log n)|
        ≤ (n : ℝ) * (K * (1 / (n : ℝ) ^ 3) + K * (1 / (n : ℝ) ^ 3)) :=
          mul_le_mul hcoef ((abs_add_le _ _).trans (add_le_add c1 c2)) (abs_nonneg _) hnpos.le
      _ = 2 * K * (1 / (n : ℝ) ^ 2) := by field_simp; ring
  refine tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun (X : ℝ) (n : ℕ) => Λ n / Real.sqrt (n : ℝ) *
      (crossAutocorr (xiCut X) h (Real.log (n : ℝ)) + crossAutocorr h (xiCut X) (Real.log (n : ℝ))))
    (g := fun n : ℕ => Λ n / Real.sqrt (n : ℝ) *
      (crossAutocorr xiKernel h (Real.log (n : ℝ)) + crossAutocorr h xiKernel (Real.log (n : ℝ))))
    (bound := fun n : ℕ => 2 * K * (1 / (n : ℝ) ^ 2))
    ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left _) (fun n => ?_)
    (Eventually.of_forall fun X n => ?_)
  · have h1 := crossAutocorr_xiCut_tendsto hh (Real.log (n : ℝ))
    have h2 : Tendsto (fun X : ℝ => crossAutocorr h (xiCut X) (Real.log (n : ℝ))) atTop
        (𝓝 (crossAutocorr h xiKernel (Real.log (n : ℝ)))) := by
      rw [crossAutocorr_swap xiKernel h]
      exact (crossAutocorr_xiCut_tendsto hh (-Real.log (n : ℝ))).congr fun X =>
        (crossAutocorr_swap (xiCut X) h _).symm
    exact (h1.add h2).const_mul _
  · rw [Real.norm_eq_abs]
    exact hterm (xiCut X) (abs_xiCut_le X) n

/-! ### The limit, and the nullity -/

/-- **The whole-line form of the cut against a window tends to that of the kernel**: `B_∞(Φ_X, h) → B_∞(Φ, h)` as
`X → ∞`, for every window `h`. On the route: with `weilBInf_xiCut_tendsto_zero` it identifies `B_∞(Φ, h)`. -/
theorem weilBInf_xiCut_tendsto {y : ℝ} {h : ℝ → ℝ} (hh : IsWindow y h) :
    Tendsto (fun X : ℝ => weilBInf (xiCut X) h) atTop (𝓝 (weilBInf xiKernel h)) := by
  unfold weilBInf
  exact (((poleMoment_xiCut_tendsto.const_mul 2).mul_const (poleMoment h)).add
    ((arch_xiCut_tendsto hh).const_mul (1 / Real.pi))).sub (comb_xiCut_tendsto hh)

/-- **The kernel of `ξ` is a null vector of the whole-line Weil form**: `B_∞(Φ, h) = 0` for every window `h` of every
level. On the route: the function behind the nearly null windows of the overlap doors; it holds whatever the zeros
of `ζ` are. -/
theorem kernelNull : KernelNull := fun _ _ hy hh =>
  tendsto_nhds_unique (weilBInf_xiCut_tendsto hh) (weilBInf_xiCut_tendsto_zero hy hh)

end RH.Connections.NullWindow

#print axioms RH.Connections.NullWindow.xiKernel_integrable
#print axioms RH.Connections.NullWindow.integral_xiCut_mul_tendsto
#print axioms RH.Connections.NullWindow.poleMoment_xiCut_tendsto
#print axioms RH.Connections.NullWindow.cosTransform_xiCut_tendsto
#print axioms RH.Connections.NullWindow.abs_cosTransform_xiCut_le
#print axioms RH.Connections.NullWindow.cosTransform_eq_re
#print axioms RH.Connections.NullWindow.cosTransform_decay4
#print axioms RH.Connections.NullWindow.window_cos_arch_integrable
#print axioms RH.Connections.NullWindow.arch_xiCut_tendsto
#print axioms RH.Connections.NullWindow.crossAutocorr_swap
#print axioms RH.Connections.NullWindow.window_bounded
#print axioms RH.Connections.NullWindow.crossAutocorr_xiCut_tendsto
#print axioms RH.Connections.NullWindow.abs_crossAutocorr_le
#print axioms RH.Connections.NullWindow.comb_xiCut_tendsto
#print axioms RH.Connections.NullWindow.weilBInf_xiCut_tendsto
#print axioms RH.Connections.NullWindow.kernelNull
