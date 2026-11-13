-- rh-lean's own. Applies the sealed `RH.Thesis.LevyEnergy.autocorr_eq_spectral_real`, `RH.Thesis.CC.cosTransform_Q`,
-- `RH.Bet.integrableOn_sq_arch`, `RH.Thesis.CC.integrable_cosTransform_sq`, `RH.Hammer.WeilCohnElkies.autocorr_eq_zero_of_far`.
import Theorems.Thm_RH_Thesis_LevyEnergy_autocorr_eq_spectral_real
import Theorems.Thm_RH_Thesis_CC_cosTransform_Q
import Theorems.Thm_RH_Bet_integrableOn_sq_arch
import Theorems.Thm_RH_Thesis_CC_integrable_cosTransform_sq
import Theorems.Thm_RH_Hammer_WeilCohnElkies_autocorr_eq_zero_of_far
import Theorems.Thm_RH_Thesis_Base_window_hasCompactSupport

/-!
# The odd sector at level `11/5`: the prime 2 cancels the archimedean negative direction

Without primes the archimedean form's lowest odd eigenvalue crosses `0` at `x ≈ 2.126`
(`intake/raw/plans_2026-11-12/breathing_ladder/NOTES.md`, "The Weyl ladder"). This file reduces the odd-sector form (without its
pole term) on odd windows to a `τ²`-weighted form of the even antiderivative, so that a dual certificate (searched in
`compute/receipts/2026-11-12_odd_prime_two_cert`, checked in `check/`) proves it positive at level `11/5`.
-/

namespace RH.OddPrimeTwo

open RH.Thesis MeasureTheory
open scoped ArithmeticFunction

/-- An odd window at level `x`: smooth, odd, supported in `[−(log x)/2, (log x)/2]`. -/
structure IsOddWindow (x : ℝ) (g : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) g
  odd : ∀ w, g (-w) = -g w
  support : ∀ w, Real.log x / 2 < |w| → g w = 0

/-- The sine transform `S_g(τ) = ∫ g(w) sin(τw) dw`. -/
noncomputable def sinTransform (g : ℝ → ℝ) (τ : ℝ) : ℝ := ∫ w, g w * Real.sin (τ * w)

/-- The Weil form without its pole term on an odd function: `(1/π) ∫₀^∞ S_g² k − 2 Σ_{n≤x} Λ(n) n^{−1/2} A_g(log n)`. On the route it
is the odd sector whose archimedean part alone turns negative at `x ≈ 2.126`. -/
noncomputable def oddFormM (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), sinTransform g τ ^ 2 * archKernel τ) - 2 * primeComb x g

/-- The antiderivative `h(w) = ∫_{−a}^{w} g`, `a = (log x)/2`. -/
noncomputable def anti (x : ℝ) (g : ℝ → ℝ) (w : ℝ) : ℝ := ∫ t in (-(Real.log x / 2))..w, g t

section Anti

variable {x : ℝ} {g : ℝ → ℝ}

theorem IsOddWindow.continuous (hg : IsOddWindow x g) : Continuous g := hg.smooth.continuous

/-- An odd window vanishes on `|w| ≥ a` (continuity at the edge). -/
theorem IsOddWindow.zero_of_le (hg : IsOddWindow x g) {w : ℝ} (hw : Real.log x / 2 ≤ |w|) : g w = 0 := by
  rcases hw.lt_or_eq with h | h
  · exact hg.support w h
  · have hcl : IsClosed {w : ℝ | g w = 0} := isClosed_eq hg.continuous continuous_const
    have hsub : {w : ℝ | Real.log x / 2 < |w|} ⊆ {w : ℝ | g w = 0} := fun w hw => hg.support w hw
    have hmem : w ∈ closure {w : ℝ | Real.log x / 2 < |w|} := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      refine ⟨w + (if 0 ≤ w then ε / 2 else -(ε / 2)), ?_, ?_⟩
      · simp only [Set.mem_setOf_eq]
        split_ifs with hw0
        · rw [abs_of_nonneg (by linarith)]; rw [abs_of_nonneg hw0] at h; linarith
        · push_neg at hw0
          rw [abs_of_neg (by linarith)]; rw [abs_of_neg hw0] at h; linarith
      · rw [Real.dist_eq]
        split_ifs <;> simp [abs_of_pos (half_pos hε)] <;> linarith
    exact (hcl.closure_subset_iff.mpr hsub) hmem

theorem hasDerivAt_anti (hg : IsOddWindow x g) (w : ℝ) : HasDerivAt (anti x g) (g w) w :=
  intervalIntegral.integral_hasDerivAt_right (hg.continuous.intervalIntegrable _ _)
    hg.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuous.continuousAt

theorem deriv_anti (hg : IsOddWindow x g) : deriv (anti x g) = g :=
  funext fun w => (hasDerivAt_anti hg w).deriv

theorem contDiff_anti (hg : IsOddWindow x g) : ContDiff ℝ (⊤ : ℕ∞) (anti x g) := by
  rw [contDiff_infty_iff_deriv]
  exact ⟨fun w => (hasDerivAt_anti hg w).differentiableAt, by rw [deriv_anti hg]; exact hg.smooth⟩

/-- `∫_{−a}^{a} g = 0` for an odd `g`. -/
theorem integral_symm_odd (hg : IsOddWindow x g) (a : ℝ) : ∫ t in (-a)..a, g t = 0 := by
  have h1 : ∫ t in (-a)..a, g (-t) = ∫ t in (-a)..a, g t := by
    rw [intervalIntegral.integral_comp_neg]; simp
  simp_rw [hg.odd, intervalIntegral.integral_neg] at h1
  linarith

theorem anti_even (hg : IsOddWindow x g) (w : ℝ) : anti x g (-w) = anti x g w := by
  set a := Real.log x / 2
  unfold anti
  have hsplit : ∫ t in (-a)..w, g t = (∫ t in (-a)..a, g t) + ∫ t in a..w, g t :=
    (intervalIntegral.integral_add_adjacent_intervals (hg.continuous.intervalIntegrable _ _)
      (hg.continuous.intervalIntegrable _ _)).symm
  have hneg : ∫ t in (-a)..(-w), g t = ∫ t in a..w, g t := by
    have := intervalIntegral.integral_comp_neg (a := a) (b := w) (fun t => g t)
    simp_rw [hg.odd, intervalIntegral.integral_neg] at this
    have hsym : ∫ t in (-w)..(-a), g t = -∫ t in (-a)..(-w), g t := intervalIntegral.integral_symm _ _
    linarith
  rw [hneg, hsplit, integral_symm_odd hg a, zero_add]

theorem anti_support (hg : IsOddWindow x g) (w : ℝ) (hw : Real.log x / 2 < |w|) : anti x g w = 0 := by
  have hzero : ∀ u v : ℝ, (∀ t ∈ Set.uIcc u v, Real.log x / 2 ≤ |t|) → ∫ t in u..v, g t = 0 := by
    intro u v huv
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun t ht => hg.zero_of_le (huv t ht))]
    simp
  unfold anti
  rcases lt_or_ge w 0 with h0 | h0
  · rw [abs_of_neg h0] at hw
    exact hzero _ _ fun t ht => by
      rcases Set.mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact le_trans (by linarith) (neg_le_abs t)
      · exact le_trans (by linarith) (neg_le_abs t)
  · rw [abs_of_nonneg h0] at hw
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := Real.log x / 2) (hg.continuous.intervalIntegrable _ _)
      (hg.continuous.intervalIntegrable _ _), integral_symm_odd hg (Real.log x / 2), zero_add]
    exact hzero _ _ fun t ht => by
      rcases Set.mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact le_trans (by linarith) (le_abs_self t)
      · exact le_trans (by linarith) (le_abs_self t)

/-- **The antiderivative of an odd window is an even window at the same level**, with derivative `g`. Proof path: every
odd test function is `h′` for an even window `h`, which carries the odd sector into the thesis's even framework. -/
theorem isWindow_anti (hg : IsOddWindow x g) : IsWindow x (anti x g) :=
  ⟨contDiff_anti hg, fun w => anti_even hg w, fun w hw => anti_support hg w hw⟩

end Anti

section Even

variable {x : ℝ} {h : ℝ → ℝ}

/-- The derivative of an even function is odd. -/
theorem deriv_odd_of_even {f : ℝ → ℝ} (hf : ∀ w, f (-w) = f w) (w : ℝ) : deriv f (-w) = -deriv f w := by
  have hfun : f = fun u => f (-u) := funext fun u => (hf u).symm
  conv_lhs => rw [hfun]
  rw [deriv_comp_neg, neg_neg]

/-- The derivative of an odd function is even. -/
theorem deriv_even_of_odd {f : ℝ → ℝ} (hf : ∀ w, f (-w) = -f w) (w : ℝ) : deriv f (-w) = deriv f w := by
  have hfun : f = -(fun u => f (-u)) := funext fun u => by simp [hf u]
  conv_lhs => rw [hfun]
  rw [deriv.neg, deriv_comp_neg, neg_neg, neg_neg]

/-- A function vanishing on `|w| > a` has derivative vanishing there. -/
theorem deriv_zero_of_support {f : ℝ → ℝ} {a : ℝ} (hf : ∀ w, a < |w| → f w = 0) (w : ℝ) (hw : a < |w|) :
    deriv f w = 0 := by
  have hopen : IsOpen {u : ℝ | a < |u|} := isOpen_lt continuous_const continuous_abs
  have hev : f =ᶠ[nhds w] fun _ => 0 :=
    Filter.eventually_of_mem (hopen.mem_nhds hw) fun u hu => hf u hu
  rw [hev.deriv_eq]; simp

/-- The second derivative of an even window is an even window at the same level. -/
theorem isWindow_deriv2 (hh : IsWindow x h) : IsWindow x (deriv (deriv h)) := by
  obtain ⟨_, hd⟩ := contDiff_infty_iff_deriv.mp hh.smooth
  obtain ⟨_, hdd⟩ := contDiff_infty_iff_deriv.mp hd
  refine ⟨hdd, fun w => ?_, fun w hw => ?_⟩
  · exact deriv_even_of_odd (deriv_odd_of_even hh.even) w
  · exact deriv_zero_of_support (deriv_zero_of_support hh.support) w hw

/-- The sum of two windows at one level is a window. -/
theorem isWindow_add {u v : ℝ → ℝ} (hu : IsWindow x u) (hv : IsWindow x v) : IsWindow x (fun w => u w + v w) :=
  ⟨hu.smooth.add hv.smooth, fun w => by rw [hu.even, hv.even], fun w hw => by rw [hu.support w hw, hv.support w hw, add_zero]⟩

theorem window_integrable_mul {u : ℝ → ℝ} (hu : IsWindow x u) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Integrable (fun w => u w * φ w) :=
  (hu.smooth.continuous.mul hφ).integrable_of_hasCompactSupport
    ((RH.Thesis.Base.window_hasCompactSupport hu).mul_right)

/-- `cos`-transform of the second derivative: `C_{h″}(τ) = −τ² C_h(τ)` (the sealed `cosTransform_Q` and linearity). -/
theorem cosTransform_deriv2 (hh : IsWindow x h) (τ : ℝ) :
    cosTransform (deriv (deriv h)) τ = -τ ^ 2 * cosTransform h τ := by
  have hQ := RH.Thesis.CC.cosTransform_Q hh.smooth (RH.Thesis.Base.window_hasCompactSupport hh) τ
  have h1 := window_integrable_mul hh (φ := fun w => Real.cos (τ * w)) (by fun_prop)
  have h2 := window_integrable_mul (isWindow_deriv2 hh) (φ := fun w => Real.cos (τ * w)) (by fun_prop)
  unfold cosTransform at hQ ⊢
  have : (∫ w, (h w / 4 - deriv (deriv h) w) * Real.cos (τ * w))
      = (∫ w, h w * Real.cos (τ * w)) / 4 - ∫ w, deriv (deriv h) w * Real.cos (τ * w) := by
    rw [← integral_div, ← integral_sub (h1.div_const 4) h2]
    congr 1; funext w; ring
  rw [this] at hQ
  linarith

/-- `cos`-transform of a sum. -/
theorem cosTransform_add {u v : ℝ → ℝ} (hu : IsWindow x u) (hv : IsWindow x v) (τ : ℝ) :
    cosTransform (fun w => u w + v w) τ = cosTransform u τ + cosTransform v τ := by
  unfold cosTransform
  simp only [add_mul]
  exact integral_add (window_integrable_mul hu (φ := fun w => Real.cos (τ * w)) (by fun_prop))
    (window_integrable_mul hv (φ := fun w => Real.cos (τ * w)) (by fun_prop))

/-- **The polarization identity**: `τ² C_h² = ½ (C_h² + C_{h″}² − C_{h+h″}²)`. Every `τ²`-weighted integral of `C_h²` becomes three
integrals over even windows, so the odd sector uses only the thesis's even facts. -/
theorem tau_sq_mul_sq (hh : IsWindow x h) (τ : ℝ) :
    τ ^ 2 * cosTransform h τ ^ 2 = (cosTransform h τ ^ 2 + cosTransform (deriv (deriv h)) τ ^ 2
      - cosTransform (fun w => h w + deriv (deriv h) w) τ ^ 2) / 2 := by
  rw [cosTransform_add hh (isWindow_deriv2 hh), cosTransform_deriv2 hh]
  ring

end Even

section Autocorr

variable {x : ℝ} {h : ℝ → ℝ}

theorem window_compact_deriv (hh : IsWindow x h) : HasCompactSupport (deriv h) :=
  (RH.Thesis.Base.window_hasCompactSupport hh).deriv

theorem window_hasDerivAt (hh : IsWindow x h) (w : ℝ) : HasDerivAt h (deriv h w) w :=
  (hh.smooth.differentiable (by simp)).differentiableAt.hasDerivAt

theorem window_hasDerivAt_deriv (hh : IsWindow x h) (w : ℝ) : HasDerivAt (deriv h) (deriv (deriv h) w) w := by
  obtain ⟨_, hd⟩ := contDiff_infty_iff_deriv.mp hh.smooth
  exact (hd.differentiable (by simp)).differentiableAt.hasDerivAt

theorem window_continuous_deriv (hh : IsWindow x h) : Continuous (deriv h) :=
  (contDiff_infty_iff_deriv.mp hh.smooth).2.continuous

/-- `∫ h(w) h″(w + t) dw = −A_{h′}(t)` (integration by parts). -/
theorem byparts_one (hh : IsWindow x h) (t : ℝ) :
    ∫ w, h w * deriv (deriv h) (w + t) = -autocorr (deriv h) t := by
  have hc := RH.Thesis.Base.window_hasCompactSupport hh
  have hcd := window_compact_deriv hh
  have hcont := hh.smooth.continuous
  have hcd' := window_continuous_deriv hh
  have hdd := (isWindow_deriv2 hh).smooth.continuous
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable (u := h) (v := fun w => deriv h (w + t))
    (u' := deriv h) (v' := fun w => deriv (deriv h) (w + t))
    (fun w _ => window_hasDerivAt hh w)
    (fun w _ => (window_hasDerivAt_deriv hh (w + t)).comp_add_const w t)
    ((hcont.mul (hdd.comp (continuous_add_right t))).integrable_of_hasCompactSupport hc.mul_right)
    ((hcd'.mul (hcd'.comp (continuous_add_right t))).integrable_of_hasCompactSupport hcd.mul_right)
    ((hcont.mul (hcd'.comp (continuous_add_right t))).integrable_of_hasCompactSupport hc.mul_right)
  simpa [autocorr] using key

/-- `∫ h″(w) h(w + t) dw = −A_{h′}(t)` (integration by parts). -/
theorem byparts_two (hh : IsWindow x h) (t : ℝ) :
    ∫ w, deriv (deriv h) w * h (w + t) = -autocorr (deriv h) t := by
  have hc := RH.Thesis.Base.window_hasCompactSupport hh
  have hcd := window_compact_deriv hh
  have hcont := hh.smooth.continuous
  have hcd' := window_continuous_deriv hh
  have hdd := (isWindow_deriv2 hh).smooth.continuous
  have hcdd : HasCompactSupport (deriv (deriv h)) := hcd.deriv
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable (u := fun w => h (w + t)) (v := deriv h)
    (u' := fun w => deriv h (w + t)) (v' := deriv (deriv h))
    (fun w _ => (window_hasDerivAt hh (w + t)).comp_add_const w t)
    (fun w _ => window_hasDerivAt_deriv hh w)
    (((hcont.comp (continuous_add_right t)).mul hdd).integrable_of_hasCompactSupport hcdd.mul_left)
    (((hcd'.comp (continuous_add_right t)).mul hcd').integrable_of_hasCompactSupport hcd.mul_left)
    (((hcont.comp (continuous_add_right t)).mul hcd').integrable_of_hasCompactSupport hcd.mul_left)
  have e1 : ∫ w, deriv (deriv h) w * h (w + t) = ∫ w, h (w + t) * deriv (deriv h) w := by
    congr 1; funext w; ring
  have e2 : ∫ w, deriv h (w + t) * deriv h w = autocorr (deriv h) t := by
    unfold autocorr; congr 1; funext w; ring
  rw [e1]
  simpa [e2] using key

/-- `A_h + A_{h″} − A_{h+h″} = 2 A_{h′}`: the bilinearity of the autocorrelation and the two integrations by parts. -/
theorem autocorr_polar (hh : IsWindow x h) (t : ℝ) :
    autocorr h t + autocorr (deriv (deriv h)) t - autocorr (fun w => h w + deriv (deriv h) w) t
      = 2 * autocorr (deriv h) t := by
  have hc := RH.Thesis.Base.window_hasCompactSupport hh
  have hcdd : HasCompactSupport (deriv (deriv h)) := (window_compact_deriv hh).deriv
  have hcont := hh.smooth.continuous
  have hdd := (isWindow_deriv2 hh).smooth.continuous
  have ct := continuous_add_right t
  have i1 : Integrable (fun w => h w * h (w + t)) :=
    (hcont.mul (hcont.comp ct)).integrable_of_hasCompactSupport hc.mul_right
  have i2 : Integrable (fun w => h w * deriv (deriv h) (w + t)) :=
    (hcont.mul (hdd.comp ct)).integrable_of_hasCompactSupport hc.mul_right
  have i3 : Integrable (fun w => deriv (deriv h) w * h (w + t)) :=
    (hdd.mul (hcont.comp ct)).integrable_of_hasCompactSupport hcdd.mul_right
  have i4 : Integrable (fun w => deriv (deriv h) w * deriv (deriv h) (w + t)) :=
    (hdd.mul (hdd.comp ct)).integrable_of_hasCompactSupport hcdd.mul_right
  have hexp : autocorr (fun w => h w + deriv (deriv h) w) t
      = autocorr h t + (∫ w, h w * deriv (deriv h) (w + t)) + (∫ w, deriv (deriv h) w * h (w + t))
        + autocorr (deriv (deriv h)) t := by
    unfold autocorr
    have : (fun w => (h w + deriv (deriv h) w) * (h (w + t) + deriv (deriv h) (w + t)))
        = fun w => ((h w * h (w + t) + h w * deriv (deriv h) (w + t)) + deriv (deriv h) w * h (w + t))
          + deriv (deriv h) w * deriv (deriv h) (w + t) := by funext w; ring
    have i12 : Integrable (fun w => h w * h (w + t) + h w * deriv (deriv h) (w + t)) := i1.add i2
    have i123 : Integrable (fun w => h w * h (w + t) + h w * deriv (deriv h) (w + t)
        + deriv (deriv h) w * h (w + t)) := i12.add i3
    rw [this, integral_add i123 i4, integral_add i12 i3, integral_add i1 i2]
  rw [hexp, byparts_one hh, byparts_two hh]
  ring

/-- `A_{h′}(t) = 0` beyond the window: `t > log x`. -/
theorem autocorr_deriv_far (hh : IsWindow x h) {t : ℝ} (ht : Real.log x < t) : autocorr (deriv h) t = 0 := by
  have := autocorr_polar hh t
  rw [RH.Hammer.WeilCohnElkies.autocorr_eq_zero_of_far hh ht,
    RH.Hammer.WeilCohnElkies.autocorr_eq_zero_of_far (isWindow_deriv2 hh) ht,
    RH.Hammer.WeilCohnElkies.autocorr_eq_zero_of_far (isWindow_add hh (isWindow_deriv2 hh)) ht] at this
  linarith

theorem integrableOn_sq_cos {u : ℝ → ℝ} (hu : IsWindow x u) (t : ℝ) :
    IntegrableOn (fun τ => cosTransform u τ ^ 2 * Real.cos (τ * t)) (Set.Ioi 0) :=
  ((RH.Thesis.CC.integrable_cosTransform_sq hu).mul_bdd (c := 1)
    (by fun_prop : Continuous fun τ : ℝ => Real.cos (τ * t)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun τ => by simpa using Real.abs_cos_le_one (τ * t))).integrableOn

/-- **The spectral form of the odd autocorrelation**: `A_{h′}(t) = (1/π) ∫₀^∞ τ² C_h(τ)² cos(τt) dτ`. Proof path: the prime terms of the
odd sector are read on the even antiderivative. -/
theorem autocorr_deriv_spectral (hh : IsWindow x h) (t : ℝ) :
    autocorr (deriv h) t = (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ), τ ^ 2 * cosTransform h τ ^ 2 * Real.cos (τ * t) := by
  have hh2 := isWindow_deriv2 hh
  have hs := isWindow_add hh hh2
  have e : ∀ τ, τ ^ 2 * cosTransform h τ ^ 2 * Real.cos (τ * t)
      = (cosTransform h τ ^ 2 * Real.cos (τ * t) + cosTransform (deriv (deriv h)) τ ^ 2 * Real.cos (τ * t)
        - cosTransform (fun w => h w + deriv (deriv h) w) τ ^ 2 * Real.cos (τ * t)) / 2 := by
    intro τ; rw [tau_sq_mul_sq hh τ]; ring
  simp_rw [e]
  have j12 : IntegrableOn (fun τ => cosTransform h τ ^ 2 * Real.cos (τ * t)
      + cosTransform (deriv (deriv h)) τ ^ 2 * Real.cos (τ * t)) (Set.Ioi 0) :=
    (integrableOn_sq_cos hh t).add (integrableOn_sq_cos hh2 t)
  rw [integral_div, integral_sub j12 (integrableOn_sq_cos hs t),
    integral_add (integrableOn_sq_cos hh t) (integrableOn_sq_cos hh2 t)]
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have b1 : (∫ τ in Set.Ioi (0 : ℝ), cosTransform h τ ^ 2 * Real.cos (τ * t)) = Real.pi * autocorr h t := by
    rw [RH.Thesis.LevyEnergy.autocorr_eq_spectral_real hh t]; rw [← mul_assoc, mul_one_div_cancel hpi.ne', one_mul]
  have b2 : (∫ τ in Set.Ioi (0 : ℝ), cosTransform (deriv (deriv h)) τ ^ 2 * Real.cos (τ * t))
      = Real.pi * autocorr (deriv (deriv h)) t := by
    rw [RH.Thesis.LevyEnergy.autocorr_eq_spectral_real hh2 t]; rw [← mul_assoc, mul_one_div_cancel hpi.ne', one_mul]
  have b3 : (∫ τ in Set.Ioi (0 : ℝ), cosTransform (fun w => h w + deriv (deriv h) w) τ ^ 2 * Real.cos (τ * t))
      = Real.pi * autocorr (fun w => h w + deriv (deriv h) w) t := by
    rw [RH.Thesis.LevyEnergy.autocorr_eq_spectral_real hs t]; rw [← mul_assoc, mul_one_div_cancel hpi.ne', one_mul]
  rw [b1, b2, b3]
  have hp := autocorr_polar hh t
  field_simp
  linarith

end Autocorr

end RH.OddPrimeTwo
