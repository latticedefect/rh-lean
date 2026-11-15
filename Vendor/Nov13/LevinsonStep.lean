-- VENDORED from intake/raw/plans_2026-11-13/levinson_step/LevinsonStep.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-13/levinson step: LevinsonStep): the module laid out at Gate A as Plans.Nov13.LevinsonStep, minus the
-- declarations frozen in ['Def_U63_LevinsonStep'], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit63. Do not edit; regenerate.
import Vendor.Nov12.OddPrimeTwo
import Theorems.Thm_RH_Thesis_TheSwing_stability_iff_rh
import Theorems.Thm_RH_Window_leaf_of_thesisRH
import Theorems.Thm_RH_riemann_hypothesis_of_zeta_ne_zero
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Algebra.QuadraticDiscriminant
import Definitions.Def_U63_LevinsonStep
import Definitions.Def_U63_OddPrimeTwo

-- rh-lean's own. The Weil form as a stationary (translation-invariant) form on smooth functions of compact support that need not be
-- even, and the widening step as a Cauchy–Schwarz inequality between two translated copies of one level (Levinson's step).
-- Applies the sealed `RH.Thesis.TheSwing.stability_iff_rh`, `RH.Window.leaf_of_thesisRH`, `RH.riemann_hypothesis_of_zeta_ne_zero`,
-- `RH.Hammer.WeilCohnElkies.autocorr_eq_zero_of_far`, and the intake module `OddPrimeTwo` (`sinTransform`).
set_option autoImplicit false

namespace RH.LevinsonStep

open RH.Thesis MeasureTheory RH.OddPrimeTwo
open scoped ArithmeticFunction

/-! ### Smooth functions on an interval, translation -/







variable {a b a' b' t : ℝ} {u v : ℝ → ℝ}

theorem IsBump.continuous_vendored (h : IsBump a b u) : Continuous u := h.smooth.continuous

theorem IsBump.hasCompactSupport_vendored (h : IsBump a b u) : HasCompactSupport u := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a) (b := b)) ?_
  intro w hw
  by_contra hmem
  apply hw
  apply h.support
  simp only [Set.mem_Icc, not_and_or, not_le] at hmem
  exact hmem

theorem IsBump.integrable_mul_vendored (h : IsBump a b u) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Integrable (fun w => u w * φ w) :=
  (h.continuous_vendored.mul hφ).integrable_of_hasCompactSupport h.hasCompactSupport_vendored.mul_right

theorem IsBump.shift_vendored (h : IsBump a b u) (t : ℝ) : IsBump (a + t) (b + t) (shift t u) :=
  ⟨h.smooth.comp (contDiff_id.sub contDiff_const), fun w hw => h.support _ (by
    rcases hw with hw | hw
    · left; linarith
    · right; linarith)⟩

theorem IsBump.mono_vendored (h : IsBump a b u) (ha : a' ≤ a) (hb : b ≤ b') : IsBump a' b' u :=
  ⟨h.smooth, fun w hw => h.support w (by
    rcases hw with hw | hw
    · exact Or.inl (lt_of_lt_of_le hw ha)
    · exact Or.inr (lt_of_le_of_lt hb hw))⟩

/-! ### The stationary Weil form -/










/-! ### Translation invariance -/

theorem poleP_shift_vendored (t : ℝ) (u : ℝ → ℝ) : poleP (shift t u) = Real.exp (t / 2) * poleP u := by
  unfold poleP shift
  have h := integral_sub_right_eq_self (μ := volume) (fun w => u w * Real.exp ((w + t) / 2)) t
  simp only [sub_add_cancel] at h
  rw [h, ← integral_const_mul]
  congr 1; funext w
  rw [add_div, Real.exp_add]; ring

theorem poleMoment_shift_vendored (t : ℝ) (u : ℝ → ℝ) : poleMoment (shift t u) = Real.exp (-t / 2) * poleMoment u := by
  unfold poleMoment shift
  have h := integral_sub_right_eq_self (μ := volume) (fun w => u w * Real.exp (-(w + t) / 2)) t
  simp only [sub_add_cancel] at h
  rw [h, ← integral_const_mul]
  congr 1; funext w
  rw [neg_add, add_div, Real.exp_add]; ring

theorem autocorr_shift_vendored (t : ℝ) (u : ℝ → ℝ) (s : ℝ) : autocorr (shift t u) s = autocorr u s := by
  unfold autocorr shift
  have h := integral_sub_right_eq_self (μ := volume) (fun w => u w * u (w + s)) t
  rw [← h]
  congr 1; funext w
  congr 2; ring

theorem cosTransform_shift_vendored (h : IsBump a b u) (t τ : ℝ) :
    cosTransform (shift t u) τ = Real.cos (τ * t) * cosTransform u τ - Real.sin (τ * t) * sinTransform u τ := by
  unfold cosTransform sinTransform shift
  have h0 := integral_sub_right_eq_self (μ := volume) (fun w => u w * Real.cos (τ * (w + t))) t
  simp only [sub_add_cancel] at h0
  rw [h0, ← integral_const_mul, ← integral_const_mul, ← integral_sub]
  · congr 1; funext w
    rw [mul_add, Real.cos_add]; ring
  · exact (h.integrable_mul_vendored (φ := fun w => Real.cos (τ * w)) (by fun_prop)).const_mul _
  · exact (h.integrable_mul_vendored (φ := fun w => Real.sin (τ * w)) (by fun_prop)).const_mul _

theorem sinTransform_shift_vendored (h : IsBump a b u) (t τ : ℝ) :
    sinTransform (shift t u) τ = Real.sin (τ * t) * cosTransform u τ + Real.cos (τ * t) * sinTransform u τ := by
  unfold cosTransform sinTransform shift
  have h0 := integral_sub_right_eq_self (μ := volume) (fun w => u w * Real.sin (τ * (w + t))) t
  simp only [sub_add_cancel] at h0
  rw [h0, ← integral_const_mul, ← integral_const_mul, ← integral_add]
  · congr 1; funext w
    rw [mul_add, Real.sin_add]; ring
  · exact (h.integrable_mul_vendored (φ := fun w => Real.cos (τ * w)) (by fun_prop)).const_mul _
  · exact (h.integrable_mul_vendored (φ := fun w => Real.sin (τ * w)) (by fun_prop)).const_mul _

/-- **The stationary Weil form is translation invariant.** Proof path: the level-`n` hypothesis can be used on every translate of
the level-`n` interval, which is what Levinson's step needs. -/
theorem weilS_shift_vendored (h : IsBump a b u) (t : ℝ) : weilS (shift t u) = weilS u := by
  unfold weilS combS
  have hp : poleP (shift t u) * poleMoment (shift t u) = poleP u * poleMoment u := by
    rw [poleP_shift_vendored, poleMoment_shift_vendored]
    have : Real.exp (t / 2) * Real.exp (-t / 2) = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    calc Real.exp (t / 2) * poleP u * (Real.exp (-t / 2) * poleMoment u)
        = (Real.exp (t / 2) * Real.exp (-t / 2)) * (poleP u * poleMoment u) := by ring
      _ = poleP u * poleMoment u := by rw [this, one_mul]
  have hk : ∀ τ : ℝ, cosTransform (shift t u) τ ^ 2 + sinTransform (shift t u) τ ^ 2
      = cosTransform u τ ^ 2 + sinTransform u τ ^ 2 := by
    intro τ
    rw [cosTransform_shift_vendored h, sinTransform_shift_vendored h]
    have := Real.sin_sq_add_cos_sq (τ * t)
    nlinarith [this]
  simp only [hp, hk, autocorr_shift_vendored]

/-! ### On even windows the stationary form is the sealed Weil form -/

theorem poleP_of_even_vendored {g : ℝ → ℝ} (hg : ∀ w, g (-w) = g w) : poleP g = poleMoment g := by
  unfold poleP poleMoment
  have h := integral_neg_eq_self (fun w => g w * Real.exp (-w / 2)) (volume : Measure ℝ)
  rw [← h]
  congr 1; funext w
  rw [hg]; congr 2; ring

theorem sinTransform_of_even_vendored {g : ℝ → ℝ} (hg : ∀ w, g (-w) = g w) (τ : ℝ) : sinTransform g τ = 0 := by
  unfold sinTransform
  have h := integral_neg_eq_self (fun w => g w * Real.sin (τ * w)) (volume : Measure ℝ)
  have h2 : (fun w => g (-w) * Real.sin (τ * -w)) = fun w => -(g w * Real.sin (τ * w)) := by
    funext w; rw [hg, mul_neg, Real.sin_neg]; ring
  rw [h2, integral_neg] at h
  linarith

theorem combS_of_window_vendored {x : ℝ} (hx : 0 < x) {g : ℝ → ℝ} (hg : IsWindow x g) : combS g = primeComb x g := by
  unfold combS primeComb
  apply tsum_eq_sum
  intro n hn
  simp only [Finset.mem_Icc, not_and_or, not_le] at hn
  rcases hn with hn | hn
  · have : n = 0 := by omega
    subst this; simp
  · have hxn : x < (n : ℝ) := Nat.lt_of_floor_lt hn
    rw [RH.Hammer.WeilCohnElkies.autocorr_eq_zero_of_far hg (Real.log_lt_log hx hxn), mul_zero]

/-- **On an even window the stationary form is the `weilForm`.** Proof path: stationary positivity at every length gives
the stability hypothesis, hence RH. -/
theorem weilS_eq_weilForm_vendored {x : ℝ} (hx : 0 < x) {g : ℝ → ℝ} (hg : IsWindow x g) : weilS g = weilForm x g := by
  unfold weilS weilForm
  rw [poleP_of_even_vendored hg.even, combS_of_window_vendored hx hg]
  have hk : ∀ τ : ℝ, (cosTransform g τ ^ 2 + sinTransform g τ ^ 2) * archKernel τ
      = cosTransform g τ ^ 2 * archKernel τ := by
    intro τ; rw [sinTransform_of_even_vendored hg.even]; ring
  simp only [hk]
  ring

/-! ### Cutting a function into a left and a right piece -/




theorem cut_contDiff_vendored (c₁ c₂ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (cut c₁ c₂) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

theorem cut_eq_zero_vendored {c₁ c₂ w : ℝ} (h : c₁ < c₂) (hw : c₂ ≤ w) : cut c₁ c₂ w = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

theorem cut_eq_one_vendored {c₁ c₂ w : ℝ} (h : c₁ < c₂) (hw : w ≤ c₁) : cut c₁ c₂ w = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).mpr (by linarith))

theorem IsBump.cut_left_vendored {g : ℝ → ℝ} {c₁ c₂ : ℝ} (hg : IsBump a b g) (h : c₁ < c₂) :
    IsBump a c₂ (fun w => cut c₁ c₂ w * g w) :=
  ⟨(cut_contDiff_vendored c₁ c₂).mul hg.smooth, fun w hw => by
    rcases hw with hw | hw
    · rw [hg.support w (Or.inl hw), mul_zero]
    · rw [cut_eq_zero_vendored h hw.le, zero_mul]⟩

theorem IsBump.cut_right_vendored {g : ℝ → ℝ} {c₁ c₂ : ℝ} (hg : IsBump a b g) (h : c₁ < c₂) :
    IsBump c₁ b (fun w => (1 - cut c₁ c₂ w) * g w) :=
  ⟨(contDiff_const.sub (cut_contDiff_vendored c₁ c₂)).mul hg.smooth, fun w hw => by
    rcases hw with hw | hw
    · rw [cut_eq_one_vendored h hw.le, sub_self, zero_mul]
    · rw [hg.support w (Or.inr hw), mul_zero]⟩

/-! ### Levinson's step -/

/-- Two nonnegative numbers and a cross term bounded by Cauchy–Schwarz give a nonnegative sum of squares. -/
theorem nonneg_add_of_cross_vendored {qa qb B : ℝ} (ha : 0 ≤ qa) (hb : 0 ≤ qb) (h : B ^ 2 ≤ qa * qb) :
    0 ≤ qa + 2 * B + qb := by
  by_contra hneg
  have hneg' : qa + 2 * B + qb < 0 := not_le.mp hneg
  have h1 : 0 < -(2 * B) - (qa + qb) := by linarith
  have h2 : 0 < (-(2 * B) - (qa + qb)) * (-(2 * B) + (qa + qb)) := mul_pos h1 (by linarith)
  nlinarith [sq_nonneg (qa - qb)]










theorem StatPos.mono_vendored {L L' : ℝ} (h : L ≤ L') (hL' : StatPos L') : StatPos L :=
  fun u hu => hL' u (hu.mono_vendored le_rfl h)

/-- **Levinson's step.** If the two copies overlap (`L' − L < L`), positivity at length `L` and the cross Cauchy–Schwarz
inequality give positivity at length `L'`. Proof path: the widening step, with the level-`L` hypothesis used on both copies. -/
theorem statPos_of_cross_vendored {L L' : ℝ} (h2 : L' - L < L) (hL : StatPos L) (hc : Cross L L') : StatPos L' := by
  intro g hg
  have hu : IsBump 0 L (fun w => cut (L' - L) L w * g w) := hg.cut_left_vendored h2
  have hv : IsBump (L' - L) L' (fun w => (1 - cut (L' - L) L w) * g w) := hg.cut_right_vendored h2
  have hQu := hL _ hu
  have hQv : 0 ≤ weilS (fun w => (1 - cut (L' - L) L w) * g w) := by
    have h0 := hL _ ((hv.shift_vendored (-(L' - L))).mono_vendored (by linarith) (by linarith))
    rwa [weilS_shift_vendored hv] at h0
  have hx := nonneg_add_of_cross_vendored hQu hQv (hc _ _ hu hv)
  have hg' : (fun w => cut (L' - L) L w * g w + (1 - cut (L' - L) L w) * g w) = g := by funext w; ring
  unfold weilSB at hx
  rw [hg'] at hx
  linarith

/-! ### The stationary form is a quadratic form on smooth functions of compact support -/

theorem IsBump.add_vendored (hu : IsBump a b u) (hv : IsBump a b v) : IsBump a b (fun w => u w + v w) :=
  ⟨hu.smooth.add hv.smooth, fun w hw => by rw [hu.support w hw, hv.support w hw, add_zero]⟩

theorem IsBump.const_mul_vendored (hv : IsBump a b v) (t : ℝ) : IsBump a b (fun w => t * v w) :=
  ⟨contDiff_const.mul hv.smooth, fun w hw => by rw [hv.support w hw, mul_zero]⟩

theorem integral_lin_vendored (hu : IsBump a b u) (hv : IsBump a b v) (t : ℝ) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    ∫ w, (u w + t * v w) * φ w = (∫ w, u w * φ w) + t * ∫ w, v w * φ w := by
  rw [← integral_const_mul, ← integral_add (hu.integrable_mul_vendored hφ) ((hv.integrable_mul_vendored hφ).const_mul t)]
  congr 1; funext w; ring

theorem cosTransform_lin_vendored (hu : IsBump a b u) (hv : IsBump a b v) (t τ : ℝ) :
    cosTransform (fun w => u w + t * v w) τ = cosTransform u τ + t * cosTransform v τ :=
  integral_lin_vendored hu hv t (φ := fun w => Real.cos (τ * w)) (by fun_prop)

theorem sinTransform_lin_vendored (hu : IsBump a b u) (hv : IsBump a b v) (t τ : ℝ) :
    sinTransform (fun w => u w + t * v w) τ = sinTransform u τ + t * sinTransform v τ :=
  integral_lin_vendored hu hv t (φ := fun w => Real.sin (τ * w)) (by fun_prop)

theorem poleP_lin_vendored (hu : IsBump a b u) (hv : IsBump a b v) (t : ℝ) :
    poleP (fun w => u w + t * v w) = poleP u + t * poleP v :=
  integral_lin_vendored hu hv t (φ := fun w => Real.exp (w / 2)) (by fun_prop)

theorem poleMoment_lin_vendored (hu : IsBump a b u) (hv : IsBump a b v) (t : ℝ) :
    poleMoment (fun w => u w + t * v w) = poleMoment u + t * poleMoment v :=
  integral_lin_vendored hu hv t (φ := fun w => Real.exp (-w / 2)) (by fun_prop)

/-- The even part of a smooth function supported in `[a, b]` is a window. -/
theorem IsBump.ev_window_vendored (h : IsBump a b u) :
    IsWindow (Real.exp (2 * max |a| |b|)) (fun w => (u w + u (-w)) / 2) := by
  have key : ∀ w : ℝ, max |a| |b| < |w| → u w = 0 := by
    intro w hw
    apply h.support
    rcases le_or_gt 0 w with h0 | h0
    · right
      rw [abs_of_nonneg h0] at hw
      exact lt_of_le_of_lt (le_abs_self b) (lt_of_le_of_lt (le_max_right _ _) hw)
    · left
      rw [abs_of_neg h0] at hw
      have h1 := lt_of_le_of_lt (le_max_left |a| |b|) hw
      have h2 := neg_abs_le a
      linarith
  refine ⟨(h.smooth.add (h.smooth.comp contDiff_neg)).div_const 2, fun w => by simp only [neg_neg]; ring, ?_⟩
  intro w hw
  rw [Real.log_exp] at hw
  have hw' : max |a| |b| < |w| := by linarith
  rw [key w hw', key (-w) (by rwa [abs_neg])]
  simp

/-- The odd part of a smooth function supported in `[a, b]` is an odd window. -/
theorem IsBump.od_window_vendored (h : IsBump a b u) :
    IsOddWindow (Real.exp (2 * max |a| |b|)) (fun w => (u w - u (-w)) / 2) := by
  have key : ∀ w : ℝ, max |a| |b| < |w| → u w = 0 := by
    intro w hw
    apply h.support
    rcases le_or_gt 0 w with h0 | h0
    · right
      rw [abs_of_nonneg h0] at hw
      exact lt_of_le_of_lt (le_abs_self b) (lt_of_le_of_lt (le_max_right _ _) hw)
    · left
      rw [abs_of_neg h0] at hw
      have h1 := lt_of_le_of_lt (le_max_left |a| |b|) hw
      have h2 := neg_abs_le a
      linarith
  refine ⟨(h.smooth.sub (h.smooth.comp contDiff_neg)).div_const 2, fun w => by simp only [neg_neg]; ring, ?_⟩
  intro w hw
  rw [Real.log_exp] at hw
  have hw' : max |a| |b| < |w| := by linarith
  rw [key w hw', key (-w) (by rwa [abs_neg])]
  simp

theorem cosTransform_ev_vendored (h : IsBump a b u) (τ : ℝ) :
    cosTransform (fun w => (u w + u (-w)) / 2) τ = cosTransform u τ := by
  unfold cosTransform
  have hi := h.integrable_mul_vendored (φ := fun w => Real.cos (τ * w)) (by fun_prop)
  have hneg := integral_neg_eq_self (fun w => u w * Real.cos (τ * w)) (volume : Measure ℝ)
  have e2 : (fun w => u (-w) * Real.cos (τ * -w)) = fun w => u (-w) * Real.cos (τ * w) := by
    funext w; rw [mul_neg, Real.cos_neg]
  have hi' : Integrable (fun w => u (-w) * Real.cos (τ * w)) := by
    have := hi.comp_neg
    rwa [e2] at this
  rw [e2] at hneg
  have e : (fun w => (u w + u (-w)) / 2 * Real.cos (τ * w))
      = fun w => (u w * Real.cos (τ * w) + u (-w) * Real.cos (τ * w)) / 2 := by funext w; ring
  rw [e, integral_div, integral_add hi hi', hneg]; ring

theorem sinTransform_od_vendored (h : IsBump a b u) (τ : ℝ) :
    sinTransform (fun w => (u w - u (-w)) / 2) τ = sinTransform u τ := by
  unfold sinTransform
  have hi := h.integrable_mul_vendored (φ := fun w => Real.sin (τ * w)) (by fun_prop)
  have hneg := integral_neg_eq_self (fun w => u w * Real.sin (τ * w)) (volume : Measure ℝ)
  have e2 : (fun w => u (-w) * Real.sin (τ * -w)) = fun w => -(u (-w) * Real.sin (τ * w)) := by
    funext w; rw [mul_neg, Real.sin_neg]; ring
  have hi' : Integrable (fun w => u (-w) * Real.sin (τ * w)) := by
    have := hi.comp_neg
    rw [e2] at this
    simpa using this.neg
  rw [e2, integral_neg] at hneg
  have e : (fun w => (u w - u (-w)) / 2 * Real.sin (τ * w))
      = fun w => (u w * Real.sin (τ * w) - u (-w) * Real.sin (τ * w)) / 2 := by funext w; ring
  rw [e, integral_div, integral_sub hi hi']
  linarith

/-- The archimedean integrand of the stationary form is integrable. -/
theorem IsBump.arch_integrable_vendored (h : IsBump a b u) :
    IntegrableOn (fun τ => (cosTransform u τ ^ 2 + sinTransform u τ ^ 2) * archKernel τ) (Set.Ioi 0) := by
  have he := h.ev_window_vendored
  have ho := h.od_window_vendored
  have hH := isWindow_anti_vendored ho
  have h1 := RH.Bet.integrableOn_sq_arch he
  have h2 := integrableOn_tau_sq_vendored hH (φ := archKernel) (fun hw => RH.Bet.integrableOn_sq_arch hw)
  have hS : ∀ τ : ℝ, sinTransform u τ
      = -τ * cosTransform (anti (Real.exp (2 * max |a| |b|)) (fun w => (u w - u (-w)) / 2)) τ := by
    intro τ
    have := sinTransform_deriv_vendored hH τ
    rw [deriv_anti_vendored ho, sinTransform_od_vendored h] at this
    exact this
  have e : (fun τ => (cosTransform u τ ^ 2 + sinTransform u τ ^ 2) * archKernel τ)
      = fun τ => cosTransform (fun w => (u w + u (-w)) / 2) τ ^ 2 * archKernel τ
        + τ ^ 2 * cosTransform (anti (Real.exp (2 * max |a| |b|)) (fun w => (u w - u (-w)) / 2)) τ ^ 2
          * archKernel τ := by
    funext τ
    rw [cosTransform_ev_vendored h τ, hS τ]; ring
  rw [e]
  exact h1.add h2

/-- The autocorrelation of a function supported in `[a, b]` vanishes at lags beyond `b − a`. -/
theorem IsBump.autocorr_far_vendored (h : IsBump a b u) {s : ℝ} (hs : b - a < s) : autocorr u s = 0 := by
  unfold autocorr
  have : (fun w => u w * u (w + s)) = fun _ => 0 := by
    funext w
    rcases lt_or_ge w a with hw | hw
    · rw [h.support w (Or.inl hw), zero_mul]
    · rw [h.support (w + s) (Or.inr (by linarith)), mul_zero]
  rw [this, integral_zero]

/-- The full comb of a function supported in `[a, b]` is a finite sum. -/
theorem IsBump.combS_eq_sum_vendored (h : IsBump a b u) {N : ℕ} (hN : Real.exp (b - a) < N) :
    combS u = ∑ n ∈ Finset.range N, Λ n / Real.sqrt (n : ℝ) * autocorr u (Real.log (n : ℝ)) := by
  unfold combS
  apply tsum_eq_sum
  intro n hn
  have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast not_lt.mp (fun hlt => hn (Finset.mem_range.mpr hlt))
  have hlog : b - a < Real.log (n : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos (b - a)) (lt_of_lt_of_le hN hn')
    rwa [Real.log_exp] at this
  rw [h.autocorr_far_vendored hlog, mul_zero]

theorem autocorr_quad_vendored (hu : IsBump a b u) (hv : IsBump a b v) (t s : ℝ) :
    autocorr (fun w => u w + t * v w) s
      = (1 - t) * autocorr u s + (t ^ 2 - t) * autocorr v s + t * autocorr (fun w => u w + v w) s := by
  unfold autocorr
  have huv := hu.add_vendored hv
  have i1 := hu.integrable_mul_vendored (φ := fun w => u (w + s)) (hu.continuous_vendored.comp (by fun_prop))
  have i2 := hv.integrable_mul_vendored (φ := fun w => v (w + s)) (hv.continuous_vendored.comp (by fun_prop))
  have i3 := huv.integrable_mul_vendored (φ := fun w => u (w + s) + v (w + s))
    ((hu.continuous_vendored.comp (by fun_prop)).add (hv.continuous_vendored.comp (by fun_prop)))
  have i12 : Integrable (fun w => (1 - t) * (u w * u (w + s)) + (t ^ 2 - t) * (v w * v (w + s))) :=
    (i1.const_mul _).add (i2.const_mul _)
  have e : (fun w => (u w + t * v w) * (u (w + s) + t * v (w + s)))
      = fun w => ((1 - t) * (u w * u (w + s)) + (t ^ 2 - t) * (v w * v (w + s)))
        + t * ((u w + v w) * (u (w + s) + v (w + s))) := by funext w; ring
  show ∫ w, (u w + t * v w) * (u (w + s) + t * v (w + s)) = _
  rw [e, integral_add i12 (i3.const_mul t), integral_add (i1.const_mul _) (i2.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul]

/-- **The stationary form is quadratic along every line**: `W(u + t v) = (1 − t) W(u) + (t² − t) W(v) + t W(u + v)`. -/
theorem weilS_quad_vendored (hu : IsBump a b u) (hv : IsBump a b v) (t : ℝ) :
    weilS (fun w => u w + t * v w) = (1 - t) * weilS u + (t ^ 2 - t) * weilS v + t * weilS (fun w => u w + v w) := by
  have huv := hu.add_vendored hv
  have hut := hu.add_vendored (hv.const_mul_vendored t)
  have hone : (fun w => u w + v w) = fun w => u w + 1 * v w := by funext w; ring
  -- the pole term
  have hP : poleP (fun w => u w + t * v w) * poleMoment (fun w => u w + t * v w)
      = (1 - t) * (poleP u * poleMoment u) + (t ^ 2 - t) * (poleP v * poleMoment v)
        + t * (poleP (fun w => u w + v w) * poleMoment (fun w => u w + v w)) := by
    rw [poleP_lin_vendored hu hv, poleMoment_lin_vendored hu hv, hone, poleP_lin_vendored hu hv, poleMoment_lin_vendored hu hv]; ring
  -- the archimedean term
  have hA : (∫ τ in Set.Ioi (0 : ℝ),
        (cosTransform (fun w => u w + t * v w) τ ^ 2 + sinTransform (fun w => u w + t * v w) τ ^ 2) * archKernel τ)
      = (1 - t) * (∫ τ in Set.Ioi (0 : ℝ), (cosTransform u τ ^ 2 + sinTransform u τ ^ 2) * archKernel τ)
        + (t ^ 2 - t) * (∫ τ in Set.Ioi (0 : ℝ), (cosTransform v τ ^ 2 + sinTransform v τ ^ 2) * archKernel τ)
        + t * (∫ τ in Set.Ioi (0 : ℝ),
            (cosTransform (fun w => u w + v w) τ ^ 2 + sinTransform (fun w => u w + v w) τ ^ 2) * archKernel τ) := by
    have j1 := hu.arch_integrable_vendored
    have j2 := hv.arch_integrable_vendored
    have j3 := huv.arch_integrable_vendored
    have j12 : IntegrableOn (fun τ => (1 - t) * ((cosTransform u τ ^ 2 + sinTransform u τ ^ 2) * archKernel τ)
        + (t ^ 2 - t) * ((cosTransform v τ ^ 2 + sinTransform v τ ^ 2) * archKernel τ)) (Set.Ioi 0) :=
      (j1.const_mul _).add (j2.const_mul _)
    have e : (fun τ => (cosTransform (fun w => u w + t * v w) τ ^ 2 + sinTransform (fun w => u w + t * v w) τ ^ 2)
          * archKernel τ)
        = fun τ => ((1 - t) * ((cosTransform u τ ^ 2 + sinTransform u τ ^ 2) * archKernel τ)
          + (t ^ 2 - t) * ((cosTransform v τ ^ 2 + sinTransform v τ ^ 2) * archKernel τ))
          + t * ((cosTransform (fun w => u w + v w) τ ^ 2 + sinTransform (fun w => u w + v w) τ ^ 2)
            * archKernel τ) := by
      funext τ
      rw [cosTransform_lin_vendored hu hv, sinTransform_lin_vendored hu hv, hone, cosTransform_lin_vendored hu hv, sinTransform_lin_vendored hu hv]; ring
    rw [e, integral_add j12 (j3.const_mul t), integral_add (j1.const_mul _) (j2.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul]
  -- the comb
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (b - a))
  have hC : combS (fun w => u w + t * v w)
      = (1 - t) * combS u + (t ^ 2 - t) * combS v + t * combS (fun w => u w + v w) := by
    rw [hut.combS_eq_sum_vendored hN, hu.combS_eq_sum_vendored hN, hv.combS_eq_sum_vendored hN, huv.combS_eq_sum_vendored hN,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [autocorr_quad_vendored hu hv]; ring
  unfold weilS
  rw [hP, hA, hC]; ring

/-- `W(u + t v) = W(u) + 2 t B(u, v) + t² W(v)` with `B` the polar pairing. -/
theorem weilS_add_smul_vendored (hu : IsBump a b u) (hv : IsBump a b v) (t : ℝ) :
    weilS (fun w => u w + t * v w) = weilS u + 2 * t * weilSB u v + t ^ 2 * weilS v := by
  rw [weilS_quad_vendored hu hv]; unfold weilSB; ring

/-- **The cross inequality is necessary.** Positivity at length `L'` gives Cauchy–Schwarz between any two functions supported in
`[0, L']`, in particular between the two copies of a shorter interval. Proof path: Levinson's condition is exactly the widening
step, not a stronger statement. -/
theorem cross_of_statPos_vendored {L L' : ℝ} (h1 : L ≤ L') (hL' : StatPos L') : Cross L L' := by
  intro u v hu hv
  have hu' : IsBump 0 L' u := hu.mono_vendored le_rfl h1
  have hv' : IsBump 0 L' v := hv.mono_vendored (by linarith) le_rfl
  have hq : ∀ t : ℝ, 0 ≤ weilS v * (t * t) + 2 * weilSB u v * t + weilS u := by
    intro t
    have := hL' _ (hu'.add_vendored (hv'.const_mul_vendored t))
    rw [weilS_add_smul_vendored hu' hv'] at this
    linarith
  have hd := discrim_le_zero hq
  unfold discrim at hd
  nlinarith

/-- **Levinson's step, both directions**: when the two copies overlap, positivity at length `L` makes positivity at length `L'`
equivalent to the cross Cauchy–Schwarz inequality. -/
theorem statPos_iff_cross_vendored {L L' : ℝ} (h1 : L ≤ L') (h2 : L' - L < L) (hL : StatPos L) :
    StatPos L' ↔ Cross L L' :=
  ⟨cross_of_statPos_vendored h1, statPos_of_cross_vendored h2 hL⟩

/-! ### The two parity sectors -/

/-- The stationary form is invariant under reflection `w ↦ −w`. -/
theorem weilS_neg_vendored (u : ℝ → ℝ) : weilS (fun w => u (-w)) = weilS u := by
  have hP : poleP (fun w => u (-w)) = poleMoment u := by
    unfold poleP poleMoment
    have h := integral_neg_eq_self (fun w => u w * Real.exp (-w / 2)) (volume : Measure ℝ)
    rw [← h]; congr 1; funext w; congr 2; ring
  have hM : poleMoment (fun w => u (-w)) = poleP u := by
    unfold poleP poleMoment
    have h := integral_neg_eq_self (fun w => u w * Real.exp (w / 2)) (volume : Measure ℝ)
    rw [← h]
  have hC : ∀ τ : ℝ, cosTransform (fun w => u (-w)) τ = cosTransform u τ := by
    intro τ
    unfold cosTransform
    have h := integral_neg_eq_self (fun w => u w * Real.cos (τ * w)) (volume : Measure ℝ)
    rw [← h]; congr 1; funext w; rw [mul_neg, Real.cos_neg]
  have hS : ∀ τ : ℝ, sinTransform (fun w => u (-w)) τ = -sinTransform u τ := by
    intro τ
    unfold sinTransform
    have h := integral_neg_eq_self (fun w => u w * Real.sin (τ * w)) (volume : Measure ℝ)
    rw [← h, ← integral_neg]; congr 1; funext w; rw [mul_neg, Real.sin_neg]; ring
  have hA : ∀ s : ℝ, autocorr (fun w => u (-w)) s = autocorr u s := by
    intro s
    unfold autocorr
    have h1 := integral_neg_eq_self (fun w => u w * u (w - s)) (volume : Measure ℝ)
    have h2 := integral_sub_right_eq_self (μ := volume) (fun w => u (w + s) * u w) s
    simp only [sub_add_cancel] at h2
    have e1 : (fun w => u (-w) * u (-(w + s))) = fun w => u (-w) * u (-w - s) := by
      funext w; congr 2; ring
    rw [e1, h1, h2]; congr 1; funext w; ring
  unfold weilS combS
  simp only [hP, hM, hC, hS, hA, neg_sq]
  ring

theorem IsBump.ev_vendored {c : ℝ} (h : IsBump (-c) c u) : IsBump (-c) c (fun w => (u w + u (-w)) / 2) :=
  ⟨(h.smooth.add (h.smooth.comp contDiff_neg)).div_const 2, fun w hw => by
    have h1 : u w = 0 := h.support w hw
    have h2 : u (-w) = 0 := h.support (-w) (by
      rcases hw with hw | hw
      · right; linarith
      · left; linarith)
    rw [h1, h2]; simp⟩

theorem IsBump.od_vendored {c : ℝ} (h : IsBump (-c) c u) : IsBump (-c) c (fun w => (u w - u (-w)) / 2) :=
  ⟨(h.smooth.sub (h.smooth.comp contDiff_neg)).div_const 2, fun w hw => by
    have h1 : u w = 0 := h.support w hw
    have h2 : u (-w) = 0 := h.support (-w) (by
      rcases hw with hw | hw
      · right; linarith
      · left; linarith)
    rw [h1, h2]; simp⟩

/-- **The stationary form splits into the even and the odd sector**: `W(u) = W(u_even) + W(u_odd)` for `u` supported in
`[−c, c]`. Proof path: stationary positivity at one level is the even positivity together with the odd sector. -/
theorem weilS_sector_vendored {c : ℝ} (h : IsBump (-c) c u) :
    weilS u = weilS (fun w => (u w + u (-w)) / 2) + weilS (fun w => (u w - u (-w)) / 2) := by
  have h1 := weilS_add_smul_vendored h.ev_vendored h.od_vendored 1
  have h2 := weilS_add_smul_vendored h.ev_vendored h.od_vendored (-1)
  have e1 : (fun w => (u w + u (-w)) / 2 + 1 * ((u w - u (-w)) / 2)) = u := by funext w; ring
  have e2 : (fun w => (u w + u (-w)) / 2 + -1 * ((u w - u (-w)) / 2)) = fun w => u (-w) := by funext w; ring
  rw [e1] at h1
  rw [e2, weilS_neg_vendored] at h2
  linarith




/-- **Stationary positivity at one level from its two sectors.** Proof path: the base of the Levinson door is the even
positivity and the odd sector. -/
theorem statPos_of_sectors_vendored {x : ℝ} (hx : 1 < x) (he : ∀ g : ℝ → ℝ, IsWindow x g → 0 ≤ weilForm x g) (ho : OddPos x) :
    StatPos (Real.log x) := by
  intro u hu
  have hc : IsBump (-(Real.log x / 2)) (Real.log x / 2) (shift (-(Real.log x / 2)) u) :=
    (hu.shift_vendored (-(Real.log x / 2))).mono_vendored (by linarith) (by linarith)
  have hsup : ∀ w : ℝ, Real.log x / 2 < |w| → w < -(Real.log x / 2) ∨ Real.log x / 2 < w := by
    intro w hw
    rcases lt_abs.mp hw with h | h
    · exact Or.inr h
    · exact Or.inl (by linarith)
  have hE : IsWindow x (fun w => (shift (-(Real.log x / 2)) u w + shift (-(Real.log x / 2)) u (-w)) / 2) :=
    ⟨hc.ev_vendored.smooth, fun w => by simp only [neg_neg]; ring, fun w hw => hc.ev_vendored.support w (hsup w hw)⟩
  have hO : IsOddWindow x (fun w => (shift (-(Real.log x / 2)) u w - shift (-(Real.log x / 2)) u (-w)) / 2) :=
    ⟨hc.od_vendored.smooth, fun w => by simp only [neg_neg]; ring, fun w hw => hc.od_vendored.support w (hsup w hw)⟩
  rw [← weilS_shift_vendored hu (-(Real.log x / 2)), weilS_sector_vendored hc, weilS_eq_weilForm_vendored (by linarith) hE]
  exact add_nonneg (he _ hE) (ho _ hO)

/-! ### Odd functions, and the pole moments of derivatives -/

section Moments

variable {g : ℝ → ℝ}

lemma cosTransform_of_odd_vendored (hodd : ∀ w, g (-w) = -g w) (τ : ℝ) : cosTransform g τ = 0 := by
  unfold cosTransform
  have h := integral_neg_eq_self (fun w => g w * Real.cos (τ * w)) (volume : Measure ℝ)
  have h2 : (fun w => g (-w) * Real.cos (τ * -w)) = fun w => -(g w * Real.cos (τ * w)) := by
    funext w; rw [hodd, mul_neg, Real.cos_neg]; ring
  rw [h2, integral_neg] at h
  linarith

lemma integral_deriv_mul_exp_vendored {f f' : ℝ → ℝ} (hd : ∀ w, HasDerivAt f (f' w) w) (hfc : Continuous f)
    (hf'c : Continuous f') (hc : HasCompactSupport f) (hc' : HasCompactSupport f') (c : ℝ) :
    ∫ w, f' w * Real.exp (c * w) = -c * ∫ w, f w * Real.exp (c * w) := by
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable (u := fun w => Real.exp (c * w)) (v := f)
    (u' := fun w => c * Real.exp (c * w)) (v' := f')
    (fun w _ => by
      have := ((hasDerivAt_id w).const_mul c).exp
      simpa [mul_comm] using this)
    (fun w _ => hd w)
    (((by fun_prop : Continuous fun w => Real.exp (c * w)).mul hf'c).integrable_of_hasCompactSupport hc'.mul_left)
    (((by fun_prop : Continuous fun w => c * Real.exp (c * w)).mul hfc).integrable_of_hasCompactSupport hc.mul_left)
    (((by fun_prop : Continuous fun w => Real.exp (c * w)).mul hfc).integrable_of_hasCompactSupport hc.mul_left)
  have e1 : ∫ w, f' w * Real.exp (c * w) = ∫ w, Real.exp (c * w) * f' w := by congr 1; funext w; ring
  have e2 : ∫ w, c * Real.exp (c * w) * f w = c * ∫ w, f w * Real.exp (c * w) := by
    rw [← integral_const_mul]; congr 1; funext w; ring
  rw [e1, key, e2]; ring

lemma poleMoment_eq_vendored (f : ℝ → ℝ) : poleMoment f = ∫ w, f w * Real.exp ((-1 / 2 : ℝ) * w) := by
  unfold poleMoment; congr 1; funext w; congr 2; ring

lemma poleP_eq_vendored (f : ℝ → ℝ) : poleP f = ∫ w, f w * Real.exp ((1 / 2 : ℝ) * w) := by
  unfold poleP; congr 1; funext w; congr 2; ring

lemma poleMoment_deriv_window_vendored {x : ℝ} {h : ℝ → ℝ} (hh : IsWindow x h) :
    poleMoment (deriv h) = (1 / 2) * poleMoment h := by
  rw [poleMoment_eq_vendored, poleMoment_eq_vendored, integral_deriv_mul_exp_vendored (window_hasDerivAt_vendored hh) hh.smooth.continuous
    (window_continuous_deriv_vendored hh) (RH.Thesis.Base.window_hasCompactSupport hh) (window_compact_deriv_vendored hh)]
  ring

lemma poleP_deriv_window_vendored {x : ℝ} {h : ℝ → ℝ} (hh : IsWindow x h) : poleP (deriv h) = -(1 / 2) * poleP h := by
  rw [poleP_eq_vendored, poleP_eq_vendored, integral_deriv_mul_exp_vendored (window_hasDerivAt_vendored hh) hh.smooth.continuous
    (window_continuous_deriv_vendored hh) (RH.Thesis.Base.window_hasCompactSupport hh) (window_compact_deriv_vendored hh)]

lemma poleMoment_deriv2_window_vendored {x : ℝ} {h : ℝ → ℝ} (hh : IsWindow x h) :
    poleMoment (deriv (deriv h)) = (1 / 4) * poleMoment h := by
  rw [poleMoment_eq_vendored, integral_deriv_mul_exp_vendored (window_hasDerivAt_deriv_vendored hh) (window_continuous_deriv_vendored hh)
    (isWindow_deriv2_vendored hh).smooth.continuous (window_compact_deriv_vendored hh)
    (RH.Thesis.Base.window_hasCompactSupport (isWindow_deriv2_vendored hh)), ← poleMoment_eq_vendored, poleMoment_deriv_window_vendored hh]
  ring

end Moments

/-! ### The door -/

/-- Stationary positivity at every length gives the stability hypothesis. -/
theorem stability_of_statPos_vendored (h : ∀ L : ℝ, 0 < L → StatPos L) : StabilityHypothesis := by
  intro x hx g hg
  have hb : IsBump (-(Real.log x / 2)) (Real.log x / 2) g :=
    ⟨hg.smooth, fun w hw => hg.support w (by
      rcases hw with hw | hw
      · exact lt_abs.mpr (Or.inr (by linarith))
      · exact lt_abs.mpr (Or.inl hw))⟩
  have h0 := h (Real.log x) (Real.log_pos hx) _ ((hb.shift_vendored (Real.log x / 2)).mono_vendored (by linarith) (by linarith))
  rwa [weilS_shift_vendored hb, weilS_eq_weilForm_vendored (by linarith) hg] at h0

theorem statPos_log_nat_vendored {m : ℕ} (hm : 2 ≤ m) (hb : StatPos (Real.log (m : ℝ)))
    (hc : ∀ n : ℕ, m ≤ n → Cross (Real.log (n : ℝ)) (Real.log ((n : ℝ) + 1))) :
    ∀ n : ℕ, m ≤ n → StatPos (Real.log (n : ℝ)) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact hb
  | succ n hn ih =>
    have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm.trans hn
    have hpos : (0 : ℝ) < n := by linarith
    have h3 : Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) < Real.log (n : ℝ) := by
      have : Real.log ((n : ℝ) + 1) < Real.log ((n : ℝ) * n) := Real.log_lt_log (by linarith) (by nlinarith)
      rw [Real.log_mul hpos.ne' hpos.ne'] at this
      linarith
    have := statPos_of_cross_vendored h3 ih (hc n hn)
    simpa [Nat.cast_add, Nat.cast_one] using this

theorem statPos_all_vendored {m : ℕ} (h : ∀ n : ℕ, m ≤ n → StatPos (Real.log (n : ℝ))) : ∀ L : ℝ, 0 < L → StatPos L := by
  intro L _
  obtain ⟨n, hn⟩ := exists_nat_ge (max (Real.exp L) (m : ℝ))
  have hn2 : m ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  have hle : L ≤ Real.log (n : ℝ) := by
    have := Real.log_le_log (Real.exp_pos L) ((le_max_left _ _).trans hn)
    rwa [Real.log_exp] at this
  exact (h n hn2).mono_vendored hle

/-- **The Levinson door.** Stationary positivity at length `log m` (`m ≥ 2`) and, for every `n ≥ m`, the cross Cauchy–Schwarz
inequality between the two translated copies of the length-`log n` interval inside the length-`log (n + 1)` interval give RH.
Proof path: the widening step in Levinson's form. -/
theorem riemannHypothesis_of_cross_vendored {m : ℕ} (hm : 2 ≤ m) (hb : StatPos (Real.log (m : ℝ)))
    (hc : ∀ n : ℕ, m ≤ n → Cross (Real.log (n : ℝ)) (Real.log ((n : ℝ) + 1))) : _root_.RiemannHypothesis :=
  RH.riemann_hypothesis_of_zeta_ne_zero
    (RH.Window.leaf_of_thesisRH
      (TheSwing.stability_iff_rh.mp (stability_of_statPos_vendored (statPos_all_vendored (statPos_log_nat_vendored hm hb hc)))))

end RH.LevinsonStep

#print axioms RH.LevinsonStep.weilS_shift_vendored
#print axioms RH.LevinsonStep.weilS_eq_weilForm_vendored
#print axioms RH.LevinsonStep.statPos_of_cross_vendored
#print axioms RH.LevinsonStep.weilS_quad_vendored
#print axioms RH.LevinsonStep.statPos_iff_cross_vendored
#print axioms RH.LevinsonStep.stability_of_statPos_vendored
#print axioms RH.LevinsonStep.weilS_sector_vendored
#print axioms RH.LevinsonStep.statPos_of_sectors_vendored
#print axioms RH.LevinsonStep.riemannHypothesis_of_cross_vendored
