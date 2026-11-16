-- VENDORED from intake/raw/plans_2026-11-13/levinson_step/CrossPairing.lean@cead5352 (whole file, sealed as it is; source sha256 95b3059838e0e2ab1a8a9d71198a48fb356183d4d2b779b52554f2f56c7a8c5c): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
-- rh-lean's own. The polar pairing of the stationary Weil form between a left piece and a right piece with disjoint supports,
-- in explicit form: the two pole moments, the Lévy density of the archimedean term against the cross-correlation, and the primes.
-- Builds on `OddSectorTwo` and `LevinsonStep` (this folder), the intake `ArchLevy` (`arch_eq_archPair`, `integrableOn_levyW_mul`)
-- and `OddPrimeTwo` (the even antiderivative of an odd window).
import Vendor.Whole.Nov13.OddSectorTwo

set_option autoImplicit false
noncomputable section

namespace RH.CrossPairing

open MeasureTheory RH.Thesis RH.ConnesVSQuad RH.OddPrimeTwo RH.LevinsonStep RH.OddSectorTwo
open scoped ArithmeticFunction

variable {a b a₁ b₁ a₂ b₂ c : ℝ} {f g u v : ℝ → ℝ}

/-! ### The archimedean term of the stationary form is the door's pairing of `2 A_f`, for every function -/

/-- The archimedean term of the stationary Weil form. -/
def archS (f : ℝ → ℝ) : ℝ :=
  (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ), (cosTransform f τ ^ 2 + sinTransform f τ ^ 2) * archKernel τ

lemma weilS_eq (f : ℝ → ℝ) : weilS f = 2 * (poleP f * poleMoment f) + archS f - 2 * combS f := rfl

lemma archS_even {x : ℝ} (hx : 1 < x) (hg : IsWindow x g) :
    archS g = archPair (Real.log x) (fun y => 2 * autocorr g y) := by
  have hk : ∀ τ : ℝ, (cosTransform g τ ^ 2 + sinTransform g τ ^ 2) * archKernel τ
      = cosTransform g τ ^ 2 * archKernel τ := by
    intro τ; rw [sinTransform_of_even hg.even]; ring
  simp only [archS, hk]
  exact arch_eq_archPair hx hg

lemma levy_int_window' {x : ℝ} (hx : 1 < x) (hf : IsWindow x f) :
    IntervalIntegrable (fun y => levyW y * (2 * autocorr f 0 - 2 * autocorr f y)) volume 0 (Real.log x) := by
  have hL : 0 < Real.log x := Real.log_pos hx
  have h1 := (integrableOn_levyW_mul hf).mono_set (Set.Ioc_subset_Ioi_self : Set.Ioc 0 (Real.log x) ⊆ Set.Ioi 0)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le]
  have e : (fun y => levyW y * (2 * autocorr f 0 - 2 * autocorr f y))
      = fun y => 2 * (levyW y * ((∫ w, f w ^ 2) - autocorr f y)) := by
    funext y; rw [autocorr_zero]; ring
  rw [e]
  exact h1.const_mul 2

lemma polar_odd {x : ℝ} (hg : IsOddWindow x g) (t : ℝ) :
    autocorr (anti x g) t + autocorr (deriv (deriv (anti x g))) t
      - autocorr (fun w => anti x g w + deriv (deriv (anti x g)) w) t = 2 * autocorr g t := by
  have h := autocorr_polar (isWindow_anti hg) t
  rw [show autocorr (deriv (anti x g)) t = autocorr g t by rw [deriv_anti hg]] at h
  exact h

lemma levy_int_odd {x : ℝ} (hx : 1 < x) (hg : IsOddWindow x g) :
    IntervalIntegrable (fun y => levyW y * (2 * autocorr g 0 - 2 * autocorr g y)) volume 0 (Real.log x) :=
  levy_int_polar (polar_odd hg) (levy_int_window' hx (isWindow_anti hg))
    (levy_int_window' hx (isWindow_deriv2 (isWindow_anti hg)))
    (levy_int_window' hx (isWindow_add (isWindow_anti hg) (isWindow_deriv2 (isWindow_anti hg))))

/-- The archimedean term of an odd window is the door's pairing of `2 A_g` (through the even antiderivative). -/
lemma archS_odd {x : ℝ} (hx : 1 < x) (hg : IsOddWindow x g) :
    archS g = archPair (Real.log x) (fun y => 2 * autocorr g y) := by
  have hh : IsWindow x (anti x g) := isWindow_anti hg
  have hdg : deriv (anti x g) = g := deriv_anti hg
  have h2 := isWindow_deriv2 hh
  have hs := isWindow_add hh h2
  have j1 := RH.Bet.integrableOn_sq_arch hh
  have j2 := RH.Bet.integrableOn_sq_arch h2
  have j3 := RH.Bet.integrableOn_sq_arch hs
  have e : (fun τ => (cosTransform g τ ^ 2 + sinTransform g τ ^ 2) * archKernel τ)
      = fun τ => (1 / 2) * ((cosTransform (anti x g) τ ^ 2 * archKernel τ
          + cosTransform (deriv (deriv (anti x g))) τ ^ 2 * archKernel τ)
        - cosTransform (fun w => anti x g w + deriv (deriv (anti x g)) w) τ ^ 2 * archKernel τ) := by
    funext τ
    have hS : sinTransform g τ = -τ * cosTransform (anti x g) τ := by
      have := sinTransform_deriv hh τ
      rwa [hdg] at this
    rw [cosTransform_of_odd hg.odd, hS]
    have ht := tau_sq_mul_sq hh τ
    linear_combination (archKernel τ) * ht
  have j12 : IntegrableOn (fun τ => cosTransform (anti x g) τ ^ 2 * archKernel τ
      + cosTransform (deriv (deriv (anti x g))) τ ^ 2 * archKernel τ) (Set.Ioi 0) := j1.add j2
  unfold archS
  rw [e, integral_const_mul, integral_sub j12 j3, integral_add j1 j2]
  have a1 := arch_eq_archPair hx hh
  have a2 := arch_eq_archPair hx h2
  have a3 := arch_eq_archPair hx hs
  have key := archPair_polar (polar_odd hg) (levy_int_window' hx hh) (levy_int_window' hx h2)
    (levy_int_window' hx hs)
  linear_combination (1 / 2) * a1 + (1 / 2) * a2 - (1 / 2) * a3 + (1 / 2) * key

lemma archPair_add {L : ℝ} {A1 A2 A : ℝ → ℝ} (hA : ∀ t, A t = A1 t + A2 t)
    (i1 : IntervalIntegrable (fun y => levyW y * (2 * A1 0 - 2 * A1 y)) volume 0 L)
    (i2 : IntervalIntegrable (fun y => levyW y * (2 * A2 0 - 2 * A2 y)) volume 0 L) :
    archPair L (fun y => 2 * A y) = archPair L (fun y => 2 * A1 y) + archPair L (fun y => 2 * A2 y)
      ∧ IntervalIntegrable (fun y => levyW y * (2 * A 0 - 2 * A y)) volume 0 L := by
  have e : (fun y => levyW y * (2 * A 0 - 2 * A y))
      = fun y => levyW y * (2 * A1 0 - 2 * A1 y) + levyW y * (2 * A2 0 - 2 * A2 y) := by
    funext y; rw [hA 0, hA y]; ring
  refine ⟨?_, by rw [e]; exact i1.add i2⟩
  simp only [archPair]
  rw [e, intervalIntegral.integral_add i1 i2, hA 0]
  ring

lemma autocorr_refl (u : ℝ → ℝ) (s : ℝ) : autocorr (fun w => u (-w)) s = autocorr u s := by
  unfold autocorr
  have h1 := integral_neg_eq_self (fun w => u w * u (w - s)) (volume : Measure ℝ)
  have h2 := integral_sub_right_eq_self (μ := volume) (fun w => u (w + s) * u w) s
  simp only [sub_add_cancel] at h2
  have e1 : (fun w => u (-w) * u (-(w + s))) = fun w => u (-w) * u (-w - s) := by
    funext w; congr 2; ring
  rw [e1, h1, h2]; congr 1; funext w; ring

/-- The autocorrelation splits into the even and the odd part's. -/
lemma autocorr_sector (h : IsBump (-c) c f) (s : ℝ) :
    autocorr f s = autocorr (fun w => (f w + f (-w)) / 2) s + autocorr (fun w => (f w - f (-w)) / 2) s := by
  have q := autocorr_quad h.ev h.od (-1) s
  have e1 : (fun w => (f w + f (-w)) / 2 + -1 * ((f w - f (-w)) / 2)) = fun w => f (-w) := by funext w; ring
  have e2 : (fun w => (f w + f (-w)) / 2 + (f w - f (-w)) / 2) = f := by funext w; ring
  rw [e1, e2, autocorr_refl] at q
  linarith

lemma archS_bump_centered (hc : 0 < c) (h : IsBump (-c) c f) :
    archS f = archPair (2 * c) (fun y => 2 * autocorr f y)
      ∧ IntervalIntegrable (fun y => levyW y * (2 * autocorr f 0 - 2 * autocorr f y)) volume 0 (2 * c) := by
  have hx : 1 < Real.exp (2 * c) := Real.one_lt_exp_iff.mpr (by linarith)
  have hlog : Real.log (Real.exp (2 * c)) = 2 * c := Real.log_exp _
  have hsup : ∀ w : ℝ, Real.log (Real.exp (2 * c)) / 2 < |w| → w < -c ∨ c < w := by
    intro w hw
    rw [hlog] at hw
    rcases lt_abs.mp hw with h1 | h1
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  have hE : IsWindow (Real.exp (2 * c)) (fun w => (f w + f (-w)) / 2) :=
    ⟨h.ev.smooth, fun w => by simp only [neg_neg]; ring, fun w hw => h.ev.support w (hsup w hw)⟩
  have hO : IsOddWindow (Real.exp (2 * c)) (fun w => (f w - f (-w)) / 2) :=
    ⟨h.od.smooth, fun w => by simp only [neg_neg]; ring, fun w hw => h.od.support w (hsup w hw)⟩
  have aE := archS_even hx hE
  have aO := archS_odd hx hO
  have iE := levy_int_window' hx hE
  have iO := levy_int_odd hx hO
  rw [hlog] at aE aO iE iO
  obtain ⟨hadd, hint⟩ := archPair_add (L := 2 * c) (autocorr_sector h) iE iO
  refine ⟨?_, hint⟩
  rw [hadd, ← aE, ← aO]
  have key : (∫ τ in Set.Ioi (0 : ℝ), (cosTransform f τ ^ 2 + sinTransform f τ ^ 2) * archKernel τ)
      = (∫ τ in Set.Ioi (0 : ℝ), (cosTransform (fun w => (f w + f (-w)) / 2) τ ^ 2
          + sinTransform (fun w => (f w + f (-w)) / 2) τ ^ 2) * archKernel τ)
        + ∫ τ in Set.Ioi (0 : ℝ), (cosTransform (fun w => (f w - f (-w)) / 2) τ ^ 2
          + sinTransform (fun w => (f w - f (-w)) / 2) τ ^ 2) * archKernel τ := by
    rw [← integral_add h.ev.arch_integrable h.od.arch_integrable]
    congr 1; funext τ
    rw [cosTransform_ev h τ, sinTransform_od h τ,
      sinTransform_of_even (g := fun w => (f w + f (-w)) / 2) hE.even τ,
      cosTransform_of_odd (g := fun w => (f w - f (-w)) / 2) hO.odd τ]
    ring
  unfold archS
  rw [key]; ring

lemma archS_shift (h : IsBump a b u) (t : ℝ) : archS (shift t u) = archS u := by
  have hk : ∀ τ : ℝ, cosTransform (shift t u) τ ^ 2 + sinTransform (shift t u) τ ^ 2
      = cosTransform u τ ^ 2 + sinTransform u τ ^ 2 := by
    intro τ
    rw [cosTransform_shift h, sinTransform_shift h]
    have := Real.sin_sq_add_cos_sq (τ * t)
    nlinarith [this]
  simp only [archS, hk]

/-- **The archimedean term of the stationary form, for every smooth function supported in `[a, b]`**:
`(1/π) ∫₀^∞ (C_f² + S_f²) k = archPair (b − a) (2 A_f)`, the Lévy form `c_L · 2A_f(0) + ½ ∫₀ᴸ w(y)(2A_f(0) − 2A_f(y)) dy`. -/
theorem archS_bump (hab : a < b) (h : IsBump a b f) :
    archS f = archPair (b - a) (fun y => 2 * autocorr f y)
      ∧ IntervalIntegrable (fun y => levyW y * (2 * autocorr f 0 - 2 * autocorr f y)) volume 0 (b - a) := by
  have hc : 0 < (b - a) / 2 := by linarith
  have hs : IsBump (-((b - a) / 2)) ((b - a) / 2) (shift (-((a + b) / 2)) f) :=
    (h.shift (-((a + b) / 2))).mono (by linarith) (by linarith)
  obtain ⟨h1, h2⟩ := archS_bump_centered hc hs
  rw [archS_shift h] at h1
  simp only [autocorr_shift] at h1 h2
  rw [show 2 * ((b - a) / 2) = b - a by ring] at h1 h2
  exact ⟨h1, h2⟩

/-! ### The cross pairing of a left piece and a right piece -/

/-- The cross-correlation `X(y) = ∫ u(w) v(w + y) dw`. -/
def crossCorr (u v : ℝ → ℝ) (y : ℝ) : ℝ := ∫ w, u w * v (w + y)

lemma autocorr_add (hu : IsBump a b u) (hv : IsBump a b v) (s : ℝ) :
    autocorr (fun w => u w + v w) s = autocorr u s + autocorr v s + (crossCorr u v s + crossCorr v u s) := by
  unfold autocorr crossCorr
  have cu : Continuous fun w => u (w + s) := hu.continuous.comp (by fun_prop)
  have cv : Continuous fun w => v (w + s) := hv.continuous.comp (by fun_prop)
  have i1 : Integrable (fun w => u w * u (w + s)) := hu.integrable_mul cu
  have i2 : Integrable (fun w => v w * v (w + s)) := hv.integrable_mul cv
  have i3 : Integrable (fun w => u w * v (w + s)) := hu.integrable_mul cv
  have i4 : Integrable (fun w => v w * u (w + s)) := hv.integrable_mul cu
  have i12 : Integrable (fun w => u w * u (w + s) + v w * v (w + s)) := i1.add i2
  have i34 : Integrable (fun w => u w * v (w + s) + v w * u (w + s)) := i3.add i4
  have e : (fun w => (u w + v w) * (u (w + s) + v (w + s)))
      = fun w => (u w * u (w + s) + v w * v (w + s)) + (u w * v (w + s) + v w * u (w + s)) := by
    funext w; ring
  show ∫ w, (u w + v w) * (u (w + s) + v (w + s)) = _
  rw [e, integral_add i12 i34, integral_add i1 i2, integral_add i3 i4]

/-- With `u` to the left of `v`, the cross-correlation in the other order vanishes at nonnegative lags. -/
lemma crossCorr_right_zero (hu : IsBump a₁ b₁ u) (hv : IsBump a₂ b₂ v) (h12 : b₁ < a₂) {y : ℝ} (hy : 0 ≤ y) :
    crossCorr v u y = 0 := by
  unfold crossCorr
  have : (fun w => v w * u (w + y)) = fun _ => 0 := by
    funext w
    rcases lt_or_ge w a₂ with hw | hw
    · rw [hv.support w (Or.inl hw), zero_mul]
    · rw [hu.support (w + y) (Or.inr (by linarith)), mul_zero]
  rw [this, integral_zero]

/-- The cross-correlation vanishes at lags below the gap `a₂ − b₁`. -/
lemma crossCorr_left_zero (hu : IsBump a₁ b₁ u) (hv : IsBump a₂ b₂ v) {y : ℝ} (hy : y < a₂ - b₁) :
    crossCorr u v y = 0 := by
  unfold crossCorr
  have : (fun w => u w * v (w + y)) = fun _ => 0 := by
    funext w
    rcases le_or_gt w b₁ with hw | hw
    · rw [hv.support (w + y) (Or.inl (by linarith)), mul_zero]
    · rw [hu.support w (Or.inr hw), zero_mul]
  rw [this, integral_zero]

/-- The cross-correlation vanishes at lags beyond `b₂ − a₁`. -/
lemma crossCorr_far_zero (hu : IsBump a₁ b₁ u) (hv : IsBump a₂ b₂ v) {y : ℝ} (hy : b₂ - a₁ < y) :
    crossCorr u v y = 0 := by
  unfold crossCorr
  have : (fun w => u w * v (w + y)) = fun _ => 0 := by
    funext w
    rcases lt_or_ge w a₁ with hw | hw
    · rw [hu.support w (Or.inl hw), zero_mul]
    · rw [hv.support (w + y) (Or.inr (by linarith)), mul_zero]
  rw [this, integral_zero]

/-- **The cross pairing of a left piece and a right piece.** For `u` supported in `[a₁, b₁]` and `v` in `[a₂, b₂]` with
`b₁ < a₂`, the polar pairing of the stationary Weil form is the two pole moments, minus half the Lévy density against the
cross-correlation `X(y) = ∫ u(w) v(w + y) dw`, minus the primes read on `X`:
`B(u, v) = M₊(u) M₋(v) + M₊(v) M₋(u) − ½ ∫₀ᴸ w(y) X(y) dy − Σ_n Λ(n) n^{−1/2} X(log n)`, `L = b₂ − a₁`. Proof path: the cross
term of Levinson's step between pieces that do not overlap. -/
theorem weilSB_of_disjoint (hu : IsBump a₁ b₁ u) (hv : IsBump a₂ b₂ v) (ha : a₁ ≤ b₁) (hb : a₂ ≤ b₂)
    (h12 : b₁ < a₂) :
    weilSB u v = poleP u * poleMoment v + poleP v * poleMoment u
      - (1 / 2) * (∫ y in (0:ℝ)..(b₂ - a₁), levyW y * crossCorr u v y)
      - ∑' n : ℕ, Λ n / Real.sqrt (n : ℝ) * crossCorr u v (Real.log (n : ℝ)) := by
  have hu' : IsBump a₁ b₂ u := hu.mono le_rfl (by linarith)
  have hv' : IsBump a₁ b₂ v := hv.mono (by linarith) le_rfl
  have huv := hu'.add hv'
  have hab : a₁ < b₂ := by linarith
  obtain ⟨au, iu⟩ := archS_bump hab hu'
  obtain ⟨av, iv⟩ := archS_bump hab hv'
  obtain ⟨auv, iuv⟩ := archS_bump hab huv
  have hX0u : crossCorr u v 0 = 0 := crossCorr_left_zero hu hv (by linarith)
  have hX0v : crossCorr v u 0 = 0 := crossCorr_right_zero hu hv h12 le_rfl
  have h0 : autocorr (fun w => u w + v w) 0 = autocorr u 0 + autocorr v 0 := by
    rw [autocorr_add hu' hv', hX0u, hX0v]; ring
  -- the archimedean term
  have hArch : archS (fun w => u w + v w) - archS u - archS v
      = -(∫ y in (0:ℝ)..(b₂ - a₁), levyW y * crossCorr u v y) := by
    have hI : (∫ y in (0:ℝ)..(b₂ - a₁), levyW y
          * (2 * autocorr (fun w => u w + v w) 0 - 2 * autocorr (fun w => u w + v w) y))
        - (∫ y in (0:ℝ)..(b₂ - a₁), levyW y * (2 * autocorr u 0 - 2 * autocorr u y))
        - (∫ y in (0:ℝ)..(b₂ - a₁), levyW y * (2 * autocorr v 0 - 2 * autocorr v y))
        = -2 * ∫ y in (0:ℝ)..(b₂ - a₁), levyW y * crossCorr u v y := by
      have iuvu : IntervalIntegrable (fun y => levyW y
          * (2 * autocorr (fun w => u w + v w) 0 - 2 * autocorr (fun w => u w + v w) y)
          - levyW y * (2 * autocorr u 0 - 2 * autocorr u y)) volume 0 (b₂ - a₁) := iuv.sub iu
      rw [← intervalIntegral.integral_sub iuv iu, ← intervalIntegral.integral_sub iuvu iv,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [Set.uIcc_of_le (by linarith : (0:ℝ) ≤ b₂ - a₁)] at hy
      have hAy := autocorr_add hu' hv' y
      rw [crossCorr_right_zero hu hv h12 hy.1] at hAy
      linear_combination (2 * levyW y) * h0 - (2 * levyW y) * hAy
    rw [auv, au, av]
    simp only [archPair]
    linear_combination (RH.Thesis.archKernel 0 + ∫ t in Set.Ioi (b₂ - a₁), levyW t) * h0 + (1 / 2) * hI
  -- the pole term
  have hone : (fun w => u w + v w) = fun w => u w + 1 * v w := by funext w; ring
  have hPole : poleP (fun w => u w + v w) * poleMoment (fun w => u w + v w) - poleP u * poleMoment u
      - poleP v * poleMoment v = poleP u * poleMoment v + poleP v * poleMoment u := by
    rw [hone, poleP_lin hu' hv', poleMoment_lin hu' hv']; ring
  -- the comb
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (b₂ - a₁))
  have hComb : combS (fun w => u w + v w) - combS u - combS v
      = ∑' n : ℕ, Λ n / Real.sqrt (n : ℝ) * crossCorr u v (Real.log (n : ℝ)) := by
    rw [huv.combS_eq_sum hN, hu'.combS_eq_sum hN, hv'.combS_eq_sum hN, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, tsum_eq_sum (s := Finset.range N)]
    · refine Finset.sum_congr rfl fun n _ => ?_
      have hAn := autocorr_add hu' hv' (Real.log (n : ℝ))
      rw [crossCorr_right_zero hu hv h12 (Real.log_natCast_nonneg n)] at hAn
      rw [hAn]; ring
    · intro n hn
      have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast not_lt.mp (fun hlt => hn (Finset.mem_range.mpr hlt))
      have hlog : b₂ - a₁ < Real.log (n : ℝ) := by
        have := Real.log_lt_log (Real.exp_pos (b₂ - a₁)) (lt_of_lt_of_le hN hn')
        rwa [Real.log_exp] at this
      rw [crossCorr_far_zero hu hv hlog, mul_zero]
  unfold weilSB
  rw [weilS_eq, weilS_eq u, weilS_eq v]
  linear_combination hPole + (1 / 2) * hArch - hComb

/-! ### The kernel form: pole, trivial zeros, primes -/

/-- Exponential moments of the cross-correlation factor: `∫ X(y) e^{cy} dy = (∫ u e^{−cw}) (∫ v e^{cz})`. -/
lemma integral_crossCorr_exp (hu : IsBump a₁ b₁ u) (hv : IsBump a₂ b₂ v) (c : ℝ) :
    Integrable (fun y => crossCorr u v y * Real.exp (c * y))
      ∧ ∫ y, crossCorr u v y * Real.exp (c * y)
        = (∫ w, u w * Real.exp (-(c * w))) * ∫ z, v z * Real.exp (c * z) := by
  have huc := hu.continuous
  have hvc := hv.continuous
  set H : ℝ → ℝ → ℝ := fun w t => u w * v (w + t) * Real.exp (c * t) with hH
  have hHc : Continuous (Function.uncurry H) := by
    simp only [hH]
    fun_prop
  have hHs : HasCompactSupport (Function.uncurry H) := by
    refine HasCompactSupport.intro (K := Set.Icc a₁ b₁ ×ˢ Set.Icc (a₂ - b₁) (b₂ - a₁))
      (isCompact_Icc.prod isCompact_Icc) fun z hz => ?_
    simp only [Function.uncurry, hH]
    rw [Set.mem_prod, not_and_or] at hz
    by_cases h1 : z.1 ∈ Set.Icc a₁ b₁
    · have hz2 : z.2 ∉ Set.Icc (a₂ - b₁) (b₂ - a₁) := hz.resolve_left (not_not.mpr h1)
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hz2
      have hv0 : v (z.1 + z.2) = 0 := hv.support _ (by
        rcases hz2 with h | h
        · left; linarith [h1.2]
        · right; linarith [h1.1])
      rw [hv0]; ring
    · have hu0 : u z.1 = 0 := hu.support _ (by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at h1; exact h1)
      rw [hu0]; ring
  have hHi : Integrable (Function.uncurry H) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hHc.integrable_of_hasCompactSupport hHs
  have hinner : ∀ t, ∫ w, H w t = crossCorr u v t * Real.exp (c * t) := by
    intro t
    simp only [hH]
    rw [integral_mul_const]
    rfl
  have hMM : (∫ w, u w * Real.exp (-(c * w))) * (∫ z, v z * Real.exp (c * z)) = ∫ w, ∫ t, H w t := by
    rw [← integral_mul_const]
    congr 1
    funext w
    rw [← integral_const_mul,
      ← integral_add_right_eq_self (fun z => u w * Real.exp (-(c * w)) * (v z * Real.exp (c * z))) w]
    congr 1
    funext t
    simp only [hH]
    have he : Real.exp (c * t) = Real.exp (-(c * w)) * Real.exp (c * (w + t)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [add_comm t w, he]
    ring
  refine ⟨?_, ?_⟩
  · have hi := hHi.integral_prod_right
    refine hi.congr (Filter.Eventually.of_forall fun t => ?_)
    exact hinner t
  · rw [hMM, integral_integral_swap hHi]
    congr 1
    funext t
    exact (hinner t).symm

/-- The kernel of the cross pairing at positive lags: the pole `e^{y/2}` minus the trivial zeros
`e^{−5y/2}/(1 − e^{−2y}) = Σ_{m ≥ 1} e^{−(2m + ½)y}`. -/
def crossK (y : ℝ) : ℝ := Real.exp (y / 2) - Real.exp (-(5 * y) / 2) / (1 - Real.exp (-2 * y))

lemma crossK_eq {y : ℝ} (hy : 0 < y) :
    crossK y = Real.exp (1 / 2 * y) + Real.exp (-1 / 2 * y) - 1 / 2 * levyW y := by
  have hq : 1 - Real.exp (-2 * y) ≠ 0 := by
    have h := Real.exp_lt_exp.mpr (show -2 * y < 0 by linarith)
    rw [Real.exp_zero] at h
    linarith
  have h5 : Real.exp (-(5 * y) / 2) = Real.exp (-1 / 2 * y) * Real.exp (-2 * y) := by
    rw [← Real.exp_add]; congr 1; ring
  have h1 : Real.exp (-y / 2) = Real.exp (-1 / 2 * y) := by congr 1; ring
  have h2 : Real.exp (y / 2) = Real.exp (1 / 2 * y) := by congr 1; ring
  unfold crossK levyW
  rw [h5, h1, h2, div_eq_mul_inv, div_eq_mul_inv]
  have hinv := inv_mul_cancel₀ hq
  linear_combination (Real.exp (-1 / 2 * y)) * hinv

/-- The trivial zeros as a series: `e^{−5y/2}/(1 − e^{−2y}) = Σ_{m ≥ 0} e^{−(2(m + 1) + ½) y}` for `y > 0`. -/
lemma hasSum_trivial {y : ℝ} (hy : 0 < y) :
    HasSum (fun m : ℕ => Real.exp (-(2 * ((m : ℝ) + 1) + 1 / 2) * y))
      (Real.exp (-(5 * y) / 2) / (1 - Real.exp (-2 * y))) := by
  have hq0 : 0 ≤ Real.exp (-2 * y) := (Real.exp_pos _).le
  have hq1 : Real.exp (-2 * y) < 1 := by
    have h := Real.exp_lt_exp.mpr (show -2 * y < 0 by linarith)
    rwa [Real.exp_zero] at h
  have hg := (hasSum_geometric_of_lt_one hq0 hq1).mul_left (Real.exp (-(5 * y) / 2))
  have e : (fun m : ℕ => Real.exp (-(2 * ((m : ℝ) + 1) + 1 / 2) * y))
      = fun m : ℕ => Real.exp (-(5 * y) / 2) * Real.exp (-2 * y) ^ m := by
    funext m
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; ring
  rw [e, div_eq_mul_inv]
  exact hg

/-- **The cross pairing in kernel form.** For `u` to the left of `v` with disjoint supports,
`B(u, v) = ∫₀ᴸ (e^{y/2} − e^{−5y/2}/(1 − e^{−2y})) X(y) dy − Σ_n Λ(n) n^{−1/2} X(log n)`, `X` the cross-correlation: the pole, the
trivial zeros and the primes. Proof path: the cross term of Levinson's step is the explicit formula's kernel read on the
cross-correlation of the two pieces. -/
theorem weilSB_of_disjoint_kernel (hu : IsBump a₁ b₁ u) (hv : IsBump a₂ b₂ v) (ha : a₁ ≤ b₁) (hb : a₂ ≤ b₂)
    (h12 : b₁ < a₂) :
    weilSB u v = (∫ y in (0:ℝ)..(b₂ - a₁), crossK y * crossCorr u v y)
      - ∑' n : ℕ, Λ n / Real.sqrt (n : ℝ) * crossCorr u v (Real.log (n : ℝ)) := by
  have hL : (0:ℝ) ≤ b₂ - a₁ := by linarith
  have hu' : IsBump a₁ b₂ u := hu.mono le_rfl (by linarith)
  have hv' : IsBump a₁ b₂ v := hv.mono (by linarith) le_rfl
  have hab : a₁ < b₂ := by linarith
  obtain ⟨_, iu⟩ := archS_bump hab hu'
  obtain ⟨_, iv⟩ := archS_bump hab hv'
  obtain ⟨_, iuv⟩ := archS_bump hab (hu'.add hv')
  have hX0u : crossCorr u v 0 = 0 := crossCorr_left_zero hu hv (by linarith)
  have hX0v : crossCorr v u 0 = 0 := crossCorr_right_zero hu hv h12 le_rfl
  have h0 : autocorr (fun w => u w + v w) 0 = autocorr u 0 + autocorr v 0 := by
    rw [autocorr_add hu' hv', hX0u, hX0v]; ring
  -- the three pieces are integrable on `[0, L]`
  have iW : IntervalIntegrable (fun y => levyW y * crossCorr u v y) volume 0 (b₂ - a₁) := by
    have hcomb := (((iuv.sub iu).sub iv).const_mul (-1 / 2 : ℝ))
    refine hcomb.congr fun y hy => ?_
    rw [Set.uIoc_of_le hL] at hy
    have hAy := autocorr_add hu' hv' y
    rw [crossCorr_right_zero hu hv h12 hy.1.le] at hAy
    linear_combination (-levyW y) * h0 + (levyW y) * hAy
  obtain ⟨jp, vp⟩ := integral_crossCorr_exp hu hv (1 / 2)
  obtain ⟨jm, vm⟩ := integral_crossCorr_exp hu hv (-1 / 2)
  have hcut : ∀ c : ℝ, (∫ y, crossCorr u v y * Real.exp (c * y))
      = ∫ y in (0:ℝ)..(b₂ - a₁), crossCorr u v y * Real.exp (c * y) := by
    intro c
    rw [intervalIntegral.integral_of_le hL]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hy
    rcases hy with hy | hy
    · rw [crossCorr_left_zero hu hv (by linarith), zero_mul]
    · rw [crossCorr_far_zero hu hv hy, zero_mul]
  have hp : poleP v * poleMoment u = ∫ y in (0:ℝ)..(b₂ - a₁), crossCorr u v y * Real.exp (1 / 2 * y) := by
    rw [← hcut, vp, poleP_eq, poleMoment_eq, mul_comm]
    congr 2; funext w; congr 2; ring
  have hm : poleP u * poleMoment v = ∫ y in (0:ℝ)..(b₂ - a₁), crossCorr u v y * Real.exp (-1 / 2 * y) := by
    rw [← hcut, vm, poleP_eq, poleMoment_eq]
    congr 2; funext w; congr 2; ring
  have kp : IntervalIntegrable (fun y => crossCorr u v y * Real.exp (1 / 2 * y)) volume 0 (b₂ - a₁) :=
    jp.intervalIntegrable
  have km : IntervalIntegrable (fun y => crossCorr u v y * Real.exp (-1 / 2 * y)) volume 0 (b₂ - a₁) :=
    jm.intervalIntegrable
  have kpm : IntervalIntegrable (fun y => crossCorr u v y * Real.exp (1 / 2 * y)
      + crossCorr u v y * Real.exp (-1 / 2 * y)) volume 0 (b₂ - a₁) := kp.add km
  have kW : IntervalIntegrable (fun y => 1 / 2 * (levyW y * crossCorr u v y)) volume 0 (b₂ - a₁) :=
    iW.const_mul _
  have hK : (∫ y in (0:ℝ)..(b₂ - a₁), crossK y * crossCorr u v y)
      = (∫ y in (0:ℝ)..(b₂ - a₁), crossCorr u v y * Real.exp (1 / 2 * y))
        + (∫ y in (0:ℝ)..(b₂ - a₁), crossCorr u v y * Real.exp (-1 / 2 * y))
        - 1 / 2 * ∫ y in (0:ℝ)..(b₂ - a₁), levyW y * crossCorr u v y := by
    rw [← intervalIntegral.integral_add kp km, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub kpm kW]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le hL] at hy
    rcases eq_or_lt_of_le hy.1 with h | h
    · rw [← h, hX0u]; ring
    · rw [crossK_eq h]; ring
  rw [weilSB_of_disjoint hu hv ha hb h12, hK, hp, hm]
  ring

end RH.CrossPairing

#print axioms RH.CrossPairing.archS_bump
#print axioms RH.CrossPairing.weilSB_of_disjoint
#print axioms RH.CrossPairing.hasSum_trivial
#print axioms RH.CrossPairing.weilSB_of_disjoint_kernel
