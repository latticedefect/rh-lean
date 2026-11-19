-- VENDORED from intake/raw/plans_2026-11-15/one_sided_riesz/OneSidedFarDoor.lean@eae8e1d3b (whole file, sealed as it is; source sha256 edb69d647b7299358ba02d1860fde0231ade349e7a062d618cfede3f81d1df76): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Vendor.Whole.Nov15.MultiplierCover

/-!
# The one-sided far-range door

One sign of Levinson's cross term between a nonnegative piece and its translate far to the right gives the Riemann
hypothesis. Fix a sign `σ = ±1`. The hypothesis asks that for every nonnegative piece `φ` on `[0, a]` with
`0 < a ≤ 1/8` and every `e > 0`, `σ · weilSB φ (shift (log x + a + 1/8) φ) ≤ C x^e` for all large `x`. It asks for no
positivity of the Weil form, no level and no overlap of the two copies, and the bound may grow like `x^e`.

* `dilMult_self_ne_zero`: the multiplier of a nonnegative piece paired with itself does not vanish at `s ≠ 0` when
  `a · |Im s| ≤ 1`.
* `zeta_ne_zero_of_oneSided_far_self`: one sign at one exponent `e` gives `ζ(s) ≠ 0` on `Re s > ½ + e`.
* `riemannHypothesis_of_oneSided_far`: one sign at every exponent `e > 0` gives the Riemann hypothesis.
-/

set_option autoImplicit false
noncomputable section

namespace RH.OneSided

open MeasureTheory Set Filter Topology
open RH.CrossPairing RH.LevinsonStep

/-- Let `φ` be a nonnegative piece on `[0, a]`, not identically zero, let `δ > 0`, and let `s ≠ 0` with
`a · |Im s| ≤ 1`. Then the multiplier `dilMult` of the weight `kap` built from the cross-correlations of `φ` with
itself and with its derivative, at `a + δ` and `exp (2a + 2δ)`, does not vanish at `s`. On the one-sided route it
supplies the multiplier hypothesis of the far-pairing door for a piece paired with its own translate. -/
theorem dilMult_self_ne_zero {a δ : ℝ} {φ : ℝ → ℝ} (hφ : IsBump 0 a φ) (ha : 0 < a) (hδ : 0 < δ)
    (hnn : ∀ w, 0 ≤ φ w) {w₀ : ℝ} (h0 : φ w₀ ≠ 0) {s : ℂ} (hs0 : s ≠ 0) (hz : a * |s.im| ≤ 1) :
    dilMult (kap (crossCorr φ φ) (crossCorr φ (deriv φ)) (a + δ)) (Real.exp (a + a + 2 * δ)) s ≠ 0 := by
  have hv1 : ContDiff ℝ 1 φ := hφ.smooth.of_le (by exact_mod_cast le_top)
  have hXc : Continuous (crossCorr φ φ) :=
    continuous_crossCorr hφ.continuous hφ.hasCompactSupport hv1 hφ.hasCompactSupport
  have hX'c : Continuous (crossCorr φ (deriv φ)) :=
    continuous_crossCorr_deriv hφ.continuous hφ.hasCompactSupport (contDiff_one_deriv_of_smooth hφ.smooth)
      hφ.hasCompactSupport
  have hX : ∀ r, HasDerivAt (crossCorr φ φ) (crossCorr φ (deriv φ) r) r :=
    hasDerivAt_crossCorr hφ.continuous hφ.hasCompactSupport hv1 hφ.hasCompactSupport
  rw [dilMult_kap_eq hXc hX'c hX (a + δ) (by linarith) (crossCorr_zero_left hφ hφ (by linarith))
    (crossCorr_zero_right hφ hφ (by linarith)) s]
  have him : (s - 1 / 2).im = s.im := by simp
  refine mul_ne_zero (neg_ne_zero.mpr hs0) ?_
  refine integral_cexp_ne_zero hXc (crossCorr_nonneg hnn hnn)
    (crossCorr_self_pos hφ.continuous hφ.hasCompactSupport hnn h0) (ρ := a) (fun r hr => ?_)
    (by linarith) (by linarith) (s - 1 / 2) (by rw [him]; exact hz)
  rcases lt_abs.mp hr with h | h
  · exact crossCorr_zero_right hφ hφ h
  · exact crossCorr_zero_left hφ hφ (by linarith)

/-- Fix a sign `σ = ±1` and an exponent `e > 0`. Suppose that for every nonnegative piece `φ` on `[0, a]` with
`0 < a ≤ 1/8` there are `C` and `X0` with `σ · weilSB φ (shift (log x + a + 1/8) φ) ≤ C x^e` for every `x ≥ X0`.
Then `ζ(s) ≠ 0` whenever `Re s > ½ + e`. On the one-sided route it is the far-pairing door applied to a piece and its
own translate, with Levinson's cross term bounded on one side only. -/
theorem zeta_ne_zero_of_oneSided_far_self (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (e : ℝ) (he : 0 < e)
    (H : ∀ a : ℝ, 0 < a → a ≤ 1 / 8 → ∀ φ : ℝ → ℝ, IsBump 0 a φ → (∀ w, 0 ≤ φ w) →
      ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → σ * weilSB φ (shift (Real.log x + (a + 1 / 8)) φ) ≤ C * x ^ e)
    (s : ℂ) (hs : 1 / 2 + e < s.re) : riemannZeta s ≠ 0 := by
  have hden : 0 < |s.im| + 1 := by positivity
  have ha : 0 < min (1 / 8 : ℝ) (1 / (|s.im| + 1)) := lt_min (by norm_num) (by positivity)
  obtain ⟨a, haeq⟩ : ∃ a : ℝ, a = min (1 / 8 : ℝ) (1 / (|s.im| + 1)) := ⟨_, rfl⟩
  rw [← haeq] at ha
  have ha8 : a ≤ 1 / 8 := haeq ▸ min_le_left _ _
  have ha1 : a ≤ 1 / (|s.im| + 1) := haeq ▸ min_le_right _ _
  have haim : a * |s.im| ≤ 1 := by
    have h1 : a * |s.im| ≤ 1 / (|s.im| + 1) * |s.im| := mul_le_mul_of_nonneg_right ha1 (abs_nonneg _)
    have h2 : 1 / (|s.im| + 1) * |s.im| ≤ 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_one hden]
      linarith
    linarith
  obtain ⟨φ, hφ, hnn, hmid⟩ := exists_nonneg_bump ha
  have hlen : a + a + 2 * (1 / 8 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hs
    linarith
  have hmid0 : φ (a / 2) ≠ 0 := by
    rw [hmid]
    exact one_ne_zero
  exact zeta_ne_zero_of_oneSided_far hφ hφ ha ha (by norm_num : (0 : ℝ) < 1 / 8) hlen σ hσ e he
    (H a ha ha8 φ hφ hnn) s hs
    (dilMult_self_ne_zero hφ ha (by norm_num : (0 : ℝ) < 1 / 8) hnn hmid0 hs0 haim)

/-- Fix a sign `σ = ±1`. Suppose that for every nonnegative piece `φ` on `[0, a]` with `0 < a ≤ 1/8` and every
`e > 0` there are `C` and `X0` with `σ · weilSB φ (shift (log x + a + 1/8) φ) ≤ C x^e` for every `x ≥ X0`. Then the
Riemann hypothesis holds. This is the door of the one-sided route: one sign of Levinson's cross term between two
copies that do not overlap, with growth `x^e` allowed. -/
theorem riemannHypothesis_of_oneSided_far (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (H : ∀ a : ℝ, 0 < a → a ≤ 1 / 8 → ∀ φ : ℝ → ℝ, IsBump 0 a φ → (∀ w, 0 ≤ φ w) → ∀ e : ℝ, 0 < e →
      ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → σ * weilSB φ (shift (Real.log x + (a + 1 / 8)) φ) ≤ C * x ^ e) :
    RiemannHypothesis :=
  RH.riemann_hypothesis_of_zeta_ne_zero (fun s hs =>
    zeta_ne_zero_of_oneSided_far_self σ hσ ((s.re - 1 / 2) / 2) (by linarith)
      (fun a ha ha8 φ hφ hnn => H a ha ha8 φ hφ hnn _ (by linarith)) s (by linarith))

end RH.OneSided

#print axioms RH.OneSided.dilMult_self_ne_zero
#print axioms RH.OneSided.zeta_ne_zero_of_oneSided_far_self
#print axioms RH.OneSided.riemannHypothesis_of_oneSided_far
