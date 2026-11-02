-- VENDORED from intake/raw/plans_2026-11-02/ghost_digamma/GhostDigamma.lean@7bd1141c (whole file; commit 7bd1141c, ghost chase closed): the module laid out at Gate A as Plans.Nov02.GhostDigamma, minus the
-- declarations frozen in ['Def_RH_GhostDigamma'], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit27. Do not edit; regenerate.
import Vendor.Nov01.ConnectWeil
import Theorems.Thm_RH_Thesis_CC_plancherel_window
import Theorems.Thm_RH_Thesis_CC_hasSum_t0
import Theorems.Thm_RH_Thesis_CC_window_hasCompactSupport
import Theorems.Thm_RH_Thesis_CC_deriv_contDiff
import Definitions.Def_RH_GhostDigamma

/-!
# Ghost chase, closed: the digamma estimate behind `negExists_level_vendored` (2026-11-02)

Tom: "deploy the sonnets" (follow-up to "wow there are a lot of places where we wanted to use digamma").

Intake file, not built. Imports the sealed `Vendor.Nov01.ConnectWeil` and a few sealed `Theorems/` stubs only. No unproved placeholder; every
declaration depends only on `propext`, `Classical.choice`, `Quot.sound` (checked with `lean_verify`).

`doors/ghost/Ghost.lean` had exactly one open placeholder, `negExists_level_vendored`: a window of level `n+1` with `Aq n g < 0`, for every `n ≥ 2`
(numerically `-0.1199` for `exp (-1/(1-(w/L)²))`), "a digamma estimate". This file proves it, for every `n ≥ 2`, with a window
chosen for provability.

## What is proved

* `negExists_level_vendored : 2 ≤ n → NegExists n (n+1)` (same statement as `RH.Ghost.negExists_level_vendored`; `Bq`, `Aq`, `NegExists` are
  copied verbatim from `Ghost.lean`).
* `Aq_bump_le_vendored : Aq x bump ≤ -0.0575` for **every** cut `x` (not only `x = 2`): the prime term is `≥ 0` because the bump is
  `≥ 0`, so no support argument on `A_g(log m)` is needed. `bump w = S(4(1/2-w)) S(4(1/2+w))`, `S = Real.smoothTransition`,
  is a `C^∞` even window of every level `≥ 3` (support `[-1/2, 1/2]`, `log 3 / 2 > 1/2`).
* `archKernel_le_quad_vendored : k(τ) ≤ -0.62 + 0.0182 τ²` for all `τ` (the sharpened digamma upper bound). It is a Jensen-type bound:
  `k(τ) = k(0) + Σ_n termK n τ` is a concave function of `s = (τ/2)²` (`termK_le_tangent`: each Lorentzian term lies below its
  tangent at `s₀ = 7`), heads of 8 terms exact, the tail telescoped (`termK_le_tail`, `tsum_termK_tail_le`), assembled in
  `archKernel_le_aux`. Replaces the sealed `termK_le` (`k ≤ k(0) + (2π²/3)|τ|`), which was too weak.
* `archKernel_zero_le_vendored : k(0) ≤ -5.3175` (true `-5.3722`): sealed `hasSum_t0`, series cut at 31 terms, Mathlib's
  `γ > H₃₁ - log 32`, `log π > 1.13` (`log_pi_gt`), `log 2 < 0.6931471808`.
* `moment2_window_vendored : ∫₀^∞ τ² ĝ² = π ∫ g'²` and its integrability, for every window (Plancherel for the derivative, from
  Mathlib's `Real.fourier_deriv` and `SchwartzMap.integral_norm_sq_fourier`; sealed `plancherel_window` is the `τ⁰` case).
* `nine_sixteenths_le_integral_bump_sq_vendored : 9/16 ≤ ∫ u²` and `integral_bump_deriv_sq_le_vendored : ∫ (u')² ≤ 16`. The latter uses
  `deriv_smoothTransition_le_two_vendored : S' ≤ 2` (proved from the explicit derivative: `S' ≤ 1/(1-2x(1-x))` via `cosh d ≥ 1 + d²/2`),
  `S' ≥ 0`, and `∫_{(0,∞)} u' = -1`.
* `archBilin_bump_le_vendored : ∫₀^∞ û² k ≤ π(-0.62 ∫u² + 0.0182 ∫u'²)`; with the two bounds,
  `-0.62·(9/16) + 0.0182·16 = -0.05755 < 0`.

## Margin and what this does not do

The proof is a Jensen bound (mean `τ²` of `û²` is `∫u'²/∫u² ≤ 28.4`, where `k` is still negative: `k(5.3) ≈ -0.17`), so it
has little slack (`-0.0575` against the true `≈ -0.15` for this bump). It proves **only `NegExists`**, the non-circular half of
`ghost_approx` (`ghost_iff`: `GhostApprox ↔ ¬NoNegPlane ∨ (NegExists ∧ PFq)`); the circular half `PFq = WidenCore` is untouched.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory Real
open RH.Thesis RH.ConnectWeil

namespace RH.GhostDigamma

/-! ## Part 1: the smooth transition has derivative in `[0, 2]` -/

/-- `2 + d² ≤ eᵈ + e⁻ᵈ`. -/
lemma two_add_sq_le_exp_add_exp (d : ℝ) : 2 + d ^ 2 ≤ Real.exp d + Real.exp (-d) := by
  have key : ∀ t : ℝ, t ^ 2 ≤ Real.sinh t ^ 2 := by
    intro t
    rcases le_total 0 t with ht | ht
    · exact pow_le_pow_left₀ ht (Real.self_le_sinh_iff.mpr ht) 2
    · have h := Real.self_le_sinh_iff.mpr (neg_nonneg.mpr ht)
      rw [Real.sinh_neg] at h
      nlinarith
  have h2 : Real.exp d + Real.exp (-d) - 2 = 4 * Real.sinh (d / 2) ^ 2 := by
    rw [Real.sinh_eq]
    have e1 : Real.exp d = Real.exp (d / 2) * Real.exp (d / 2) := by
      rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp (-d) = Real.exp (-(d / 2)) * Real.exp (-(d / 2)) := by
      rw [← Real.exp_add]; ring_nf
    have e3 : Real.exp (d / 2) * Real.exp (-(d / 2)) = 1 := by
      rw [← Real.exp_add]; simp
    rw [e1, e2]
    nlinarith [e3]
  have := key (d / 2)
  nlinarith

/-- `expNegInvGlue' x = x⁻² · expNegInvGlue x` (Mathlib's `hasDerivAt_polynomial_eval_inv_mul` at `p = 1`). -/
lemma expNegInvGlue_hasDerivAt (x : ℝ) :
    HasDerivAt expNegInvGlue ((x⁻¹) ^ 2 * expNegInvGlue x) x := by
  have := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 x
  simpa using this

/-- For `x > 0`, `expNegInvGlue x = exp (-1/x)`. -/
lemma expNegInvGlue_of_pos {x : ℝ} (hx : 0 < x) : expNegInvGlue x = Real.exp (-x⁻¹) := by
  simp [expNegInvGlue, hx.not_ge]

/-- Explicit derivative of `Real.smoothTransition`. -/
lemma smoothTransition_hasDerivAt (x : ℝ) :
    HasDerivAt Real.smoothTransition
      (((x⁻¹) ^ 2 * expNegInvGlue x * expNegInvGlue (1 - x)
        + expNegInvGlue x * (((1 - x)⁻¹) ^ 2 * expNegInvGlue (1 - x)))
        / (expNegInvGlue x + expNegInvGlue (1 - x)) ^ 2) x := by
  have h1 := expNegInvGlue_hasDerivAt x
  have h2 : HasDerivAt (fun y : ℝ => expNegInvGlue (1 - y))
      (-(((1 - x)⁻¹) ^ 2 * expNegInvGlue (1 - x))) x := by
    have := (expNegInvGlue_hasDerivAt (1 - x)).comp x ((hasDerivAt_id x).const_sub 1)
    have e : (1 - x)⁻¹ ^ 2 * expNegInvGlue (1 - x) * -1 = -((1 - x)⁻¹ ^ 2 * expNegInvGlue (1 - x)) := by ring
    rw [e] at this
    exact this
  have h3 := h1.div (h1.add h2) (Real.smoothTransition.pos_denom x).ne'
  have e : Real.smoothTransition = expNegInvGlue / (expNegInvGlue + fun y => expNegInvGlue (1 - y)) := rfl
  rw [e]
  refine h3.congr_deriv ?_
  simp only [Pi.add_apply]
  ring

/-- **`S' ≤ 2`** for Mathlib's smooth transition `S`. With `u = x(1-x)`, `S' ≤ 1/(1-2u) ≤ 2`
(via `cosh d ≥ 1 + d²/2`). -/
lemma deriv_smoothTransition_le_two_vendored (x : ℝ) : deriv Real.smoothTransition x ≤ 2 := by
  rw [(smoothTransition_hasDerivAt x).deriv]
  rcases lt_or_ge 0 x with h0 | h0
  · rcases lt_or_ge x 1 with h1 | h1
    · have h1' : 0 < 1 - x := by linarith
      rw [expNegInvGlue_of_pos h0, expNegInvGlue_of_pos h1']
      set p := x⁻¹ with hp
      set q := (1 - x)⁻¹ with hq
      have hp0 : 0 < p := inv_pos.mpr h0
      have hq0 : 0 < q := inv_pos.mpr h1'
      have hpq : p * q = p + q := by
        rw [hp, hq]; field_simp; ring
      have hs : 4 ≤ p + q := by nlinarith [sq_nonneg (p - q)]
      set a := Real.exp (-p) with ha
      set b := Real.exp (-q) with hb
      have ha0 : 0 < a := Real.exp_pos _
      have hb0 : 0 < b := Real.exp_pos _
      have hab : a * b > 0 := mul_pos ha0 hb0
      have hd := two_add_sq_le_exp_add_exp (q - p)
      have e1 : a * Real.exp (-(q - p)) = b := by
        rw [ha, hb, ← Real.exp_add]; ring_nf
      have e2 : b * Real.exp (q - p) = a := by
        rw [ha, hb, ← Real.exp_add]; ring_nf
      have hsum : a ^ 2 + b ^ 2 ≥ a * b * (2 + (q - p) ^ 2) := by
        have : a ^ 2 + b ^ 2 = a * b * (Real.exp (q - p) + Real.exp (-(q - p))) := by
          have : a * b * (Real.exp (q - p) + Real.exp (-(q - p)))
              = a * (b * Real.exp (q - p)) + b * (a * Real.exp (-(q - p))) := by ring
          rw [this, e1, e2]; ring
        rw [this]
        exact mul_le_mul_of_nonneg_left hd hab.le
      rw [div_le_iff₀ (by positivity)]
      have hpq2 : p ^ 2 + q ^ 2 ≤ 8 + 2 * (q - p) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hpq2 hab.le]
    · have : expNegInvGlue (1 - x) = 0 := expNegInvGlue.zero_of_nonpos (by linarith)
      rw [this]; simp
  · rw [expNegInvGlue.zero_of_nonpos h0]; simp

/-- `S' ≥ 0` (monotonicity of `S`). -/
lemma deriv_smoothTransition_nonneg (x : ℝ) : 0 ≤ deriv Real.smoothTransition x :=
  Real.smoothTransition.monotone.deriv_nonneg

/-- `S(1/2) = 1/2`. -/
lemma smoothTransition_half : Real.smoothTransition (1 / 2) = 1 / 2 := by
  have h : 0 < expNegInvGlue (1 / 2 : ℝ) := expNegInvGlue.pos_of_pos (by norm_num)
  unfold Real.smoothTransition
  have : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [this]
  field_simp
  norm_num

/-! ## Part 2: the bump window `u(w) = S(4(1/2 - w)) S(4(1/2 + w))` -/




/-- The bump is `C^∞`. -/
lemma bump_contDiff : ContDiff ℝ (⊤ : ℕ∞) bump := by
  unfold bump
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

/-- The bump is even. -/
lemma bump_even (w : ℝ) : bump (-w) = bump w := by
  unfold bump
  have h1 : (1 / 2 - -w : ℝ) = 1 / 2 + w := by ring
  have h2 : (1 / 2 + -w : ℝ) = 1 / 2 - w := by ring
  rw [h1, h2, mul_comm]

/-- The bump is nonnegative. -/
lemma bump_nonneg (w : ℝ) : 0 ≤ bump w :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

/-- The bump is at most `1`. -/
lemma bump_le_one (w : ℝ) : bump w ≤ 1 := by
  unfold bump
  exact mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

/-- The bump vanishes for `|w| > 1/2`. -/
lemma bump_eq_zero {w : ℝ} (h : 1 / 2 < |w|) : bump w = 0 := by
  unfold bump
  rcases le_total 0 w with hw | hw
  · rw [abs_of_nonneg hw] at h
    rw [Real.smoothTransition.zero_of_nonpos (by linarith : 4 * (1 / 2 - w) ≤ 0), zero_mul]
  · rw [abs_of_nonpos hw] at h
    rw [Real.smoothTransition.zero_of_nonpos (by linarith : 4 * (1 / 2 + w) ≤ 0), mul_zero]

/-- On `w ≥ 0` the second factor is `1`. -/
lemma bump_eq_of_nonneg {w : ℝ} (hw : 0 ≤ w) :
    bump w = Real.smoothTransition (4 * (1 / 2 - w)) := by
  unfold bump
  rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 4 * (1 / 2 + w)), mul_one]

/-- The bump is `1` on `[-1/4, 1/4]`. -/
lemma bump_eq_one {w : ℝ} (h : |w| ≤ 1 / 4) : bump w = 1 := by
  have key : ∀ v : ℝ, 0 ≤ v → v ≤ 1 / 4 → bump v = 1 := by
    intro v hv0 hv1
    rw [bump_eq_of_nonneg hv0]
    exact Real.smoothTransition.one_of_one_le (by linarith)
  rcases le_total 0 w with hw | hw
  · exact key w hw (by rwa [abs_of_nonneg hw] at h)
  · rw [← bump_even]; exact key (-w) (by linarith) (by rw [abs_of_nonpos hw] at h; exact h)

/-- The bump is `≥ 1/2` on `[-3/8, 3/8]` (monotonicity of `S` and `S(1/2) = 1/2`). -/
lemma bump_ge_half {w : ℝ} (h : |w| ≤ 3 / 8) : 1 / 2 ≤ bump w := by
  have key : ∀ v : ℝ, 0 ≤ v → v ≤ 3 / 8 → 1 / 2 ≤ bump v := by
    intro v hv0 hv1
    rw [bump_eq_of_nonneg hv0]
    have := Real.smoothTransition.monotone (show (1 / 2 : ℝ) ≤ 4 * (1 / 2 - v) by linarith)
    rwa [smoothTransition_half] at this
  rcases le_total 0 w with hw | hw
  · exact key w hw (by rwa [abs_of_nonneg hw] at h)
  · rw [← bump_even]; exact key (-w) (by linarith) (by rw [abs_of_nonpos hw] at h; exact h)

/-- The bump is a window at every level `y ≥ 3` (support `[-1/2, 1/2] ⊆ [-(log y)/2, (log y)/2]`). -/
lemma isWindow_bump {y : ℝ} (hy : 3 ≤ y) : IsWindow y bump where
  smooth := bump_contDiff
  even := bump_even
  support := fun w hw => by
    apply bump_eq_zero
    have h1 : (1 : ℝ) < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have := Real.exp_one_lt_d9
      linarith
    have h2 : Real.log 3 ≤ Real.log y := Real.log_le_log (by norm_num) hy
    linarith

/-! ## Part 3: integral bounds for the bump -/

/-- The bump is continuous. -/
lemma bump_continuous : Continuous bump := bump_contDiff.continuous

/-- The bump has compact support. -/
lemma bump_hasCompactSupport : HasCompactSupport bump :=
  RH.Thesis.CC.window_hasCompactSupport (isWindow_bump (le_refl 3))

/-- `u²` is integrable. -/
lemma integrable_bump_sq : Integrable (fun w => bump w ^ 2) := by
  have hc : Continuous (fun w => bump w ^ 2) := bump_continuous.pow 2
  have hs : HasCompactSupport (fun w => bump w ^ 2) := by
    have := bump_hasCompactSupport.comp_left (g := fun x : ℝ => x ^ 2) (by simp)
    exact this
  exact hc.integrable_of_hasCompactSupport hs

/-- **`∫ u² ≥ 9/16`**: `u² ≥ 1` on `[-1/4, 1/4]`, `u² ≥ 1/4` on `[-3/8, 3/8]`. -/
lemma nine_sixteenths_le_integral_bump_sq_vendored : (9 / 16 : ℝ) ≤ ∫ w, bump w ^ 2 := by
  set A : Set ℝ := Set.Icc (-3 / 8) (3 / 8) with hA
  set B : Set ℝ := Set.Icc (-1 / 4) (1 / 4) with hB
  have hAm : MeasurableSet A := measurableSet_Icc
  have hBm : MeasurableSet B := measurableSet_Icc
  have hiA : Integrable (A.indicator (fun _ => (1 / 4 : ℝ))) := by
    rw [integrable_indicator_iff hAm]
    exact integrableOn_const (by simp [hA, Real.volume_Icc])
  have hiB : Integrable (B.indicator (fun _ => (3 / 4 : ℝ))) := by
    rw [integrable_indicator_iff hBm]
    exact integrableOn_const (by simp [hB, Real.volume_Icc])
  have hvA : volume.real A = 3 / 4 := by
    rw [hA, Measure.real, Real.volume_Icc]; norm_num
  have hvB : volume.real B = 1 / 2 := by
    rw [hB, Measure.real, Real.volume_Icc]; norm_num
  have hf : ∫ w, (A.indicator (fun _ => (1 / 4 : ℝ)) w + B.indicator (fun _ => (3 / 4 : ℝ)) w) = 9 / 16 := by
    rw [integral_add hiA hiB, integral_indicator_const _ hAm, integral_indicator_const _ hBm, hvA, hvB]
    norm_num
  rw [← hf]
  refine integral_mono (hiA.add hiB) integrable_bump_sq (fun w => ?_)
  by_cases hwB : w ∈ B
  · have hw : |w| ≤ 1 / 4 := by
      rw [abs_le]; exact ⟨by linarith [hwB.1], hwB.2⟩
    have hwA : w ∈ A := ⟨by linarith [hwB.1], by linarith [hwB.2]⟩
    rw [Set.indicator_of_mem hwA, Set.indicator_of_mem hwB, bump_eq_one hw]
    norm_num
  · rw [Set.indicator_of_notMem hwB, add_zero]
    by_cases hwA : w ∈ A
    · have hw : |w| ≤ 3 / 8 := by
        rw [abs_le]; exact ⟨by linarith [hwA.1], hwA.2⟩
      rw [Set.indicator_of_mem hwA]
      have := bump_ge_half hw
      nlinarith
    · rw [Set.indicator_of_notMem hwA]
      positivity

/-- `S` is differentiable. -/
lemma smoothTransition_differentiable : Differentiable ℝ Real.smoothTransition :=
  (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero

/-- `u'` is `C^∞`. -/
lemma bump_deriv_contDiff : ContDiff ℝ (⊤ : ℕ∞) (deriv bump) :=
  RH.Thesis.CC.deriv_contDiff bump_contDiff

/-- Derivative of the bump for `w > 0`: `u' = -4 S'(4(1/2 - w))`. -/
lemma bump_hasDerivAt_pos {w : ℝ} (hw : 0 < w) :
    HasDerivAt bump (-4 * deriv Real.smoothTransition (4 * (1 / 2 - w))) w := by
  have h1 : HasDerivAt (fun y : ℝ => Real.smoothTransition (4 * (1 / 2 - y)))
      (deriv Real.smoothTransition (4 * (1 / 2 - w)) * (4 * (-1))) w := by
    have hS : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (4 * (1 / 2 - w)))
        (4 * (1 / 2 - w)) := (smoothTransition_differentiable _).hasDerivAt
    have hin : HasDerivAt (fun y : ℝ => 4 * (1 / 2 - y)) (4 * (-1)) w :=
      ((hasDerivAt_id w).const_sub (1 / 2)).const_mul 4
    exact hS.comp w hin
  have h2 : bump =ᶠ[nhds w] (fun y : ℝ => Real.smoothTransition (4 * (1 / 2 - y))) := by
    filter_upwards [eventually_gt_nhds hw] with y hy
    exact bump_eq_of_nonneg hy.le
  exact (h1.congr_of_eventuallyEq h2).congr_deriv (by ring)

/-- `u'(w) = -4 S'(4(1/2 - w))` for `w > 0`. -/
lemma bump_deriv_pos {w : ℝ} (hw : 0 < w) :
    deriv bump w = -4 * deriv Real.smoothTransition (4 * (1 / 2 - w)) :=
  (bump_hasDerivAt_pos hw).deriv

/-- `u' ≤ 0` on `w > 0`. -/
lemma bump_deriv_le_zero {w : ℝ} (hw : 0 < w) : deriv bump w ≤ 0 := by
  rw [bump_deriv_pos hw]
  nlinarith [deriv_smoothTransition_nonneg (4 * (1 / 2 - w))]

/-- `u' ≥ -8` on `w > 0` (from `S' ≤ 2`). -/
lemma bump_deriv_ge {w : ℝ} (hw : 0 < w) : -8 ≤ deriv bump w := by
  rw [bump_deriv_pos hw]
  nlinarith [deriv_smoothTransition_le_two_vendored (4 * (1 / 2 - w))]

/-- `u'` is odd. -/
lemma bump_deriv_odd (w : ℝ) : deriv bump (-w) = - deriv bump w := by
  have h : (fun y => bump (-y)) = bump := funext bump_even
  have := deriv_comp_neg (f := bump) (x := w)
  rw [h] at this
  linarith

/-- `u' = 0` for `|w| > 1/2`. -/
lemma bump_deriv_eq_zero {w : ℝ} (h : 1 / 2 < |w|) : deriv bump w = 0 := by
  have : bump =ᶠ[nhds w] (fun _ => (0 : ℝ)) := by
    have hopen : IsOpen {y : ℝ | 1 / 2 < |y|} := isOpen_lt continuous_const continuous_abs
    filter_upwards [hopen.mem_nhds h] with y hy
    exact bump_eq_zero hy
  rw [this.deriv_eq]; simp

/-- `u'` has compact support. -/
lemma bump_deriv_hasCompactSupport : HasCompactSupport (deriv bump) :=
  bump_hasCompactSupport.deriv

/-- `u'` is integrable. -/
lemma integrable_bump_deriv : Integrable (deriv bump) :=
  bump_deriv_contDiff.continuous.integrable_of_hasCompactSupport bump_deriv_hasCompactSupport

/-- `(u')²` is integrable. -/
lemma integrable_bump_deriv_sq : Integrable (fun w => deriv bump w ^ 2) := by
  have hc : Continuous (fun w => deriv bump w ^ 2) := bump_deriv_contDiff.continuous.pow 2
  have hs : HasCompactSupport (fun w => deriv bump w ^ 2) :=
    bump_deriv_hasCompactSupport.comp_left (g := fun x : ℝ => x ^ 2) (by simp)
  exact hc.integrable_of_hasCompactSupport hs

/-- `u(0) = 1`. -/
lemma bump_zero : bump 0 = 1 := bump_eq_one (by simp)

/-- `∫_{(0,∞)} u' = -1`. -/
lemma integral_Ioi_bump_deriv : ∫ w in Set.Ioi (0 : ℝ), deriv bump w = -1 := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (f := bump) (f' := deriv bump) (a := 0) (m := 0)
    bump_continuous.continuousWithinAt
    (fun x _ => (bump_contDiff.differentiable (by simp) x).hasDerivAt)
    integrable_bump_deriv.integrableOn
    (by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
      exact (bump_eq_zero (by rw [abs_of_pos (by linarith)]; linarith)).symm)
  rw [h, bump_zero]; norm_num

/-- **`∫ (u')² ≤ 16`.** On `w > 0`: `-8 ≤ u' ≤ 0`, so `(u')² ≤ -8u'`; `∫_{(0,∞)} -8u' = 8`; evenness doubles. -/
lemma integral_bump_deriv_sq_le_vendored : ∫ w, deriv bump w ^ 2 ≤ 16 := by
  have h1 : ∫ w, deriv bump w ^ 2 = 2 * ∫ w in Set.Ioi (0 : ℝ), deriv bump w ^ 2 := by
    have := integral_comp_abs (f := fun x => deriv bump x ^ 2)
    rw [← this]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only
    rcases le_total 0 w with hw | hw
    · rw [abs_of_nonneg hw]
    · rw [abs_of_nonpos hw, bump_deriv_odd]; ring
  have h2 : ∫ w in Set.Ioi (0 : ℝ), deriv bump w ^ 2 ≤ ∫ w in Set.Ioi (0 : ℝ), (-8) * deriv bump w := by
    refine setIntegral_mono_on integrable_bump_deriv_sq.integrableOn
      (integrable_bump_deriv.integrableOn.const_mul _) measurableSet_Ioi (fun w hw => ?_)
    have hw' : 0 < w := hw
    nlinarith [bump_deriv_le_zero hw', bump_deriv_ge hw']
  rw [integral_const_mul, integral_Ioi_bump_deriv] at h2
  rw [h1]; linarith

/-! ## Part 4: Plancherel for the derivative: `∫₀^∞ τ² ĝ² = π ∫ g'²` -/

open scoped FourierTransform

/-- The second Plancherel moment: `τ ĝ(τ)` is (up to normalisation) the Fourier transform of `g'`. -/
lemma moment2_window_vendored {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    Integrable (fun τ => τ ^ 2 * cosTransform g τ ^ 2) ∧
    ∫ τ in Set.Ioi (0 : ℝ), τ ^ 2 * cosTransform g τ ^ 2 = π * ∫ w, deriv g w ^ 2 := by
  have hcs : HasCompactSupport (fun w => (g w : ℂ)) :=
    (RH.Thesis.CC.window_hasCompactSupport hg).comp_left Complex.ofReal_zero
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun w => (g w : ℂ)) := Complex.ofRealCLM.contDiff.comp hg.smooth
  set f : ℝ → ℂ := fun w => (g w : ℂ) with hf
  have hfd : deriv f = fun w => ((deriv g w : ℝ) : ℂ) := by
    funext w
    exact ((hg.smooth.differentiable (by simp) w).hasDerivAt.ofReal_comp).deriv
  have hcs' : HasCompactSupport (deriv f) := hcs.deriv
  have hsm' : ContDiff ℝ (⊤ : ℕ∞) (deriv f) := (contDiff_infty_iff_deriv.mp hsm).2
  let S' : SchwartzMap ℝ ℂ := hcs'.toSchwartzMap hsm'
  have hS' : ⇑S' = deriv f := rfl
  have hfint : Integrable f := hsm.continuous.integrable_of_hasCompactSupport hcs
  have hFd := Real.fourier_deriv hfint (hsm.differentiable (by simp)) (by rw [← hS']; exact S'.integrable)
  have hnorm : ∀ ξ : ℝ, ‖(𝓕 S' : SchwartzMap ℝ ℂ) ξ‖ ^ 2 =
      (fun τ : ℝ => τ ^ 2 * cosTransform g τ ^ 2) (2 * π * ξ) := by
    intro ξ
    rw [SchwartzMap.fourier_coe, hS', hFd]
    simp only
    rw [RH.Thesis.CC.fourier_window hg ξ, norm_smul]
    have : ‖(2 * (π : ℂ) * Complex.I * (ξ : ℂ))‖ = 2 * π * |ξ| := by
      rw [norm_mul, norm_mul, norm_mul]
      simp [abs_of_pos Real.pi_pos]
    rw [this, Complex.norm_real, Real.norm_eq_abs]
    have h2 : (2 * π * |ξ|) ^ 2 = (2 * π * ξ) ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs]; ring
    rw [mul_pow, h2, sq_abs]
  have hF : Integrable (fun ξ => ‖(𝓕 S' : SchwartzMap ℝ ℂ) ξ‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (𝓕 S' : SchwartzMap ℝ ℂ).continuous.aestronglyMeasurable).mp
      ((𝓕 S' : SchwartzMap ℝ ℂ).memLp 2)
  have hP := SchwartzMap.integral_norm_sq_fourier S'
  have hR : (fun w : ℝ => ‖S' w‖ ^ 2) = fun w => deriv g w ^ 2 := by
    funext w
    rw [show S' w = ((deriv g w : ℝ) : ℂ) from by rw [congrFun hS' w, hfd], Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hLfun : (fun ξ => ‖(𝓕 S' : SchwartzMap ℝ ℂ) ξ‖ ^ 2) =
      fun ξ => (fun τ : ℝ => τ ^ 2 * cosTransform g τ ^ 2) (2 * π * ξ) := funext hnorm
  rw [hLfun, hR] at hP
  rw [hLfun] at hF
  have hπ : (0 : ℝ) < 2 * π := by positivity
  have hint : Integrable (fun τ : ℝ => τ ^ 2 * cosTransform g τ ^ 2) := by
    have h2 := hF.comp_mul_left' (R := (2 * π)⁻¹) (by positivity)
    refine h2.congr (Filter.Eventually.of_forall fun τ => ?_)
    simp only
    congr 2 <;> field_simp
  refine ⟨hint, ?_⟩
  rw [Measure.integral_comp_mul_left (fun τ => τ ^ 2 * cosTransform g τ ^ 2) (2 * π)] at hP
  have h2 : ∫ τ, τ ^ 2 * cosTransform g τ ^ 2 =
      2 * ∫ τ in Set.Ioi (0 : ℝ), τ ^ 2 * cosTransform g τ ^ 2 := by
    rw [← integral_comp_abs]
    refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
    simp only [RH.Thesis.CC.cosTransform_abs, sq_abs]
  rw [h2, smul_eq_mul, abs_of_pos (inv_pos.mpr hπ)] at hP
  field_simp at hP
  linarith [hP, Real.pi_pos]

/-! ## Part 5: an upper bound `k(τ) ≤ α + β τ²` from the sealed series `k(τ) = k(0) + Σ termK` -/

section Kernel
open RH.Thesis.CC

/-- Concavity of `s ↦ 1/a - a/(a² + s)`: the `n`-th Lorentzian term lies below its tangent line at `s₀`
(`s = (τ/2)²`). -/
lemma termK_le_tangent (n : ℕ) (τ s₀ : ℝ) (hs₀ : 0 < s₀) :
    termK n τ ≤ s₀ / (((n : ℝ) + 1 / 4) * (((n : ℝ) + 1 / 4) ^ 2 + s₀))
      + ((n : ℝ) + 1 / 4) / (((n : ℝ) + 1 / 4) ^ 2 + s₀) ^ 2 * ((τ / 2) ^ 2 - s₀) := by
  unfold termK
  have ha : 0 < (n : ℝ) + 1 / 4 := by positivity
  set a : ℝ := (n : ℝ) + 1 / 4 with hadef
  set s : ℝ := (τ / 2) ^ 2 with hs
  have hs0 : 0 ≤ s := sq_nonneg _
  have h1 : 0 < a ^ 2 + s := by positivity
  have h2 : 0 < a ^ 2 + s₀ := by positivity
  have key : s₀ / (a * (a ^ 2 + s₀)) + a / (a ^ 2 + s₀) ^ 2 * (s - s₀) - (1 / a - a / (a ^ 2 + s))
      = a * (s - s₀) ^ 2 / ((a ^ 2 + s) * (a ^ 2 + s₀) ^ 2) := by
    field_simp
    ring
  have : 0 ≤ a * (s - s₀) ^ 2 / ((a ^ 2 + s) * (a ^ 2 + s₀) ^ 2) := by positivity
  linarith

/-- Telescoping majorant of the `j`-th term (`j ≥ 1`):
`termK j τ ≤ (τ²/8)(T_j - T_{j+1})` with `T_j = 1/((j-3/4)(j+1/4))`. -/
lemma termK_le_tail (j : ℕ) (hj : 1 ≤ j) (τ : ℝ) :
    termK j τ ≤ τ ^ 2 / 8 * (1 / (((j : ℝ) - 3 / 4) * ((j : ℝ) + 1 / 4))
      - 1 / ((((j + 1 : ℕ) : ℝ) - 3 / 4) * (((j + 1 : ℕ) : ℝ) + 1 / 4))) := by
  unfold termK
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  push_cast
  set a : ℝ := (j : ℝ) + 1 / 4 with hadef
  have ha : 1 < a := by rw [hadef]; linarith
  have hs0 : 0 ≤ (τ / 2) ^ 2 := sq_nonneg _
  have e1 : (j : ℝ) - 3 / 4 = a - 1 := by rw [hadef]; ring
  have e2 : (j : ℝ) + 1 + 1 / 4 = a + 1 := by rw [hadef]; ring
  have e3 : (j : ℝ) + 1 - 3 / 4 = a := by rw [hadef]; ring
  rw [e1, e2, e3]
  have h1 : 0 < a - 1 := by linarith
  have h0 : 0 < a := by linarith
  have h2 : 0 < a + 1 := by linarith
  have h3 : 0 < a ^ 2 + (τ / 2) ^ 2 := by positivity
  have hdiff : 1 / ((a - 1) * a) - 1 / (a * (a + 1)) = 2 / ((a - 1) * a * (a + 1)) := by
    field_simp; ring
  rw [hdiff]
  have lhs : 1 / a - a / (a ^ 2 + (τ / 2) ^ 2) = (τ / 2) ^ 2 / (a * (a ^ 2 + (τ / 2) ^ 2)) := by
    field_simp; ring
  rw [lhs]
  rw [div_le_iff₀ (by positivity)]
  have : τ ^ 2 / 8 * (2 / ((a - 1) * a * (a + 1))) * (a * (a ^ 2 + (τ / 2) ^ 2))
      = (τ / 2) ^ 2 * ((a ^ 2 + (τ / 2) ^ 2) / ((a - 1) * (a + 1))) := by
    field_simp; ring
  rw [this]
  have hge : 1 ≤ (a ^ 2 + (τ / 2) ^ 2) / ((a - 1) * (a + 1)) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hge hs0]

/-- The tail `Σ_{i} termK (i+N) τ ≤ (τ²/8) / ((N-3/4)(N+1/4))`. -/
lemma tsum_termK_tail_le (τ : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    ∑' i : ℕ, termK (i + N) τ ≤ τ ^ 2 / 8 * (1 / (((N : ℝ) - 3 / 4) * ((N : ℝ) + 1 / 4))) := by
  set T : ℕ → ℝ := fun j => 1 / (((j : ℝ) - 3 / 4) * ((j : ℝ) + 1 / 4)) with hT
  have hTnn : ∀ j : ℕ, 1 ≤ j → 0 ≤ T j := by
    intro j hj
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    simp only [hT]
    apply div_nonneg zero_le_one
    apply mul_nonneg <;> linarith
  have hpart : ∀ M : ℕ, ∑ i ∈ Finset.range M, termK (i + N) τ ≤ τ ^ 2 / 8 * (T N - T (N + M)) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, show M + N = N + M by omega]
      have h := termK_le_tail (N + M) (by omega) τ
      have e : N + (M + 1) = N + M + 1 := by omega
      simp only [hT] at ih ⊢
      rw [e]
      linarith
  refine Real.tsum_le_of_sum_range_le (fun i => RH.Thesis.CC.termK_nonneg _ _) (fun M => ?_)
  have := hpart M
  have h2 := hTnn (N + M) (by omega)
  have h3 : 0 ≤ τ ^ 2 / 8 := by positivity
  nlinarith [mul_nonneg h3 h2]

/-- **Series bound for `k`:** head tangent lines, tail telescoped. -/
lemma archKernel_le_aux (τ : ℝ) (N : ℕ) (hN : 1 ≤ N) (s₀ : ℝ) (hs₀ : 0 < s₀) :
    archKernel τ ≤ archKernel 0
      + ∑ n ∈ Finset.range N,
          (s₀ / (((n : ℝ) + 1 / 4) * (((n : ℝ) + 1 / 4) ^ 2 + s₀))
            + ((n : ℝ) + 1 / 4) / (((n : ℝ) + 1 / 4) ^ 2 + s₀) ^ 2 * ((τ / 2) ^ 2 - s₀))
      + τ ^ 2 / 8 * (1 / (((N : ℝ) - 3 / 4) * ((N : ℝ) + 1 / 4))) := by
  have hS := RH.Thesis.CC.hasSum_termK τ
  have hsum : ∑ n ∈ Finset.range N, termK n τ + ∑' i : ℕ, termK (i + N) τ
      = archKernel τ - archKernel 0 := by
    rw [← hS.tsum_eq]; exact hS.summable.sum_add_tsum_nat_add N
  have h1 : ∑ n ∈ Finset.range N, termK n τ ≤ ∑ n ∈ Finset.range N,
      (s₀ / (((n : ℝ) + 1 / 4) * (((n : ℝ) + 1 / 4) ^ 2 + s₀))
        + ((n : ℝ) + 1 / 4) / (((n : ℝ) + 1 / 4) ^ 2 + s₀) ^ 2 * ((τ / 2) ^ 2 - s₀)) :=
    Finset.sum_le_sum (fun n _ => termK_le_tangent n τ s₀ hs₀)
  have h2 := tsum_termK_tail_le τ N hN
  linarith

/-- `log π > 1.13` (from `e < 2.7182818286`, `exp x < 1/(1-x)`, `π > 3.14`). -/
lemma log_pi_gt : (1.13 : ℝ) < Real.log Real.pi := by
  rw [Real.lt_log_iff_exp_lt Real.pi_pos]
  have h1 := Real.exp_one_lt_d9
  have h2 := Real.exp_bound_div_one_sub_of_interval' (x := 0.13) (by norm_num) (by norm_num)
  have h3 : Real.exp 1.13 = Real.exp 1 * Real.exp 0.13 := by
    rw [← Real.exp_add]; norm_num
  have h4 := Real.pi_gt_d2
  rw [h3]
  have : Real.exp 1 * Real.exp 0.13 < 2.7182818286 * (1 / (1 - 0.13)) := by
    apply mul_lt_mul'' h1 h2 (Real.exp_pos _).le (Real.exp_pos _).le
  have h5 : (2.7182818286 : ℝ) * (1 / (1 - 0.13)) < 3.14 := by norm_num
  linarith

/-- `log 32 < 5 · 0.6931471808`. -/
lemma log_32_lt : Real.log 32 < 5 * 0.6931471808 := by
  have : Real.log 32 = 5 * Real.log 2 := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]; norm_num
  rw [this]
  have := Real.log_two_lt_d9
  linarith

/-- Every term `1/(n+1) - 1/(n+1/4)` of the series for `k(0)` is nonpositive. -/
lemma t0_nonpos (n : ℕ) : t0 n ≤ 0 := by
  unfold t0
  have : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1 / 4) := by
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  linarith

/-- **`k(0) ≤ -5.3175`** (true value `-5.3722`): `k(0) = Σ t0 - log π - γ` with the (nonpositive) series
cut at 31 terms, `γ > H₃₁ - log 32` (Mathlib), `log π > 1.13`, `log 2 < 0.6931471808`. -/
lemma archKernel_zero_le_vendored : archKernel 0 ≤ -5.3175 := by
  have hS := hasSum_t0
  have h1 : ∑ n ∈ Finset.range 31, (-t0 n)
      ≤ -(archKernel 0 + Real.log Real.pi + Real.eulerMascheroniConstant) :=
    sum_le_hasSum (Finset.range 31) (fun n _ => by linarith [t0_nonpos n]) hS.neg
  have h2 := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 31
  have h3 := log_pi_gt
  have h4 := log_32_lt
  unfold Real.eulerMascheroniSeq at h2
  have hH : ((harmonic 31 : ℚ) : ℝ) = (∑ n ∈ Finset.range 31, ((n : ℝ) + 1)⁻¹) := by
    simp [harmonic]
  have hsum : ∑ n ∈ Finset.range 31, (-t0 n)
      = ∑ n ∈ Finset.range 31, ((n : ℝ) + 1 / 4)⁻¹ - ∑ n ∈ Finset.range 31, ((n : ℝ) + 1)⁻¹ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    unfold t0; simp
  have hnum : ∑ n ∈ Finset.range 31, ((n : ℝ) + 1 / 4)⁻¹ > 7.6533 := by
    simp [Finset.sum_range_succ]
    norm_num
  rw [hH] at h2
  have e : ((31 : ℕ) : ℝ) + 1 = 32 := by norm_num
  rw [e] at h2
  linarith

/-- **`k(τ) ≤ -0.62 + 0.0182 τ²` for all `τ`** (8 tangent terms at `s₀ = 7`, telescoped tail, `k(0) ≤ -5.3175`). -/
lemma archKernel_le_quad_vendored (τ : ℝ) : archKernel τ ≤ -0.62 + 0.0182 * τ ^ 2 := by
  have h := archKernel_le_aux τ 8 (by norm_num) 7 (by norm_num)
  have h0 := archKernel_zero_le_vendored
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  nlinarith [sq_nonneg τ]

end Kernel

/-! ## Part 6: assembly: `Aq x bump < 0` -/










/-- The prime part of `Aq` is nonnegative for a nonnegative window (all terms `Λ(m) m^{-1/2} A_g(log m) ≥ 0`). -/
lemma primeBilin_bump_nonneg (x : ℝ) : 0 ≤ primeBilin x bump bump := by
  unfold primeBilin
  refine Finset.sum_nonneg (fun m _ => ?_)
  refine mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)) ?_
  unfold crossAutocorr
  exact integral_nonneg (fun w => mul_nonneg (bump_nonneg _) (bump_nonneg _))

/-- **The arch part of `Aq` for the bump**: `∫₀^∞ û² k ≤ π (α ∫u² + β ∫u'²)` with `α = -0.62`, `β = 0.0182`. -/
lemma archBilin_bump_le_vendored :
    archBilin bump bump ≤ π * (-0.62 * (∫ w, bump w ^ 2) + 0.0182 * (∫ w, deriv bump w ^ 2)) := by
  have hw : IsWindow 3 bump := isWindow_bump (le_refl 3)
  have hP := RH.Thesis.CC.plancherel_window hw
  obtain ⟨hI2, hM2⟩ := moment2_window_vendored hw
  have hI0 := RH.Thesis.CC.integrable_cosTransform_sq hw
  have hA : IntegrableOn (fun τ => cosTransform bump τ ^ 2 * archKernel τ) (Set.Ioi 0) :=
    archWin_all_vendored 3 bump hw
  have hB : IntegrableOn (fun τ => -0.62 * cosTransform bump τ ^ 2 + 0.0182 * (τ ^ 2 * cosTransform bump τ ^ 2))
      (Set.Ioi 0) :=
    ((hI0.const_mul (-0.62)).add (hI2.const_mul 0.0182)).integrableOn
  rw [archBilin_self]
  calc ∫ τ in Set.Ioi (0 : ℝ), cosTransform bump τ ^ 2 * archKernel τ
      ≤ ∫ τ in Set.Ioi (0 : ℝ),
          (-0.62 * cosTransform bump τ ^ 2 + 0.0182 * (τ ^ 2 * cosTransform bump τ ^ 2)) := by
        refine setIntegral_mono_on hA hB measurableSet_Ioi (fun τ _ => ?_)
        have := mul_le_mul_of_nonneg_left (archKernel_le_quad_vendored τ) (sq_nonneg (cosTransform bump τ))
        nlinarith [this]
    _ = -0.62 * (∫ τ in Set.Ioi (0 : ℝ), cosTransform bump τ ^ 2)
          + 0.0182 * (∫ τ in Set.Ioi (0 : ℝ), τ ^ 2 * cosTransform bump τ ^ 2) := by
        rw [integral_add (hI0.integrableOn.const_mul _) (hI2.integrableOn.const_mul _),
          integral_const_mul, integral_const_mul]
    _ = π * (-0.62 * (∫ w, bump w ^ 2) + 0.0182 * (∫ w, deriv bump w ^ 2)) := by
        rw [hP, hM2]; ring

/-- **`Aq x u ≤ -0.0575` for the bump `u`, at every cut `x`.** -/
theorem Aq_bump_le_vendored (x : ℝ) : Aq x bump ≤ -0.0575 := by
  unfold Aq Bq
  have h1 := archBilin_bump_le_vendored
  have h2 := primeBilin_bump_nonneg x
  have h3 := nine_sixteenths_le_integral_bump_sq_vendored
  have h4 := integral_bump_deriv_sq_le_vendored
  have hπ := Real.pi_pos
  have h5 : (1 / π) * archBilin bump bump ≤ -0.62 * (∫ w, bump w ^ 2) + 0.0182 * (∫ w, deriv bump w ^ 2) := by
    rw [one_div, inv_mul_le_iff₀ hπ]; linarith
  nlinarith

/-- **The ghost's open digamma estimate, closed: a negative vector at every Door 1 level.** For `n ≥ 2`, the bump
window `u(w) = S(4(1/2 - w)) S(4(1/2 + w))` (`S` = Mathlib's `Real.smoothTransition`) is a level-`(n+1)` window with
`Aq n u < 0` (indeed `≤ -0.0575`). Same statement as `RH.Ghost.negExists_level_vendored` in `doors/ghost/Ghost.lean`. -/
theorem negExists_level_vendored {n : ℕ} (hn : 2 ≤ n) : NegExists (n : ℝ) ((n : ℝ) + 1) := by
  refine ⟨bump, isWindow_bump ?_, ?_⟩
  · have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  · linarith [Aq_bump_le_vendored (n : ℝ)]

end RH.GhostDigamma
