import RiemannHypothesis.ArchGrowth
import RiemannHypothesis.BumpSecondDeriv
import RiemannHypothesis.EnvelopeDecomposition

/-!
# PROBE: the bump-wire — uniform-over-[a,b] arch machinery feeding
`marginT_continuousOn_Icc` and ArchGrowth's far tail.

All statements ADDITIVE; existing statements untouched. Built on:
* `BumpDev.mirror_secondDeriv_L1_uniform` (PROVED) — uniform ∫|g_L″| ≤ C on [a,b].
* `TheProof.cosTransform_sq_decay`'s proof shape (double IBP) — re-exposed with
  the EXPLICIT constant `∫|g″|` so the uniform bound wires through.
* `MeasureTheory.continuousOn_of_dominated` / `continuousOn_integral_of_compact_support`.
-/

namespace RiemannHypothesis.BumpWire

open MeasureTheory RiemannHypothesis RiemannHypothesis.Payment
open RiemannHypothesis.BumpDev
open RiemannHypothesis.EnvelopeDecomposition RiemannHypothesis.PaymentEnvelope

/-! ## Phase A (deliverable 1): the explicit-constant cosine-transform decay. -/

/-- **Explicit-constant form** of `TheProof.cosTransform_sq_decay`: the transform
of a window decays like `‖g″‖₁ / τ²`, with the L¹ norm of the second derivative
as the LITERAL constant (two integrations by parts). This is the version whose
constant `mirror_secondDeriv_L1_uniform` bounds uniformly across a band. -/
theorem cosTransform_le_secondDeriv_L1 (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ)
    (hg : IsWindow x g) :
    ∀ τ : ℝ, 1 ≤ τ →
      |cosTransform g τ| ≤ (∫ w, |deriv (deriv g) w|) / τ ^ 2 := by
  have hL : 0 < Real.log x := Real.log_pos hx
  have hgc : Continuous g := hg.smooth.continuous
  have hzero : ∀ w, Real.log x / 2 < |w| → g w = 0 := hg.support
  have hopen : IsOpen {w : ℝ | Real.log x / 2 < |w|} :=
    isOpen_lt continuous_const continuous_abs
  have hzero' : ∀ w, Real.log x / 2 < |w| → deriv g w = 0 := by
    intro w hw
    have hev : g =ᶠ[nhds w] (fun _ => (0 : ℝ)) :=
      Filter.eventually_of_mem (hopen.mem_nhds hw) fun v hv => hzero v hv
    rw [hev.deriv_eq, deriv_const]
  have hzero'' : ∀ w, Real.log x / 2 < |w| → deriv (deriv g) w = 0 := by
    intro w hw
    have hev : deriv g =ᶠ[nhds w] (fun _ => (0 : ℝ)) :=
      Filter.eventually_of_mem (hopen.mem_nhds hw) fun v hv => hzero' v hv
    rw [hev.deriv_eq, deriv_const]
  have hcs : ∀ f : ℝ → ℝ, (∀ w, Real.log x / 2 < |w| → f w = 0) →
      HasCompactSupport f := by
    intro f hf
    refine HasCompactSupport.intro
      (isCompact_Icc (a := -(Real.log x / 2)) (b := Real.log x / 2))
      fun w hw => hf w ?_
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hw
    rcases hw with h | h
    · have hw0 : w < 0 := by linarith
      rw [abs_of_neg hw0]; linarith
    · have hw0 : 0 < w := by linarith
      rw [abs_of_pos hw0]; exact h
  have hpair := contDiff_infty_iff_deriv.mp hg.smooth
  have hdiff : Differentiable ℝ g := hpair.1
  have hsmooth' := hpair.2
  have hpair' := contDiff_infty_iff_deriv.mp hsmooth'
  have hdiff' : Differentiable ℝ (deriv g) := hpair'.1
  have hsmooth'' := hpair'.2
  have hCint : MeasureTheory.Integrable (fun w => |deriv (deriv g) w|) :=
    (hsmooth''.continuous.integrable_of_hasCompactSupport
      (hcs _ hzero'')).abs
  have htend : ∀ f v : ℝ → ℝ, (∀ w, Real.log x / 2 < |w| → f w = 0) →
      Filter.Tendsto (f * v) Filter.atBot (nhds 0) ∧
      Filter.Tendsto (f * v) Filter.atTop (nhds 0) := by
    intro f v hf
    constructor
    · refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [Filter.eventually_le_atBot (-(Real.log x / 2 + 1))] with w hw
      have h0 : f w = 0 := hf w (by rw [abs_of_neg (by linarith)]; linarith)
      simp [h0]
    · refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [Filter.eventually_ge_atTop (Real.log x / 2 + 1)] with w hw
      have h0 : f w = 0 := hf w (by rw [abs_of_pos (by linarith)]; linarith)
      simp [h0]
  intro τ hτ
  have hτ0 : (0 : ℝ) < τ := lt_of_lt_of_le one_pos hτ
  have hτne : τ ≠ 0 := ne_of_gt hτ0
  have hccos : Continuous fun w : ℝ => Real.cos (τ * w) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hcsin : Continuous fun w : ℝ => Real.sin (τ * w) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hinner : ∀ w : ℝ, HasDerivAt (fun w : ℝ => τ * w) τ w := by
    intro w; simpa using (hasDerivAt_id w).const_mul τ
  have hv1 : ∀ w : ℝ, HasDerivAt (fun w => Real.sin (τ * w) / τ)
      (Real.cos (τ * w)) w := by
    intro w
    have hsin : HasDerivAt (fun w : ℝ => Real.sin (τ * w))
        (Real.cos (τ * w) * τ) w := (Real.hasDerivAt_sin (τ * w)).comp w (hinner w)
    have h := hsin.div_const τ
    convert h using 1
    field_simp
  have hint1 : MeasureTheory.Integrable
      (g * fun w => Real.cos (τ * w)) :=
    (hgc.mul hccos).integrable_of_hasCompactSupport ((hcs g hzero).mul_right)
  have hint1' : MeasureTheory.Integrable
      (deriv g * fun w => Real.sin (τ * w) / τ) :=
    ((hsmooth'.continuous).mul (hcsin.div_const τ)).integrable_of_hasCompactSupport
      ((hcs _ hzero').mul_right)
  have hIBP1 := MeasureTheory.integral_mul_deriv_eq_deriv_mul
    (u := g) (v := fun w => Real.sin (τ * w) / τ)
    (u' := deriv g) (v' := fun w => Real.cos (τ * w))
    (fun w => (hdiff w).hasDerivAt) hv1 hint1 hint1'
    (htend g _ hzero).1 (htend g _ hzero).2
  have hv2 : ∀ w : ℝ, HasDerivAt (fun w => -Real.cos (τ * w) / τ)
      (Real.sin (τ * w)) w := by
    intro w
    have hcos : HasDerivAt (fun w : ℝ => Real.cos (τ * w))
        (-Real.sin (τ * w) * τ) w := (Real.hasDerivAt_cos (τ * w)).comp w (hinner w)
    have h := hcos.neg.div_const τ
    convert h using 1
    field_simp
  have hint2 : MeasureTheory.Integrable
      (deriv g * fun w => Real.sin (τ * w)) :=
    ((hsmooth'.continuous).mul hcsin).integrable_of_hasCompactSupport
      ((hcs _ hzero').mul_right)
  have hint2' : MeasureTheory.Integrable
      (deriv (deriv g) * fun w => -Real.cos (τ * w) / τ) :=
    ((hsmooth''.continuous).mul ((hccos.neg).div_const τ)).integrable_of_hasCompactSupport
      ((hcs _ hzero'').mul_right)
  have hIBP2 := MeasureTheory.integral_mul_deriv_eq_deriv_mul
    (u := deriv g) (v := fun w => -Real.cos (τ * w) / τ)
    (u' := deriv (deriv g)) (v' := fun w => Real.sin (τ * w))
    (fun w => (hdiff' w).hasDerivAt) hv2 hint2 hint2'
    (htend (deriv g) _ hzero').1 (htend (deriv g) _ hzero').2
  have h1 : (∫ w, g w * Real.cos (τ * w))
      = -∫ w, deriv g w * (Real.sin (τ * w) / τ) := by
    simpa only [sub_self, zero_sub] using hIBP1
  have h2 : (∫ w, deriv g w * Real.sin (τ * w))
      = -∫ w, deriv (deriv g) w * (-Real.cos (τ * w) / τ) := by
    simpa only [sub_self, zero_sub] using hIBP2
  have hkey : cosTransform g τ =
      -(1 / τ ^ 2) * ∫ w, deriv (deriv g) w * Real.cos (τ * w) := by
    have e2 : (∫ w, deriv g w * (Real.sin (τ * w) / τ))
        = (∫ w, deriv g w * Real.sin (τ * w)) / τ := by
      rw [← MeasureTheory.integral_div]
      congr 1; funext w; ring
    have e3 : (∫ w, deriv (deriv g) w * (-Real.cos (τ * w) / τ))
        = -((∫ w, deriv (deriv g) w * Real.cos (τ * w)) / τ) := by
      rw [← MeasureTheory.integral_div, ← MeasureTheory.integral_neg]
      congr 1; funext w; ring
    show (∫ w, g w * Real.cos (τ * w)) = _
    rw [h1, e2, h2, e3]
    field_simp
  have hbnd : |∫ w, deriv (deriv g) w * Real.cos (τ * w)|
      ≤ ∫ w, |deriv (deriv g) w| := by
    calc |∫ w, deriv (deriv g) w * Real.cos (τ * w)|
        ≤ ∫ w, |deriv (deriv g) w * Real.cos (τ * w)| :=
          MeasureTheory.abs_integral_le_integral_abs
      _ ≤ ∫ w, |deriv (deriv g) w| := by
          refine MeasureTheory.integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun w => abs_nonneg _) hCint
            (Filter.Eventually.of_forall fun w => ?_)
          show |deriv (deriv g) w * Real.cos (τ * w)| ≤ |deriv (deriv g) w|
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  rw [hkey, abs_mul, abs_neg, abs_div, abs_one, abs_pow, abs_of_pos hτ0]
  rw [div_mul_eq_mul_div, one_mul, div_le_div_iff_of_pos_right (by positivity)]
  exact hbnd

/-- Specialisation to the mirror mode: `|ĝ_L(τ)| ≤ (∫|g_L″|)/τ²`. -/
theorem cosTransform_mirror_le_secondDeriv_L1 (L : ℝ) (hL : 1 < Real.exp L)
    (τ : ℝ) (hτ : 1 ≤ τ) :
    |cosTransform (mirrorMode (Real.exp L) hL) τ|
      ≤ (∫ w, |deriv (deriv (mirrorMode (Real.exp L) hL)) w|) / τ ^ 2 :=
  cosTransform_le_secondDeriv_L1 (Real.exp L) hL (mirrorMode (Real.exp L) hL)
    (isWindow_mirrorMode (Real.exp L) hL) τ hτ

/-- **Deliverable (1): `cosTransform_sq_decay_uniform`.** A single constant `C`
bounds `ĝ_L(τ)² ≤ C/τ⁴` uniformly over the band `[a,b]` (`0 < a`) for all
`τ ≥ 1`. The constant is `C = C₀²` with `C₀` the uniform second-derivative L¹
bound from `mirror_secondDeriv_L1_uniform`. -/
theorem cosTransform_sq_decay_uniform (a b : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, L ∈ Set.Icc a b → ∀ hL : 1 < Real.exp L,
      ∀ τ : ℝ, 1 ≤ τ →
        cosTransform (mirrorMode (Real.exp L) hL) τ ^ 2 ≤ C / τ ^ 4 := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := mirror_secondDeriv_L1_uniform a b ha
  refine ⟨C₀ ^ 2, sq_nonneg _, fun L hLmem hL τ hτ => ?_⟩
  have hτ0 : (0 : ℝ) < τ := lt_of_lt_of_le one_pos hτ
  -- the L¹ second-derivative norm is nonneg and ≤ C₀
  have hnn : 0 ≤ ∫ w, |deriv (deriv (mirrorMode (Real.exp L) hL)) w| :=
    integral_nonneg (fun w => abs_nonneg _)
  have hle : (∫ w, |deriv (deriv (mirrorMode (Real.exp L) hL)) w|) ≤ C₀ :=
    hC₀ L hL hLmem
  -- |ĝ_L(τ)| ≤ (∫|g″|)/τ² ≤ C₀/τ²
  have h1 : |cosTransform (mirrorMode (Real.exp L) hL) τ| ≤ C₀ / τ ^ 2 := by
    refine le_trans (cosTransform_mirror_le_secondDeriv_L1 L hL τ hτ) ?_
    exact div_le_div_of_nonneg_right hle (by positivity)
  -- square it
  have h2 : cosTransform (mirrorMode (Real.exp L) hL) τ ^ 2 ≤ (C₀ / τ ^ 2) ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) h1 2
    simpa [sq_abs] using this
  refine le_trans h2 (le_of_eq ?_)
  rw [div_pow, show ((τ : ℝ) ^ 2) ^ 2 = τ ^ 4 by ring]

/-! ## Phase B (deliverable 2): the uniform low-τ L¹ bound. -/

/-- **Uniform L¹ bound.** For every `L` with `exp L > 1` and `L ≤ b`, the mirror
mode's mass is bounded by the FIXED-box constant `4·sinh(b/4)` (support inside
`[-b/2, b/2]`, taper ≤ 1, cosh integrated over the fixed box). -/
theorem mirror_L1_bound (b L : ℝ) (hL : 1 < Real.exp L) (hLb : L ≤ b) :
    (∫ w, mirrorMode (Real.exp L) hL w) ≤ 4 * Real.sinh (b / 4) := by
  have hLpos : 0 < L := Real.one_lt_exp_iff.mp hL
  have hbpos : 0 < b := lt_of_lt_of_le hLpos hLb
  have hlogL : Real.log (Real.exp L) = L := Real.log_exp L
  -- carrier facts
  have hg_cont : Continuous (mirrorMode (Real.exp L) hL) :=
    (Real.continuous_cosh.comp (continuous_id.div_const 2)).mul
      (mirrorBump (Real.exp L) hL).continuous
  have hg_supp : HasCompactSupport (mirrorMode (Real.exp L) hL) :=
    (mirrorBump (Real.exp L) hL).hasCompactSupport.mul_left
  have hg_int : MeasureTheory.Integrable (mirrorMode (Real.exp L) hL) :=
    hg_cont.integrable_of_hasCompactSupport hg_supp
  have hg_nonneg : ∀ w, 0 ≤ mirrorMode (Real.exp L) hL w := fun w =>
    mul_nonneg (Real.cosh_pos _).le (mirrorBump (Real.exp L) hL).nonneg
  -- pointwise: g(w) ≤ indicator_{Ioc(-b/2,b/2)}(cosh(w/2))
  have hpt : ∀ w, mirrorMode (Real.exp L) hL w
      ≤ (Set.Ioc (-(b / 2)) (b / 2)).indicator (fun w => Real.cosh (w / 2)) w := by
    intro w
    by_cases hw : w ∈ Set.Ioc (-(b / 2)) (b / 2)
    · rw [Set.indicator_of_mem hw]
      show Real.cosh (w / 2) * mirrorBump (Real.exp L) hL w ≤ Real.cosh (w / 2)
      calc Real.cosh (w / 2) * mirrorBump (Real.exp L) hL w
          ≤ Real.cosh (w / 2) * 1 :=
            mul_le_mul_of_nonneg_left (mirrorBump (Real.exp L) hL).le_one (Real.cosh_pos _).le
        _ = Real.cosh (w / 2) := mul_one _
    · rw [Set.indicator_of_notMem hw]
      show Real.cosh (w / 2) * mirrorBump (Real.exp L) hL w ≤ 0
      have hbz : mirrorBump (Real.exp L) hL w = 0 := by
        refine (mirrorBump (Real.exp L) hL).zero_of_le_dist ?_
        show Real.log (Real.exp L) / 2 ≤ dist w 0
        rw [Real.dist_eq, sub_zero, hlogL]
        rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hw
        rcases hw with h | h
        · rw [abs_of_nonpos (by linarith : w ≤ 0)]; linarith
        · rw [abs_of_pos (by linarith : 0 < w)]; linarith
      rw [hbz, mul_zero]
  -- integrability of the indicator
  have hcosh_cont : Continuous (fun w : ℝ => Real.cosh (w / 2)) :=
    Real.continuous_cosh.comp (continuous_id.div_const 2)
  have hind_int : MeasureTheory.Integrable
      ((Set.Ioc (-(b / 2)) (b / 2)).indicator (fun w => Real.cosh (w / 2))) := by
    rw [MeasureTheory.integrable_indicator_iff measurableSet_Ioc]
    exact (hcosh_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Set.Ioc_subset_Icc_self
  -- FTC value on the fixed box
  have hle : -(b / 2) ≤ b / 2 := by linarith
  have hderiv : ∀ w : ℝ, HasDerivAt (fun w => 2 * Real.sinh (w / 2))
      (Real.cosh (w / 2)) w := by
    intro w
    have h1 : HasDerivAt (fun w : ℝ => w / 2) (1 / 2 : ℝ) w := (hasDerivAt_id w).div_const 2
    have h4 := ((Real.hasDerivAt_sinh (w / 2)).comp w h1).const_mul (2 : ℝ)
    have heq : (2 : ℝ) * (Real.cosh (w / 2) * (1 / 2)) = Real.cosh (w / 2) := by ring
    rw [heq] at h4
    exact h4
  have hint_ii : IntervalIntegrable (fun w => Real.cosh (w / 2))
      MeasureTheory.volume (-(b / 2)) (b / 2) :=
    hcosh_cont.intervalIntegrable _ _
  have hIntCompute : (∫ w in Set.Ioc (-(b / 2)) (b / 2), Real.cosh (w / 2))
      = 4 * Real.sinh (b / 4) := by
    rw [← intervalIntegral.integral_of_le hle,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun w _ => hderiv w) hint_ii]
    show 2 * Real.sinh (b / 2 / 2) - 2 * Real.sinh (-(b / 2) / 2) = 4 * Real.sinh (b / 4)
    rw [show b / 2 / 2 = b / 4 by ring, show -(b / 2) / 2 = -(b / 4) by ring, Real.sinh_neg]
    ring
  calc (∫ w, mirrorMode (Real.exp L) hL w)
      ≤ ∫ w, (Set.Ioc (-(b / 2)) (b / 2)).indicator (fun w => Real.cosh (w / 2)) w :=
        MeasureTheory.integral_mono hg_int hind_int hpt
    _ = ∫ w in Set.Ioc (-(b / 2)) (b / 2), Real.cosh (w / 2) :=
        MeasureTheory.integral_indicator measurableSet_Ioc
    _ = 4 * Real.sinh (b / 4) := hIntCompute

/-- The cosine transform inherits the uniform L¹ bound (|ĝ| ≤ ‖g‖₁), giving a
uniform-over-band, all-τ ceiling `4·sinh(b/4)`. -/
theorem cosTransform_mirror_le_L1 (b L : ℝ) (hL : 1 < Real.exp L) (hLb : L ≤ b)
    (τ : ℝ) : |cosTransform (mirrorMode (Real.exp L) hL) τ| ≤ 4 * Real.sinh (b / 4) := by
  have hg_cont : Continuous (mirrorMode (Real.exp L) hL) :=
    (Real.continuous_cosh.comp (continuous_id.div_const 2)).mul
      (mirrorBump (Real.exp L) hL).continuous
  have hg_supp : HasCompactSupport (mirrorMode (Real.exp L) hL) :=
    (mirrorBump (Real.exp L) hL).hasCompactSupport.mul_left
  have hg_int : MeasureTheory.Integrable (mirrorMode (Real.exp L) hL) :=
    hg_cont.integrable_of_hasCompactSupport hg_supp
  have hg_nonneg : ∀ w, 0 ≤ mirrorMode (Real.exp L) hL w := fun w =>
    mul_nonneg (Real.cosh_pos _).le (mirrorBump (Real.exp L) hL).nonneg
  have hIabs : (∫ w, |mirrorMode (Real.exp L) hL w|) = ∫ w, mirrorMode (Real.exp L) hL w :=
    MeasureTheory.integral_congr_ae
      (Filter.Eventually.of_forall fun w => abs_of_nonneg (hg_nonneg w))
  have hcos : Continuous (fun w => Real.cos (τ * w)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hint1 : MeasureTheory.Integrable
      (fun w => mirrorMode (Real.exp L) hL w * Real.cos (τ * w)) :=
    (hg_cont.mul hcos).integrable_of_hasCompactSupport hg_supp.mul_right
  calc |cosTransform (mirrorMode (Real.exp L) hL) τ|
      = |∫ w, mirrorMode (Real.exp L) hL w * Real.cos (τ * w)| := rfl
    _ ≤ ∫ w, |mirrorMode (Real.exp L) hL w * Real.cos (τ * w)| :=
        MeasureTheory.abs_integral_le_integral_abs
    _ ≤ ∫ w, |mirrorMode (Real.exp L) hL w| :=
        MeasureTheory.integral_mono hint1.abs hg_int.abs (fun w => by
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
    _ = ∫ w, mirrorMode (Real.exp L) hL w := hIabs
    _ ≤ 4 * Real.sinh (b / 4) := mirror_L1_bound b L hL hLb

/-! ## Phase C: a total, jointly-continuous carrier agreeing with `mirrorMode`.

`wBump a ha L` is a TOTAL clamped bump family (continuous in `L` across the
`L = 3/5` taper corner — continuity only, so one family suffices, unlike
`BumpDev.Hlo/Hhi` which need `𝒞²`), equal to `mirrorBump (exp L)` on `[a, ∞)`. -/

/-- Total clamped bump family: `rIn = max(a/4, taperHalf L)`, `rOut = max(a/2, L/2)`. -/
noncomputable def wBump (a : ℝ) (ha : 0 < a) (L : ℝ) : SmoothTaper :=
  ⟨max (a / 4) (L / 2 - min (L / 4) (3 / 20)), max (a / 2) (L / 2),
    lt_of_lt_of_le (by positivity) (le_max_left _ _),
    by
      rcases le_or_gt (L / 2 - min (L / 4) (3 / 20)) (a / 4) with h | h
      · rw [max_eq_left h]
        exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
      · rw [max_eq_right h.le]
        have hLpos : 0 < L := by
          by_contra hle; push_neg at hle
          have : min (L / 4) (3 / 20 : ℝ) = L / 4 := min_eq_left (by linarith)
          rw [this] at h; linarith
        have hmin : 0 < min (L / 4) (3 / 20 : ℝ) := lt_min (by linarith) (by norm_num)
        exact lt_of_lt_of_le (by linarith) (le_max_right _ _)⟩

/-- On `[a, ∞)` (`a ≤ L`), the clamped family equals the true mirror taper. -/
theorem wBump_eq_mirror (a : ℝ) (ha : 0 < a) (L : ℝ) (hL : 1 < Real.exp L)
    (haL : a ≤ L) (w : ℝ) : wBump a ha L w = mirrorBump (Real.exp L) hL w := by
  have hLpos : 0 < L := Real.one_lt_exp_iff.mp hL
  apply SmoothTaper.congr_radii
  · show (wBump a ha L).rIn = (mirrorBump (Real.exp L) hL).rIn
    simp only [wBump, mirrorBump, Real.log_exp]
    rw [max_eq_right]
    have hmin_le : min (L / 4) (3 / 20 : ℝ) ≤ L / 4 := min_le_left _ _
    linarith
  · show (wBump a ha L).rOut = (mirrorBump (Real.exp L) hL).rOut
    simp only [wBump, mirrorBump, Real.log_exp]
    rw [max_eq_right (by linarith)]

/-- The total joint carrier `HmirFam a ha (L, w) = cosh(w/2)·wBump a ha L w`. -/
noncomputable def HmirFam (a : ℝ) (ha : 0 < a) : ℝ × ℝ → ℝ :=
  fun p => Real.cosh (p.2 / 2) * wBump a ha p.1 p.2

/-- Joint continuity of the carrier (bump smooth in all arguments, cosh smooth). -/
theorem HmirFam_continuous (a : ℝ) (ha : 0 < a) : Continuous (HmirFam a ha) := by
  have hrIn : ContDiff ℝ 0 (fun p : ℝ × ℝ => (wBump a ha p.1).rIn) :=
    contDiff_zero.mpr (by unfold wBump; fun_prop)
  have hrOut : ContDiff ℝ 0 (fun p : ℝ × ℝ => (wBump a ha p.1).rOut) :=
    contDiff_zero.mpr (by unfold wBump; fun_prop)
  have hbump : Continuous (fun p : ℝ × ℝ => wBump a ha p.1 p.2) :=
    (ContDiff.smoothTaper (n := 0) hrIn hrOut contDiff_snd).continuous
  have hcosh : Continuous (fun p : ℝ × ℝ => Real.cosh (p.2 / 2)) :=
    Real.continuous_cosh.comp (continuous_snd.div_const 2)
  exact hcosh.mul hbump

/-- The carrier agrees with `mirrorMode (exp L)` on `[a, ∞)`. -/
theorem HmirFam_agree (a : ℝ) (ha : 0 < a) (L : ℝ) (hL : 1 < Real.exp L) (haL : a ≤ L) :
    (fun w => HmirFam a ha (L, w)) = mirrorMode (Real.exp L) hL := by
  funext w
  simp only [HmirFam, mirrorMode]
  rw [wBump_eq_mirror a ha L hL haL w]

/-- The carrier's `w`-support sits inside the fixed box `[-b/2, b/2]` for `L ≤ b`. -/
theorem HmirFam_supp (a : ℝ) (ha : 0 < a) (b L : ℝ) (haL : a ≤ L) (hLb : L ≤ b)
    (w : ℝ) (hw : w ∉ Set.Icc (-(b / 2)) (b / 2)) : HmirFam a ha (L, w) = 0 := by
  simp only [HmirFam]
  have hbz : wBump a ha L w = 0 := by
    refine (wBump a ha L).zero_of_le_dist ?_
    show (wBump a ha L).rOut ≤ dist w 0
    rw [Real.dist_eq, sub_zero]
    have hrout : (wBump a ha L).rOut = max (a / 2) (L / 2) := rfl
    rw [hrout]
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hw
    rcases hw with h | h
    · rw [abs_of_neg (by linarith : w < 0)]
      rw [max_le_iff]; constructor <;> linarith
    · rw [abs_of_pos (by linarith : 0 < w)]
      rw [max_le_iff]; constructor <;> linarith
  rw [hbz, mul_zero]

/-! ### The reusable "w-integral continuous in L" engine. -/

/-- **Reusable engine.** For any continuous multiplier `φ`, the parametric
integral `L ↦ ∫ w, HmirFam(L,w)·φ(w)` is continuous on `[a,b]` — the carrier's
`w`-support sits in the fixed box `[-b/2,b/2]`, so
`continuousOn_integral_of_compact_support` applies. -/
theorem wIntegral_continuousOn (a : ℝ) (ha : 0 < a) (b : ℝ) (φ : ℝ → ℝ)
    (hφ : Continuous φ) :
    ContinuousOn (fun L => ∫ w, HmirFam a ha (L, w) * φ w) (Set.Icc a b) := by
  refine continuousOn_integral_of_compact_support
    (k := Set.Icc (-(b / 2)) (b / 2)) isCompact_Icc ?_ ?_
  · exact ((HmirFam_continuous a ha).mul (hφ.comp continuous_snd)).continuousOn
  · intro L w hL hw
    rw [HmirFam_supp a ha b L hL.1 hL.2 w hw, zero_mul]

/-- The total cosine transform against the carrier. -/
noncomputable def cosT_Fam (a : ℝ) (ha : 0 < a) (L τ : ℝ) : ℝ :=
  ∫ w, HmirFam a ha (L, w) * Real.cos (τ * w)

/-- On `[a, ∞)`, the total transform equals the genuine `cosTransform`. -/
theorem cosT_Fam_eq (a : ℝ) (ha : 0 < a) (L : ℝ) (hL : 1 < Real.exp L) (haL : a ≤ L)
    (τ : ℝ) : cosT_Fam a ha L τ = cosTransform (mirrorMode (Real.exp L) hL) τ := by
  unfold cosT_Fam cosTransform
  have h : ∀ w, HmirFam a ha (L, w) = mirrorMode (Real.exp L) hL w :=
    fun w => congrFun (HmirFam_agree a ha L hL haL) w
  simp_rw [h]

/-- `L ↦ cosT_Fam a ha L τ` is continuous on `[a,b]` (the engine with `φ = cos(τ·)`). -/
theorem cosT_Fam_continuousOn (a : ℝ) (ha : 0 < a) (b τ : ℝ) :
    ContinuousOn (fun L => cosT_Fam a ha L τ) (Set.Icc a b) :=
  wIntegral_continuousOn a ha b (fun w => Real.cos (τ * w))
    (Real.continuous_cos.comp (continuous_const.mul continuous_id))

/-! ### Deliverable (2)+(3-arch): arch-block continuity via dominated convergence. -/

/-- **Arch-block continuity (the heart of deliverable 2).** The archimedean
integral `L ↦ ∫_{Ioi 0} ĝ_L(τ)² k(τ) dτ` is continuous on `[a,b]`. Dominated
convergence over `τ` against a uniform integrable envelope:
* on `(0,1]` the L¹ ceiling `4·sinh(b/4)` bounds `ĝ_L`, `|k|` is bounded by its
  compact max `Karch`;
* on `(1,∞)` the uniform quadratic decay `ĝ_L(τ)² ≤ C/τ⁴` meets `k`'s quadratic
  growth, giving the integrable tail `D₀τ⁻⁴ + D₁τ⁻²`.
The continuity-in-`L` fibre is `cosT_Fam_continuousOn`. -/
theorem archFam_continuousOn (a b : ℝ) (ha : 0 < a) :
    ContinuousOn (fun L => ∫ τ in Set.Ioi (0 : ℝ),
      cosT_Fam a ha L τ ^ 2 * archKernel τ) (Set.Icc a b) := by
  -- constants
  obtain ⟨Csq, hCsq0, hdecay⟩ := cosTransform_sq_decay_uniform a b ha
  obtain ⟨C₀a, C₁a, hgrow⟩ := TheProof.archKernel_growth
  set C₀a' : ℝ := |C₀a| with hC₀a'
  set C₁a' : ℝ := |C₁a| with hC₁a'
  have hC₀a'0 : 0 ≤ C₀a' := abs_nonneg _
  have hC₁a'0 : 0 ≤ C₁a' := abs_nonneg _
  have hgrow' : ∀ τ : ℝ, 1 ≤ τ → |archKernel τ| ≤ C₀a' + C₁a' * τ ^ 2 := by
    intro τ hτ
    refine le_trans (hgrow τ hτ) ?_
    have h0 : C₀a ≤ C₀a' := le_abs_self _
    have h1 : C₁a * τ ^ 2 ≤ C₁a' * τ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
    linarith
  -- Karch = max |archKernel| on [0,1]
  have habs_cont : Continuous (fun τ => |archKernel τ|) := ArchKernel.archKernel_continuous.abs
  obtain ⟨c, -, hc_max⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).exists_isMaxOn
      ⟨0, by norm_num, by norm_num⟩ habs_cont.continuousOn
  set Karch : ℝ := |archKernel c| with hKarch
  have hKarch0 : 0 ≤ Karch := abs_nonneg _
  have hKarch : ∀ τ ∈ Set.Icc (0 : ℝ) 1, |archKernel τ| ≤ Karch :=
    fun τ hτ => isMaxOn_iff.mp hc_max τ hτ
  -- envelope constants
  set Mlo : ℝ := (4 * Real.sinh (b / 4)) ^ 2 * Karch with hMlo
  set D₀ : ℝ := Csq * C₀a' with hD₀
  set D₁ : ℝ := Csq * C₁a' with hD₁
  set bound : ℝ → ℝ := fun τ =>
    (Set.Ioc (0 : ℝ) 1).indicator (fun _ => Mlo) τ
      + (Set.Ioi (1 : ℝ)).indicator (fun τ => D₀ * τ ^ (-4 : ℝ) + D₁ * τ ^ (-2 : ℝ)) τ
    with hbound
  -- integrability of the envelope
  have hind1 : Integrable ((Set.Ioc (0 : ℝ) 1).indicator (fun _ => Mlo)) volume := by
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact MeasureTheory.integrableOn_const
      (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hind2 : Integrable
      ((Set.Ioi (1 : ℝ)).indicator (fun τ => D₀ * τ ^ (-4 : ℝ) + D₁ * τ ^ (-2 : ℝ)))
      volume := by
    rw [integrable_indicator_iff measurableSet_Ioi]
    have h4 : IntegrableOn (fun τ : ℝ => τ ^ (-4 : ℝ)) (Set.Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
    have h2 : IntegrableOn (fun τ : ℝ => τ ^ (-2 : ℝ)) (Set.Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
    exact (h4.const_mul D₀).add (h2.const_mul D₁)
  have hbound_int : Integrable bound (volume.restrict (Set.Ioi 0)) := by
    refine (hind1.integrableOn).add (hind2.integrableOn)
  -- the four dominated-convergence hypotheses
  refine MeasureTheory.continuousOn_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
  · -- measurability of each fibre
    intro L hL
    have haL : a ≤ L := hL.1
    have hLexp : 1 < Real.exp L := Real.one_lt_exp_iff.mpr (lt_of_lt_of_le ha haL)
    have hfun : (fun τ => cosT_Fam a ha L τ ^ 2 * archKernel τ)
        = fun τ => cosTransform (mirrorMode (Real.exp L) hLexp) τ ^ 2 * archKernel τ := by
      funext τ; rw [cosT_Fam_eq a ha L hLexp haL τ]
    rw [hfun]
    exact (((TheProof.cosTransform_continuous (Real.exp L) hLexp
      (mirrorMode (Real.exp L) hLexp) (isWindow_mirrorMode (Real.exp L) hLexp)).pow
      2).mul ArchKernel.archKernel_continuous).aestronglyMeasurable
  · -- the uniform bound on each fibre
    intro L hL
    have haL : a ≤ L := hL.1
    have hLb : L ≤ b := hL.2
    have hLexp : 1 < Real.exp L := Real.one_lt_exp_iff.mpr (lt_of_lt_of_le ha haL)
    have hbpos : 0 < b := lt_of_lt_of_le (lt_of_lt_of_le ha haL) hLb
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with τ hτ
    have hτ0 : (0 : ℝ) < τ := hτ
    rw [cosT_Fam_eq a ha L hLexp haL τ]
    -- ‖ĝ² k‖ = ĝ² |k|
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    rcases le_or_gt τ 1 with hτ1 | hτ1
    · -- low band τ ∈ (0,1]
      have hmem1 : τ ∈ Set.Ioc (0 : ℝ) 1 := ⟨hτ0, hτ1⟩
      have hnotmem2 : τ ∉ Set.Ioi (1 : ℝ) := by simp [Set.mem_Ioi]; linarith
      have hbval : bound τ = Mlo := by
        simp only [hbound, Set.indicator_of_mem hmem1, Set.indicator_of_notMem hnotmem2,
          add_zero]
      rw [hbval]
      have hct2 : cosTransform (mirrorMode (Real.exp L) hLexp) τ ^ 2
          ≤ (4 * Real.sinh (b / 4)) ^ 2 := by
        rw [(sq_abs _).symm]
        exact pow_le_pow_left₀ (abs_nonneg _) (cosTransform_mirror_le_L1 b L hLexp hLb τ) 2
      have hk : |archKernel τ| ≤ Karch := hKarch τ ⟨hτ0.le, hτ1⟩
      calc cosTransform (mirrorMode (Real.exp L) hLexp) τ ^ 2 * |archKernel τ|
          ≤ (4 * Real.sinh (b / 4)) ^ 2 * Karch :=
            mul_le_mul hct2 hk (abs_nonneg _) (by positivity)
        _ = Mlo := by rw [hMlo]
    · -- high band τ ∈ (1,∞)
      have hτ1le : (1 : ℝ) ≤ τ := hτ1.le
      have hnotmem1 : τ ∉ Set.Ioc (0 : ℝ) 1 := by
        simp only [Set.mem_Ioc, not_and_or, not_le]; exact Or.inr hτ1
      have hmem2 : τ ∈ Set.Ioi (1 : ℝ) := hτ1
      have hbval : bound τ = D₀ * τ ^ (-4 : ℝ) + D₁ * τ ^ (-2 : ℝ) := by
        simp only [hbound, Set.indicator_of_notMem hnotmem1, Set.indicator_of_mem hmem2,
          zero_add]
      rw [hbval]
      have hct2 : cosTransform (mirrorMode (Real.exp L) hLexp) τ ^ 2 ≤ Csq / τ ^ 4 :=
        hdecay L hL hLexp τ hτ1le
      have hk : |archKernel τ| ≤ C₀a' + C₁a' * τ ^ 2 := hgrow' τ hτ1le
      have hk0 : 0 ≤ C₀a' + C₁a' * τ ^ 2 := le_trans (abs_nonneg _) hk
      have hct0 : 0 ≤ cosTransform (mirrorMode (Real.exp L) hLexp) τ ^ 2 := sq_nonneg _
      have hbound_prod : cosTransform (mirrorMode (Real.exp L) hLexp) τ ^ 2 * |archKernel τ|
          ≤ (Csq / τ ^ 4) * (C₀a' + C₁a' * τ ^ 2) :=
        mul_le_mul hct2 hk (abs_nonneg _) (by positivity)
      have hrw4 : τ ^ (-4 : ℝ) = 1 / τ ^ (4 : ℕ) := by
        rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num,
          Real.rpow_neg hτ0.le, Real.rpow_natCast]; simp [one_div]
      have hrw2 : τ ^ (-2 : ℝ) = 1 / τ ^ (2 : ℕ) := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_neg hτ0.le, Real.rpow_natCast]; simp [one_div]
      have heq : (Csq / τ ^ 4) * (C₀a' + C₁a' * τ ^ 2)
          = D₀ * τ ^ (-4 : ℝ) + D₁ * τ ^ (-2 : ℝ) := by
        rw [hrw4, hrw2, hD₀, hD₁]
        have hτ4 : (τ : ℝ) ^ 4 ≠ 0 := by positivity
        have hτ2 : (τ : ℝ) ^ 2 ≠ 0 := by positivity
        field_simp
      rw [← heq]; exact hbound_prod
  · -- continuity of each fibre in L
    refine Filter.Eventually.of_forall (fun τ => ?_)
    exact ((cosT_Fam_continuousOn a ha b τ).pow 2).mul continuousOn_const

/-! ### Deliverable (3-pole): pole-moment continuity. -/

/-- The pole moment against the carrier equals `poleMoment (mirrorMode (exp L))`
on `[a, ∞)`, and is continuous on `[a,b]` (the engine with `φ = e^{-w/2}`). -/
theorem poleFam_continuousOn (a b : ℝ) (ha : 0 < a) :
    ContinuousOn (fun L => ∫ w, HmirFam a ha (L, w) * Real.exp (-w / 2)) (Set.Icc a b) :=
  wIntegral_continuousOn a ha b (fun w => Real.exp (-w / 2))
    (Real.continuous_exp.comp (continuous_id.neg.div_const 2))

theorem poleFam_eq (a : ℝ) (ha : 0 < a) (L : ℝ) (hL : 1 < Real.exp L) (haL : a ≤ L) :
    (∫ w, HmirFam a ha (L, w) * Real.exp (-w / 2))
      = poleMoment (mirrorMode (Real.exp L) hL) := by
  unfold poleMoment
  have h : ∀ w, HmirFam a ha (L, w) = mirrorMode (Real.exp L) hL w :=
    fun w => congrFun (HmirFam_agree a ha L hL haL) w
  simp_rw [h]

/-! ### Deliverable (3-comb): prime-comb continuity (the floor jump is a red herring). -/

open scoped ArithmeticFunction

/-- Autocorrelation against the carrier: continuous on `[a,b]`. The shifted
factor `HmirFam(L, w+t)` keeps the joint integrand continuous and the support in
the fixed box `[-b/2, b/2]`. -/
theorem autocorrFam_continuousOn (a b : ℝ) (ha : 0 < a) (t : ℝ) :
    ContinuousOn (fun L => ∫ w, HmirFam a ha (L, w) * HmirFam a ha (L, w + t))
      (Set.Icc a b) := by
  refine continuousOn_integral_of_compact_support
    (k := Set.Icc (-(b / 2)) (b / 2)) isCompact_Icc ?_ ?_
  · have hshift : Continuous (fun p : ℝ × ℝ => HmirFam a ha (p.1, p.2 + t)) :=
      (HmirFam_continuous a ha).comp (continuous_fst.prodMk (continuous_snd.add continuous_const))
    exact ((HmirFam_continuous a ha).mul hshift).continuousOn
  · intro L w hL hw
    rw [HmirFam_supp a ha b L hL.1 hL.2 w hw, zero_mul]

/-- On `[a, ∞)`, the carrier autocorrelation equals the genuine `autocorr`. -/
theorem autocorrFam_eq (a : ℝ) (ha : 0 < a) (L : ℝ) (hL : 1 < Real.exp L) (haL : a ≤ L)
    (t : ℝ) : (∫ w, HmirFam a ha (L, w) * HmirFam a ha (L, w + t))
      = autocorr (mirrorMode (Real.exp L) hL) t := by
  unfold autocorr
  have h : ∀ w, HmirFam a ha (L, w) = mirrorMode (Real.exp L) hL w :=
    fun w => congrFun (HmirFam_agree a ha L hL haL) w
  simp_rw [h]

/-- Each comb term past the window vanishes (`autocorr` of a window is zero
beyond `log x`). Transcribed from `MarginContinuity.comb_term_zero_past_window`. -/
theorem comb_term_zero_past_window (L : ℝ) (hL : 1 < Real.exp L) (n : ℕ)
    (hn : ⌊Real.exp L⌋₊ < n) :
    Λ n / Real.sqrt (n : ℝ) * autocorr (mirrorMode (Real.exp L) hL) (Real.log n) = 0 := by
  have hwin : IsWindow (Real.exp L) (mirrorMode (Real.exp L) hL) :=
    isWindow_mirrorMode (Real.exp L) hL
  have hnpos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hn
  have hnexp : (Real.exp L : ℝ) < n := by
    have h1 : Real.exp L < (⌊Real.exp L⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (⌊Real.exp L⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hlogn : Real.log (Real.exp L) < Real.log n :=
    Real.log_lt_log (Real.exp_pos L) hnexp
  have hlt : Real.log (Real.exp L) < |Real.log (n : ℝ)| := by
    have hnge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnpos
    rw [abs_of_nonneg (Real.log_nonneg hnge1)]
    exact hlogn
  rw [autocorr_eq_zero_of_window (Real.exp L) hL (mirrorMode (Real.exp L) hL) hwin
    (Real.log n) hlt, mul_zero]

/-- The fixed-length comb (up to `⌊exp b⌋`) against the carrier. -/
noncomputable def combFam (a : ℝ) (ha : 0 < a) (b L : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊Real.exp b⌋₊,
    Λ n / Real.sqrt (n : ℝ) * (∫ w, HmirFam a ha (L, w) * HmirFam a ha (L, w + Real.log n))

/-- `combFam` is continuous on `[a,b]` — a finite sum of continuous autocorrs. -/
theorem combFam_continuousOn (a b : ℝ) (ha : 0 < a) :
    ContinuousOn (fun L => combFam a ha b L) (Set.Icc a b) := by
  unfold combFam
  refine continuousOn_finset_sum _ (fun n _ => ?_)
  exact continuousOn_const.mul (autocorrFam_continuousOn a b ha (Real.log n))

/-- On `[a,b]`, `combFam` reproduces the genuine `primeComb (exp L) (g_L)`: the
floor `⌊exp L⌋` may be below `⌊exp b⌋`, but every extra term vanishes. -/
theorem combFam_eq_primeComb (a b : ℝ) (ha : 0 < a) (L : ℝ) (hmem : L ∈ Set.Icc a b)
    (hL : 1 < Real.exp L) :
    combFam a ha b L = primeComb (Real.exp L) (mirrorMode (Real.exp L) hL) := by
  have haL : a ≤ L := hmem.1
  have hLb : L ≤ b := hmem.2
  unfold combFam primeComb
  -- replace carrier autocorr with genuine autocorr in the fixed sum
  have hterm : ∀ n : ℕ, (∫ w, HmirFam a ha (L, w) * HmirFam a ha (L, w + Real.log n))
      = autocorr (mirrorMode (Real.exp L) hL) (Real.log n) :=
    fun n => autocorrFam_eq a ha L hL haL (Real.log n)
  simp_rw [hterm]
  -- the genuine sum up to ⌊exp L⌋ extends to ⌊exp b⌋ (extra terms vanish)
  refine (Finset.sum_subset ?_ ?_).symm
  · exact Finset.Icc_subset_Icc_right (Nat.floor_le_floor (Real.exp_le_exp.mpr hLb))
  · intro n hn hnL
    have h1n : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hgt : ⌊Real.exp L⌋₊ < n := by
      rcases Nat.lt_or_ge ⌊Real.exp L⌋₊ n with h | h
      · exact h
      · exact absurd (Finset.mem_Icc.mpr ⟨h1n, h⟩) hnL
    exact comb_term_zero_past_window L hL n hgt

/-! ### Deliverable (3): `marginT_continuousOn_Icc`, PROVED. -/

/-- The total carrier for the margin on `[a,b]`: pole² + arch − comb, each term
built from the jointly-continuous carrier and thus continuous, and each equal to
the genuine `weilForm` ingredient above the window threshold. -/
noncomputable def marginCarrier (a : ℝ) (ha : 0 < a) (b L : ℝ) : ℝ :=
  2 * (∫ w, HmirFam a ha (L, w) * Real.exp (-w / 2)) ^ 2
    + (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosT_Fam a ha L τ ^ 2 * archKernel τ)
    - 2 * combFam a ha b L

theorem marginCarrier_continuousOn (a b : ℝ) (ha : 0 < a) :
    ContinuousOn (fun L => marginCarrier a ha b L) (Set.Icc a b) := by
  unfold marginCarrier
  exact ((continuousOn_const.mul ((poleFam_continuousOn a b ha).pow 2)).add
    (continuousOn_const.mul (archFam_continuousOn a b ha))).sub
    (continuousOn_const.mul (combFam_continuousOn a b ha))

theorem marginT_eq_marginCarrier (a b : ℝ) (ha : 0 < a) (L : ℝ) (hmem : L ∈ Set.Icc a b) :
    marginT L = marginCarrier a ha b L := by
  have hL : 1 < Real.exp L := Real.one_lt_exp_iff.mpr (lt_of_lt_of_le ha hmem.1)
  rw [marginT_eq L hL]
  show weilForm (Real.exp L) (mirrorMode (Real.exp L) hL) = marginCarrier a ha b L
  have harchcong : (∫ τ in Set.Ioi (0 : ℝ), cosT_Fam a ha L τ ^ 2 * archKernel τ)
      = ∫ τ in Set.Ioi (0 : ℝ),
          cosTransform (mirrorMode (Real.exp L) hL) τ ^ 2 * archKernel τ :=
    setIntegral_congr_fun measurableSet_Ioi
      (fun τ _ => by rw [cosT_Fam_eq a ha L hL hmem.1 τ])
  unfold marginCarrier
  rw [poleFam_eq a ha L hL hmem.1, combFam_eq_primeComb a b ha L hmem hL, harchcong,
    weilForm]

/-- **DELIVERABLE (3): `PaymentCompact.marginT_continuousOn_Icc`, PROVED.**
The unconditional margin carrier is continuous on every compact band `[a,b]`
above the window threshold (`0 < a`). The dependent-type plumbing that stalled
the original `sorry` dissolves through the total carrier `marginCarrier`, which
equals `marginT` on `[a,b]` and is continuous term by term (pole, arch, comb). -/
theorem marginT_continuousOn_Icc (a b : ℝ) (ha : 0 < a) :
    ContinuousOn marginT (Set.Icc a b) :=
  (marginCarrier_continuousOn a b ha).congr (marginT_eq_marginCarrier a b ha)

/-! ### Deliverable (4): ArchGrowth's far tail, uniform over the band.

The per-level `ArchGrowth.farBlock_tail_bound` uses `TheProof.cosTransform_sq_decay`
(an existential `C` per level). Feeding `cosTransform_sq_decay_uniform` instead
makes the far bound hold with a SINGLE pair of constants `(Csq, Mfar)` across the
whole band `[a,b]` — explicit `L`-dependence (none: the bound is level-uniform). -/
theorem farBlock_tail_bound_uniform (a b : ℝ) (ha : 0 < a) (hτ₀1 : 1 ≤ TheProof.τ₀) :
    ∃ Csq Mfar : ℝ, 0 ≤ Csq ∧ 0 ≤ Mfar ∧
      ∀ L : ℝ, L ∈ Set.Icc a b → ∀ hL : 1 < Real.exp L,
        (1 / Real.pi) * ∫ τ in Set.Ioi TheProof.τ₀,
            cosTransform (mirrorMode (Real.exp L) hL) τ ^ 2 * archKernel τ
          ≤ (1 / Real.pi) * (Csq * Mfar) := by
  obtain ⟨Csq, hCsq0, hdecay⟩ := cosTransform_sq_decay_uniform a b ha
  obtain ⟨C₀, C₁, hK⟩ := TheProof.archKernel_growth
  have hτ₀0 : 0 < TheProof.τ₀ := TheProof.τ₀_pos
  set C₀' : ℝ := |C₀| with hC₀'
  set C₁' : ℝ := |C₁| with hC₁'
  have hC₀'0 : 0 ≤ C₀' := abs_nonneg _
  have hC₁'0 : 0 ≤ C₁' := abs_nonneg _
  have hKabs : ∀ τ : ℝ, 1 ≤ τ → |archKernel τ| ≤ C₀' + C₁' * τ ^ 2 := by
    intro τ hτ
    refine le_trans (hK τ hτ) ?_
    have h0 : C₀ ≤ C₀' := le_abs_self _
    have h1 : C₁ * τ ^ 2 ≤ C₁' * τ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
    linarith
  set maj : ℝ → ℝ := fun τ => C₀' * τ ^ (-4 : ℝ) + C₁' * τ ^ (-2 : ℝ) with hmaj
  have h4 : IntegrableOn (fun τ : ℝ => τ ^ (-4 : ℝ)) (Set.Ioi TheProof.τ₀) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hτ₀0
  have h2 : IntegrableOn (fun τ : ℝ => τ ^ (-2 : ℝ)) (Set.Ioi TheProof.τ₀) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hτ₀0
  have hmaj_int : IntegrableOn maj (Set.Ioi TheProof.τ₀) :=
    (h4.const_mul C₀').add (h2.const_mul C₁')
  set Mfar : ℝ := ∫ τ in Set.Ioi TheProof.τ₀, maj τ with hMfar
  have hMfar0 : 0 ≤ Mfar := by
    rw [hMfar]
    refine setIntegral_nonneg measurableSet_Ioi fun τ hτ => ?_
    have hτ0 : (0 : ℝ) < τ := lt_trans hτ₀0 hτ
    rw [hmaj]; simp only
    have : 0 ≤ τ ^ (-4 : ℝ) := Real.rpow_nonneg hτ0.le _
    have : 0 ≤ τ ^ (-2 : ℝ) := Real.rpow_nonneg hτ0.le _
    positivity
  refine ⟨Csq, Mfar, hCsq0, hMfar0, fun L hLmem hL => ?_⟩
  have hπ : (0 : ℝ) ≤ 1 / Real.pi := by positivity
  -- far integrand integrable on Ioi τ₀
  have hInt0 : IntegrableOn
      (fun τ => cosTransform (mirrorMode (Real.exp L) hL) τ ^ 2 * archKernel τ) (Set.Ioi 0) :=
    TheProof.arch_integrable (Real.exp L) hL (mirrorMode (Real.exp L) hL)
      (isWindow_mirrorMode (Real.exp L) hL)
  have hfarInt : IntegrableOn
      (fun τ => cosTransform (mirrorMode (Real.exp L) hL) τ ^ 2 * archKernel τ)
      (Set.Ioi TheProof.τ₀) :=
    hInt0.mono_set (Set.Ioi_subset_Ioi hτ₀0.le)
  have hCmaj_int : IntegrableOn (fun τ => Csq * maj τ) (Set.Ioi TheProof.τ₀) :=
    hmaj_int.const_mul Csq
  -- pointwise: ĝ_L²·k ≤ Csq·maj on Ioi τ₀
  have hpt : ∀ τ ∈ Set.Ioi TheProof.τ₀,
      cosTransform (mirrorMode (Real.exp L) hL) τ ^ 2 * archKernel τ ≤ Csq * maj τ := by
    intro τ hτ
    have hτ1 : (1 : ℝ) ≤ τ := le_trans hτ₀1 (le_of_lt hτ)
    have hτ0 : (0 : ℝ) < τ := lt_of_lt_of_le one_pos hτ1
    have hsq : cosTransform (mirrorMode (Real.exp L) hL) τ ^ 2 ≤ Csq / τ ^ 4 :=
      hdecay L hLmem hL τ hτ1
    have hbound : cosTransform (mirrorMode (Real.exp L) hL) τ ^ 2 * archKernel τ
        ≤ (Csq / τ ^ 4) * (C₀' + C₁' * τ ^ 2) := by
      calc cosTransform (mirrorMode (Real.exp L) hL) τ ^ 2 * archKernel τ
          ≤ cosTransform (mirrorMode (Real.exp L) hL) τ ^ 2 * |archKernel τ| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)
        _ ≤ (Csq / τ ^ 4) * (C₀' + C₁' * τ ^ 2) :=
            mul_le_mul hsq (hKabs τ hτ1) (abs_nonneg _) (by positivity)
    have hrw4 : τ ^ (-4 : ℝ) = 1 / τ ^ (4 : ℕ) := by
      rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hτ0.le, Real.rpow_natCast]; simp [one_div]
    have hrw2 : τ ^ (-2 : ℝ) = 1 / τ ^ (2 : ℕ) := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hτ0.le, Real.rpow_natCast]; simp [one_div]
    have heq : (Csq / τ ^ 4) * (C₀' + C₁' * τ ^ 2) = Csq * maj τ := by
      rw [hmaj]; simp only; rw [hrw4, hrw2]
      have hτ4 : (τ : ℝ) ^ 4 ≠ 0 := by positivity
      have hτ2 : (τ : ℝ) ^ 2 ≠ 0 := by positivity
      field_simp
    rw [← heq]; exact hbound
  have hMono : (∫ τ in Set.Ioi TheProof.τ₀,
        cosTransform (mirrorMode (Real.exp L) hL) τ ^ 2 * archKernel τ)
      ≤ ∫ τ in Set.Ioi TheProof.τ₀, Csq * maj τ :=
    setIntegral_mono_on hfarInt hCmaj_int measurableSet_Ioi hpt
  have hpull : (∫ τ in Set.Ioi TheProof.τ₀, Csq * maj τ)
      = Csq * ∫ τ in Set.Ioi TheProof.τ₀, maj τ :=
    MeasureTheory.integral_const_mul _ _
  calc (1 / Real.pi) * ∫ τ in Set.Ioi TheProof.τ₀,
          cosTransform (mirrorMode (Real.exp L) hL) τ ^ 2 * archKernel τ
      ≤ (1 / Real.pi) * (Csq * Mfar) := by
        apply mul_le_mul_of_nonneg_left _ hπ
        rw [hMfar, ← hpull]; exact hMono

end RiemannHypothesis.BumpWire
