import RiemannHypothesis.Payment

/-!
# The shape constants the carrier swap exists for — EXPLICIT, no `∃ C`

`Payment.mirrorBump` is now a `SmoothTaper` (`TaperCore.lean`): its value is an
explicit `Real.smoothTransition` product, not a `Classical.choice` witness. This
file cashes that in with the quantitative facts `ContDiffBump` could never give,
and gives them as LITERAL constants (the `KnifeT2Pow` trap — an `∃ C` that no
downstream arithmetic can consume — is avoided by construction here).

* `SmoothTaper.eqOn_right` / `eqOn_left` — off the far side, ONE factor is
  identically `1`, so the taper IS a single `smoothTransition` there.
* `SmoothTaper.deriv_nonpos_right` / `deriv_nonneg_left` — the taper is
  monotone on each half-line. `Real.smoothTransition.monotone` (Mathlib) is what
  `ContDiffBump` never had.
* `SmoothTaper.deriv_eq_zero_of_lt_abs` — the derivative dies outside `[-rOut, rOut]`.
* **`SmoothTaper.integral_abs_deriv : ∫ |β′| = 2`** — the total variation,
  EXACTLY `2`, no unknown sup-norm anywhere. This is the shape constant.
* `Payment.integral_mirrorBump_le : ∫ β ≤ log x` — the taper's mass.
* **`Payment.integral_abs_deriv_mirrorMode_le`** — the mirror mode's first
  derivative in `L¹`, with a closed-form bound in `L = log x`:
  `‖d′‖₁ ≤ (L/2)·sinh(L/4) + 2·cosh(L/4)`.

## Rebuild-rule audit

Stands on `RiemannHypothesis/TaperCore.lean` (itself standing on the corpus's
`SpherePacking/ForMathlib/RadialSchwartz/Cutoff.lean` and Mathlib's
`SmoothTransition.lean`), plus Mathlib's `Analysis/Calculus/Deriv/Slope.lean`
(`Monotone.deriv_nonneg`) and `MeasureTheory/Integral/FundThmCalculus.lean`
(`intervalIntegral.integral_eq_sub_of_hasDerivAt`). Searched the packing corpus
for a total-variation / `∫|f′|` reduction: `variation`, `integral_abs_deriv`,
`totalVariation`, `BoundedVariation` — hits only in
`Dim24/.../PermI56ChangeOfVariables.lean`, `Dim24/.../PermJ5ChangeOfVariables.lean`,
`Integration/InvChangeOfVariables.lean`, `Dim8/.../IntegralEstimates/{I1,I5}.lean`,
all of which are substitution/change-of-variables files with no variation
content. No corpus file carries this; it is built here from FTC.
-/

namespace RiemannHypothesis

open MeasureTheory Metric Set

namespace SmoothTaper

variable (f : SmoothTaper)

/-! ## One-sided formulas: off the far edge only one factor moves -/

/-- To the right of `−rIn` the LEFT factor is pinned at `1`, so the taper is a
single `smoothTransition`. -/
theorem eqOn_right :
    EqOn f (fun v => Real.smoothTransition ((f.rOut - v) / f.width)) (Ioi (-f.rIn)) := by
  intro v hv
  have hv' : -f.rIn < v := hv
  have hw := f.width_pos
  have hwv : f.width = f.rOut - f.rIn := rfl
  rw [SmoothTaper.apply,
    Real.smoothTransition.one_of_one_le (x := (f.rOut + v) / f.width)
      (by rw [le_div_iff₀ hw, hwv]; linarith), mul_one]

/-- To the left of `rIn` the RIGHT factor is pinned at `1`. -/
theorem eqOn_left :
    EqOn f (fun v => Real.smoothTransition ((f.rOut + v) / f.width)) (Iio f.rIn) := by
  intro v hv
  have hv' : v < f.rIn := hv
  have hw := f.width_pos
  have hwv : f.width = f.rOut - f.rIn := rfl
  rw [SmoothTaper.apply,
    Real.smoothTransition.one_of_one_le (x := (f.rOut - v) / f.width)
      (by rw [le_div_iff₀ hw, hwv]; linarith), one_mul]

/-! ## Monotonicity on each half-line — the fact `ContDiffBump` never had -/

theorem deriv_nonpos_right {w : ℝ} (hw : -f.rIn < w) : deriv f w ≤ 0 := by
  have hwid := f.width_pos
  have hev : (f : ℝ → ℝ) =ᶠ[nhds w] fun v => Real.smoothTransition ((f.rOut - v) / f.width) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hw) f.eqOn_right
  have hφ : HasDerivAt (fun v : ℝ => (f.rOut - v) / f.width) (-(1 / f.width)) w := by
    have h1 : HasDerivAt (fun v : ℝ => f.rOut - v) (-1 : ℝ) w := by
      simpa using (hasDerivAt_const w f.rOut).sub (hasDerivAt_id w)
    simpa [neg_div] using h1.div_const f.width
  have hT : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition ((f.rOut - w) / f.width)) ((f.rOut - w) / f.width) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) _).hasDerivAt
  have hcomp0 := hT.comp w hφ
  have hcomp : HasDerivAt (fun v : ℝ => Real.smoothTransition ((f.rOut - v) / f.width))
      (deriv Real.smoothTransition ((f.rOut - w) / f.width) * -(1 / f.width)) w := hcomp0
  rw [hev.deriv_eq, hcomp.deriv]
  have hTpos : 0 ≤ deriv Real.smoothTransition ((f.rOut - w) / f.width) :=
    Real.smoothTransition.monotone.deriv_nonneg
  have hinv : 0 ≤ 1 / f.width := le_of_lt (div_pos one_pos hwid)
  nlinarith [mul_nonneg hTpos hinv]

theorem deriv_nonneg_left {w : ℝ} (hw : w < f.rIn) : 0 ≤ deriv f w := by
  have hwid := f.width_pos
  have hev : (f : ℝ → ℝ) =ᶠ[nhds w] fun v => Real.smoothTransition ((f.rOut + v) / f.width) :=
    Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds hw) f.eqOn_left
  have hφ : HasDerivAt (fun v : ℝ => (f.rOut + v) / f.width) (1 / f.width) w := by
    have h1 : HasDerivAt (fun v : ℝ => f.rOut + v) (1 : ℝ) w := by
      simpa using (hasDerivAt_const w f.rOut).add (hasDerivAt_id w)
    simpa using h1.div_const f.width
  have hT : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition ((f.rOut + w) / f.width)) ((f.rOut + w) / f.width) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) _).hasDerivAt
  have hcomp0 := hT.comp w hφ
  have hcomp : HasDerivAt (fun v : ℝ => Real.smoothTransition ((f.rOut + v) / f.width))
      (deriv Real.smoothTransition ((f.rOut + w) / f.width) * (1 / f.width)) w := hcomp0
  rw [hev.deriv_eq, hcomp.deriv]
  have hTpos : 0 ≤ deriv Real.smoothTransition ((f.rOut + w) / f.width) :=
    Real.smoothTransition.monotone.deriv_nonneg
  have hinv : 0 ≤ 1 / f.width := le_of_lt (div_pos one_pos hwid)
  exact mul_nonneg hTpos hinv

/-! ## Analytic housekeeping -/

theorem differentiable : Differentiable ℝ (f : ℝ → ℝ) :=
  (f.contDiff (n := 1)).differentiable (by norm_num)

theorem continuous_deriv : Continuous (deriv (f : ℝ → ℝ)) :=
  (f.contDiff (n := (⊤ : ℕ∞))).continuous_deriv (by exact_mod_cast le_top)

theorem deriv_eq_zero_of_lt_abs {w : ℝ} (hw : f.rOut < |w|) : deriv f w = 0 := by
  have hopen : IsOpen {v : ℝ | f.rOut < |v|} := isOpen_lt continuous_const continuous_abs
  have hev : (f : ℝ → ℝ) =ᶠ[nhds w] fun _ => (0 : ℝ) := by
    refine Filter.eventuallyEq_of_mem (hopen.mem_nhds hw) fun v hv => ?_
    exact f.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact le_of_lt hv)
  rw [hev.deriv_eq, deriv_const]

theorem hasCompactSupport_deriv : HasCompactSupport (deriv (f : ℝ → ℝ)) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -f.rOut) (b := f.rOut)) fun w hw => ?_
  refine f.deriv_eq_zero_of_lt_abs ?_
  rw [mem_Icc, not_and_or, not_le, not_le] at hw
  rcases hw with h | h
  · have hw0 : w < 0 := by linarith [f.rOut_pos]
    rw [abs_of_neg hw0]; linarith
  · have hw0 : 0 < w := by linarith [f.rOut_pos]
    rw [abs_of_pos hw0]; exact h

theorem integrable_abs_deriv : Integrable (fun w => |deriv (f : ℝ → ℝ) w|) :=
  (f.continuous_deriv.integrable_of_hasCompactSupport f.hasCompactSupport_deriv).abs

theorem apply_zero : f 0 = 1 :=
  f.one_of_mem_closedBall (by simp [mem_closedBall, f.rIn_pos.le])

theorem apply_rOut : f f.rOut = 0 :=
  f.zero_of_le_dist (by rw [Real.dist_eq, sub_zero, abs_of_pos f.rOut_pos])

theorem apply_neg_rOut : f (-f.rOut) = 0 :=
  f.zero_of_le_dist (by rw [Real.dist_eq, sub_zero, abs_of_neg (neg_neg_iff_pos.mpr f.rOut_pos),
    neg_neg])

/-! ## THE SHAPE CONSTANT: the taper's total variation is EXACTLY `2` -/

/-- **`∫ |β′| = 2`, exactly.** The taper rises `0 → 1` once and falls `1 → 0`
once, monotonically on each side (`deriv_nonneg_left` / `deriv_nonpos_right`), so
its total variation is the literal constant `2` — no `sup ‖β′‖` enters anywhere.
This is the estimate `Payment.mirrorBump` could not carry as a `ContDiffBump`. -/
theorem integral_abs_deriv : (∫ w, |deriv (f : ℝ → ℝ) w|) = 2 := by
  have hR := f.rOut_pos
  have hdiff := f.differentiable
  have hcont := f.continuous_deriv
  -- the whole-line integral is the integral over `[-rOut, rOut]`
  have hsupp : ∀ w ∉ Icc (-f.rOut) f.rOut, |deriv (f : ℝ → ℝ) w| = 0 := by
    intro w hw
    rw [abs_eq_zero]
    refine f.deriv_eq_zero_of_lt_abs ?_
    rw [mem_Icc, not_and_or, not_le, not_le] at hw
    rcases hw with h | h
    · have hw0 : w < 0 := by linarith
      rw [abs_of_neg hw0]; linarith
    · have hw0 : 0 < w := by linarith
      rw [abs_of_pos hw0]; exact h
  have hset : (∫ w in Icc (-f.rOut) f.rOut, |deriv (f : ℝ → ℝ) w|)
      = ∫ w, |deriv (f : ℝ → ℝ) w| :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hsupp
  have hIcc : (∫ w in Icc (-f.rOut) f.rOut, |deriv (f : ℝ → ℝ) w|)
      = ∫ w in (-f.rOut)..f.rOut, |deriv (f : ℝ → ℝ) w| := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le (by linarith)]
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun w => |deriv (f : ℝ → ℝ) w|) volume a b :=
    fun a b => (hcont.abs).intervalIntegrable a b
  have hintd : ∀ a b : ℝ, IntervalIntegrable (deriv (f : ℝ → ℝ)) volume a b :=
    fun a b => hcont.intervalIntegrable a b
  have hsplit : (∫ w in (-f.rOut)..f.rOut, |deriv (f : ℝ → ℝ) w|)
      = (∫ w in (-f.rOut)..(0 : ℝ), |deriv (f : ℝ → ℝ) w|)
        + ∫ w in (0 : ℝ)..f.rOut, |deriv (f : ℝ → ℝ) w| :=
    (intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)).symm
  -- the left half: `β′ ≥ 0`, so `∫ |β′| = β 0 − β(−rOut) = 1`
  have hleft : (∫ w in (-f.rOut)..(0 : ℝ), |deriv (f : ℝ → ℝ) w|) = 1 := by
    have hcongr : (∫ w in (-f.rOut)..(0 : ℝ), |deriv (f : ℝ → ℝ) w|)
        = ∫ w in (-f.rOut)..(0 : ℝ), deriv (f : ℝ → ℝ) w := by
      refine intervalIntegral.integral_congr fun w hw => ?_
      rw [uIcc_of_le (by linarith)] at hw
      exact abs_of_nonneg (f.deriv_nonneg_left (by linarith [hw.2, f.rIn_pos]))
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun w _ => (hdiff w).hasDerivAt) (hintd _ _), f.apply_zero, f.apply_neg_rOut, sub_zero]
  -- the right half: `β′ ≤ 0`, so `∫ |β′| = β 0 − β(rOut) = 1`
  have hright : (∫ w in (0 : ℝ)..f.rOut, |deriv (f : ℝ → ℝ) w|) = 1 := by
    have hcongr : (∫ w in (0 : ℝ)..f.rOut, |deriv (f : ℝ → ℝ) w|)
        = ∫ w in (0 : ℝ)..f.rOut, -deriv (f : ℝ → ℝ) w := by
      refine intervalIntegral.integral_congr fun w hw => ?_
      rw [uIcc_of_le (by linarith)] at hw
      exact abs_of_nonpos (f.deriv_nonpos_right (by linarith [hw.1, f.rIn_pos]))
    rw [hcongr, intervalIntegral.integral_neg, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun w _ => (hdiff w).hasDerivAt) (hintd _ _), f.apply_zero, f.apply_rOut]
    ring
  rw [← hset, hIcc, hsplit, hleft, hright]
  norm_num

end SmoothTaper

/-! ## The mirror mode's `L¹` derivative bound — a CLOSED FORM in `L = log x`

`d(w) = cosh(w/2)·β(w)` with `β = mirrorBump x hx`, `rOut = L/2`. Leibniz gives
`d′ = ½·sinh(w/2)·β + cosh(w/2)·β′`, and both pieces are now bounded by literal
constants: the first by `sinh(L/4)` on the support (`β ≤ 1`, support width `L`),
the second by `cosh(L/4)·∫|β′| = 2·cosh(L/4)` — the taper's total variation.
Nothing here is an `∃ C`. -/

/-- The indicator of a bounded interval is integrable (the majorant's first
piece). -/
theorem integrable_indicator_Icc_one (R : ℝ) :
    MeasureTheory.Integrable (Set.indicator (Set.Icc (-R) R) fun _ => (1 : ℝ)) := by
  rw [MeasureTheory.integrable_indicator_iff measurableSet_Icc]
  refine MeasureTheory.integrableOn_const ?_ (by finiteness)
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_ne_top

namespace Payment

open RiemannHypothesis.SmoothTaper

variable (x : ℝ) (hx : 1 < x)

/-- Leibniz for the mirror mode against the taper. -/
theorem hasDerivAt_mirrorMode (w : ℝ) :
    HasDerivAt (mirrorMode x hx)
      (Real.sinh (w / 2) * (1 / 2) * mirrorBump x hx w
        + Real.cosh (w / 2) * deriv (mirrorBump x hx : ℝ → ℝ) w) w := by
  have h1 : HasDerivAt (fun v : ℝ => v / 2) (1 / 2 : ℝ) w := by
    simpa using (hasDerivAt_id w).div_const 2
  have hc0 := (Real.hasDerivAt_cosh (w / 2)).comp w h1
  have hc : HasDerivAt (fun v : ℝ => Real.cosh (v / 2)) (Real.sinh (w / 2) * (1 / 2)) w := hc0
  have hb : HasDerivAt (mirrorBump x hx : ℝ → ℝ)
      (deriv (mirrorBump x hx : ℝ → ℝ) w) w :=
    ((mirrorBump x hx).differentiable w).hasDerivAt
  exact hc.mul hb

/-- The mirror mode's derivative, in closed form. -/
theorem deriv_mirrorMode (w : ℝ) :
    deriv (mirrorMode x hx) w
      = Real.sinh (w / 2) * (1 / 2) * mirrorBump x hx w
        + Real.cosh (w / 2) * deriv (mirrorBump x hx : ℝ → ℝ) w :=
  (hasDerivAt_mirrorMode x hx w).deriv

/-- The taper vanishes strictly outside the box, and so does its derivative. -/
theorem mirrorBump_eq_zero_of_lt_abs {w : ℝ} (hw : Real.log x / 2 < |w|) :
    mirrorBump x hx w = 0 :=
  (mirrorBump x hx).zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hw.le)

theorem deriv_mirrorBump_eq_zero_of_lt_abs {w : ℝ} (hw : Real.log x / 2 < |w|) :
    deriv (mirrorBump x hx : ℝ → ℝ) w = 0 :=
  (mirrorBump x hx).deriv_eq_zero_of_lt_abs hw

/-- The derivative is continuous with support in the box, hence `|d′|` is
integrable. -/
theorem integrable_abs_deriv_mirrorMode :
    MeasureTheory.Integrable (fun w => |deriv (mirrorMode x hx) w|) := by
  have hcont : Continuous fun w : ℝ => deriv (mirrorMode x hx) w := by
    have : (fun w : ℝ => deriv (mirrorMode x hx) w)
        = fun w : ℝ => Real.sinh (w / 2) * (1 / 2) * mirrorBump x hx w
          + Real.cosh (w / 2) * deriv (mirrorBump x hx : ℝ → ℝ) w := by
      funext w; exact deriv_mirrorMode x hx w
    rw [this]
    exact (((Real.continuous_sinh.comp (continuous_id.div_const 2)).mul continuous_const).mul
      (mirrorBump x hx).continuous).add
      ((Real.continuous_cosh.comp (continuous_id.div_const 2)).mul
        (mirrorBump x hx).continuous_deriv)
  have hcs : HasCompactSupport fun w : ℝ => deriv (mirrorMode x hx) w := by
    refine HasCompactSupport.intro
      (isCompact_Icc (a := -(Real.log x / 2)) (b := Real.log x / 2)) fun w hw => ?_
    have habs : Real.log x / 2 < |w| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hw
      rcases hw with h | h
      · have hw0 : w < 0 := by
          have := Real.log_pos hx; linarith
        rw [abs_of_neg hw0]; linarith
      · have hw0 : 0 < w := by
          have := Real.log_pos hx; linarith
        rw [abs_of_pos hw0]; exact h
    rw [deriv_mirrorMode x hx w, mirrorBump_eq_zero_of_lt_abs x hx habs,
      deriv_mirrorBump_eq_zero_of_lt_abs x hx habs]
    ring
  exact (hcont.integrable_of_hasCompactSupport hcs).abs

/-- **THE MIRROR SHAPE CONSTANT.** With `L = log x`, the mirror mode's
derivative has `L¹` norm at most `(L/2)·sinh(L/4) + 2·cosh(L/4)` — an explicit
closed form, the direct payoff of the taper carrier (`ContDiffBump` gave no
bound at any order). -/
theorem integral_abs_deriv_mirrorMode_le :
    (∫ w, |deriv (mirrorMode x hx) w|)
      ≤ (Real.log x / 2) * Real.sinh (Real.log x / 4)
        + 2 * Real.cosh (Real.log x / 4) := by
  set R : ℝ := Real.log x / 2 with hR
  have hL : 0 < Real.log x := Real.log_pos hx
  have hRpos : 0 < R := by rw [hR]; linarith
  have hRO : (mirrorBump x hx).rOut = R := rfl
  -- the majorant
  set M : ℝ → ℝ := fun w => Real.sinh (R / 2) * (1 / 2) *
      Set.indicator (Set.Icc (-R) R) (fun _ => (1 : ℝ)) w
    + Real.cosh (R / 2) * |deriv (mirrorBump x hx : ℝ → ℝ) w| with hM
  have hMint : MeasureTheory.Integrable M := by
    refine MeasureTheory.Integrable.add ?_ ?_
    · exact (integrable_indicator_Icc_one R).const_mul _
    · exact ((mirrorBump x hx).integrable_abs_deriv).const_mul _
  -- pointwise domination
  have hpt : ∀ w, |deriv (mirrorMode x hx) w| ≤ M w := by
    intro w
    rw [deriv_mirrorMode x hx w, hM]
    refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
    · by_cases hw : |w| ≤ R
      · rw [Set.indicator_of_mem (by rw [Set.mem_Icc]; exact abs_le.mp hw) (fun _ => (1 : ℝ))]
        rw [abs_mul, abs_mul, Real.abs_sinh]
        have h1 : Real.sinh |w / 2| ≤ Real.sinh (R / 2) := by
          refine Real.sinh_le_sinh.mpr ?_
          rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
          exact div_le_div_of_nonneg_right hw (by norm_num)
        have h2 : |mirrorBump x hx w| ≤ 1 := by
          rw [abs_of_nonneg (mirrorBump x hx).nonneg]
          exact (mirrorBump x hx).le_one
        have h3 : |(1 : ℝ) / 2| = 1 / 2 := by norm_num
        rw [h3]
        have hs0 : 0 ≤ Real.sinh |w / 2| := Real.sinh_nonneg_iff.mpr (abs_nonneg _)
        nlinarith [Real.sinh_nonneg_iff.mpr (le_of_lt (by linarith : (0:ℝ) < R / 2)),
          abs_nonneg (mirrorBump x hx w)]
      · push_neg at hw
        rw [mirrorBump_eq_zero_of_lt_abs x hx hw]
        simp only [mul_zero, abs_zero]
        have : 0 ≤ Real.sinh (R / 2) * (1 / 2) *
            Set.indicator (Set.Icc (-R) R) (fun _ => (1 : ℝ)) w := by
          refine mul_nonneg (mul_nonneg ?_ (by norm_num)) ?_
          · exact Real.sinh_nonneg_iff.mpr (by linarith)
          · exact Set.indicator_nonneg (fun _ _ => zero_le_one) w
        exact this
    · by_cases hw : |w| ≤ R
      · rw [abs_mul, abs_of_nonneg (Real.cosh_pos _).le]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        refine Real.cosh_le_cosh.mpr ?_
        rw [abs_div, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2),
          abs_of_pos (by linarith : (0:ℝ) < R)]
        exact div_le_div_of_nonneg_right hw (by norm_num)
      · push_neg at hw
        rw [deriv_mirrorBump_eq_zero_of_lt_abs x hx hw]
        simp
  -- integrate the majorant
  have hMval : (∫ w, M w) = R * Real.sinh (R / 2) + 2 * Real.cosh (R / 2) := by
    rw [hM]
    rw [MeasureTheory.integral_add ((integrable_indicator_Icc_one R).const_mul _)
      (((mirrorBump x hx).integrable_abs_deriv).const_mul _)]
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      (mirrorBump x hx).integral_abs_deriv]
    have hind : (∫ w, Set.indicator (Set.Icc (-R) R) (fun _ => (1 : ℝ)) w) = 2 * R := by
      rw [MeasureTheory.integral_indicator measurableSet_Icc,
        MeasureTheory.setIntegral_const, Real.volume_real_Icc_of_le (by linarith)]
      simp only [smul_eq_mul, mul_one]
      ring
    rw [hind]
    ring
  calc (∫ w, |deriv (mirrorMode x hx) w|)
      ≤ ∫ w, M w :=
        MeasureTheory.integral_mono (integrable_abs_deriv_mirrorMode x hx) hMint hpt
    _ = R * Real.sinh (R / 2) + 2 * Real.cosh (R / 2) := hMval
    _ = (Real.log x / 2) * Real.sinh (Real.log x / 4)
          + 2 * Real.cosh (Real.log x / 4) := by
        have hhalf : R / 2 = Real.log x / 4 := by rw [hR]; ring
        rw [hhalf, hR]

end Payment

/-! ## The shape in consumable form: an EXPLICIT `τ`-decay for the mirror mode

One integration by parts (`MeasureTheory.integral_mul_deriv_eq_deriv_mul`, the
same engine as `BumpWire.cosTransform_le_secondDeriv_L1`'s first half) turns the
`L¹` derivative bound into a decay rate for `ĝ`. Unlike the `1/τ²` form, whose
constant `∫|g″|` is only ever an `∃ C` for the mirror family
(`BumpDev.mirror_secondDeriv_L1_uniform`, proved by compactness), THIS constant
is a closed form in `L = log x`. -/

/-- **First-order transform decay**: `|ĝ(τ)| ≤ ‖g′‖₁ / τ` for any window. -/
theorem cosTransform_le_deriv_L1 (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g)
    {τ : ℝ} (hτ : 0 < τ) :
    |cosTransform g τ| ≤ (∫ w, |deriv g w|) / τ := by
  have hτne : τ ≠ 0 := ne_of_gt hτ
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
  have hcs : ∀ f : ℝ → ℝ, (∀ w, Real.log x / 2 < |w| → f w = 0) → HasCompactSupport f := by
    intro f hf
    refine HasCompactSupport.intro
      (isCompact_Icc (a := -(Real.log x / 2)) (b := Real.log x / 2)) fun w hw => hf w ?_
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hw
    rcases hw with h | h
    · have hw0 : w < 0 := by linarith
      rw [abs_of_neg hw0]; linarith
    · have hw0 : 0 < w := by linarith
      rw [abs_of_pos hw0]; exact h
  have hpair := contDiff_infty_iff_deriv.mp hg.smooth
  have hdiff : Differentiable ℝ g := hpair.1
  have hsmooth' := hpair.2
  have hCint : MeasureTheory.Integrable (fun w => |deriv g w|) :=
    (hsmooth'.continuous.integrable_of_hasCompactSupport (hcs _ hzero')).abs
  have hcsin : Continuous fun w : ℝ => Real.sin (τ * w) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hccos : Continuous fun w : ℝ => Real.cos (τ * w) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hinner : ∀ w : ℝ, HasDerivAt (fun w : ℝ => τ * w) τ w := by
    intro w; simpa using (hasDerivAt_id w).const_mul τ
  have hv1 : ∀ w : ℝ, HasDerivAt (fun w => Real.sin (τ * w) / τ) (Real.cos (τ * w)) w := by
    intro w
    have hsin : HasDerivAt (fun w : ℝ => Real.sin (τ * w)) (Real.cos (τ * w) * τ) w :=
      (Real.hasDerivAt_sin (τ * w)).comp w (hinner w)
    have h := hsin.div_const τ
    convert h using 1
    field_simp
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
  have hint1 : MeasureTheory.Integrable (g * fun w => Real.cos (τ * w)) :=
    (hgc.mul hccos).integrable_of_hasCompactSupport ((hcs g hzero).mul_right)
  have hint1' : MeasureTheory.Integrable (deriv g * fun w => Real.sin (τ * w) / τ) :=
    ((hsmooth'.continuous).mul (hcsin.div_const τ)).integrable_of_hasCompactSupport
      ((hcs _ hzero').mul_right)
  have hIBP1 := MeasureTheory.integral_mul_deriv_eq_deriv_mul
    (u := g) (v := fun w => Real.sin (τ * w) / τ)
    (u' := deriv g) (v' := fun w => Real.cos (τ * w))
    (fun w => (hdiff w).hasDerivAt) hv1 hint1 hint1'
    (htend g _ hzero).1 (htend g _ hzero).2
  have h1 : (∫ w, g w * Real.cos (τ * w)) = -∫ w, deriv g w * (Real.sin (τ * w) / τ) := by
    simpa only [sub_self, zero_sub] using hIBP1
  have hbnd : |∫ w, deriv g w * Real.sin (τ * w)| ≤ ∫ w, |deriv g w| := by
    calc |∫ w, deriv g w * Real.sin (τ * w)|
        ≤ ∫ w, |deriv g w * Real.sin (τ * w)| := MeasureTheory.abs_integral_le_integral_abs
      _ ≤ ∫ w, |deriv g w| := by
          refine MeasureTheory.integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun w => abs_nonneg _) hCint
            (Filter.Eventually.of_forall fun w => ?_)
          show |deriv g w * Real.sin (τ * w)| ≤ |deriv g w|
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have hkey : cosTransform g τ = -((∫ w, deriv g w * Real.sin (τ * w)) / τ) := by
    have e2 : (∫ w, deriv g w * (Real.sin (τ * w) / τ))
        = (∫ w, deriv g w * Real.sin (τ * w)) / τ := by
      rw [← MeasureTheory.integral_div]
      congr 1; funext w; ring
    show (∫ w, g w * Real.cos (τ * w)) = _
    rw [h1, e2]
  rw [hkey, abs_neg, abs_div, abs_of_pos hτ]
  gcongr

namespace Payment

/-- **THE CONSUMABLE SHAPE BOUND.** The mirror mode's cosine transform decays
like `1/τ` with an EXPLICIT constant in `L = log x`:
`|d̂(τ)| ≤ ((L/2)·sinh(L/4) + 2·cosh(L/4)) / τ`. No `∃ C` anywhere in the chain —
the only inputs are `SmoothTaper.integral_abs_deriv` (`∫|β′| = 2`, exact) and
hyperbolic monotonicity. Impossible for the `ContDiffBump` carrier. -/
theorem abs_cosTransform_mirrorMode_le (x : ℝ) (hx : 1 < x) {τ : ℝ} (hτ : 0 < τ) :
    |cosTransform (mirrorMode x hx) τ|
      ≤ ((Real.log x / 2) * Real.sinh (Real.log x / 4)
          + 2 * Real.cosh (Real.log x / 4)) / τ := by
  refine le_trans (cosTransform_le_deriv_L1 x hx (mirrorMode x hx) (isWindow_mirrorMode x hx) hτ)
    ?_
  have := integral_abs_deriv_mirrorMode_le x hx
  gcongr

end Payment

end RiemannHypothesis
