import RiemannHypothesis.ZeroSideForm
import RiemannHypothesis.PairGramExpansion

/-!
# MixedWeilBridge — polarization of the zero-side explicit formula

For two compact smooth windows, the polarized Weil form is exactly the bilinear
zero-side form.  The only analytic point is summability of the mixed
zero sequence.  It is obtained without a positivity or Cauchy--Schwarz
assumption: polarize the three already-summable real square sequences for
`g₁ + g₂`, `g₁`, and `g₂` supplied by `Assembly.zeroSum_summable`.

Search before implementation: `zeroBilinear.*weilFormBilinear`,
`weilFormBilinear.*zeroBilinear`, `bilinear zero side`, `MellinIntegrable.*window`,
and `summable.*zeroBilinear` were searched across `SpherePacking/`, vendored
Mathlib, `ClassicalRH/`, `PrimeNumberTheoremAnd/`, `RiemannHypothesis/`, and
`RHClose/`.  No existing bridge or mixed-summability theorem was found.
This file stands on:

* `RiemannHypothesis/ZeroSideForm.lean` for `zeroForm_eq_weilForm`,
  `mellinWindow_add`, `zeroForm_add`, and the definitions;
* `RiemannHypothesis/Assembly.lean` (transitively imported) for
  `Assembly.zeroSum_summable`;
* `RiemannHypothesis/ExplicitFormulaWindows.lean` (transitively imported) for
  `zeroTransform_sq`;
* `RiemannHypothesis/PairGramExpansion.lean` for compact support and closure of
  the window class under addition.

No RH hypothesis, Weil positivity, or new axiom is used.
-/

namespace RHClose.MixedWeilBridge

open MeasureTheory
open RiemannHypothesis
open RiemannHypothesis.ExplicitFormulaWindows
open RiemannHypothesis.PairGramExpansion
open RiemannHypothesis.Xi

/-- A compact smooth window is Mellin-integrable at every complex parameter. -/
theorem mellinIntegrable_of_isWindow {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (ρ : ℂ) :
    MellinIntegrable g ρ := by
  unfold MellinIntegrable
  apply Continuous.integrable_of_hasCompactSupport
  · exact (Complex.continuous_ofReal.comp hg.smooth.continuous).mul (by fun_prop)
  · exact HasCompactSupport.mul_right
      ((isWindow_hasCompactSupport hg).comp_left (g := Complex.ofReal) Complex.ofReal_zero)

/-- Diagonal zero summability rewritten from `zeroTransform` to the square of
the Mellin root. -/
private theorem summable_zeroForm_term {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ}
    (hg : IsWindow x g) :
    Summable (fun ρ : XiZeros =>
      (xiDivisor ρ.val : ℝ) * (mellinWindow g ρ.val * mellinWindow g ρ.val).re) := by
  refine (Assembly.zeroSum_summable x hx g hg).congr (fun ρ => ?_)
  rw [zeroTransform_sq x g hg ρ.val, pow_two]

/-- Summability of the mixed zero-side sequence for two windows.
It is the polarization of three summable diagonal sequences, not a consequence
of positivity of the Weil form. -/
theorem summable_zeroBilinear_term {x : ℝ} (hx : 1 < x) {g₁ g₂ : ℝ → ℝ}
    (h₁ : IsWindow x g₁) (h₂ : IsWindow x g₂) :
    Summable (fun ρ : XiZeros =>
      (xiDivisor ρ.val : ℝ) * (mellinWindow g₁ ρ.val * mellinWindow g₂ ρ.val).re) := by
  have hsum : IsWindow x (g₁ + g₂) := by
    simpa using isWindow_pencil h₁ h₂ 1
  have hSsum := summable_zeroForm_term hx hsum
  have hS₁ := summable_zeroForm_term hx h₁
  have hS₂ := summable_zeroForm_term hx h₂
  have hterm : (fun ρ : XiZeros =>
      (xiDivisor ρ.val : ℝ) * (mellinWindow g₁ ρ.val * mellinWindow g₂ ρ.val).re)
      = fun ρ : XiZeros =>
          ((xiDivisor ρ.val : ℝ) *
              (mellinWindow (g₁ + g₂) ρ.val * mellinWindow (g₁ + g₂) ρ.val).re
            - (xiDivisor ρ.val : ℝ) *
              (mellinWindow g₁ ρ.val * mellinWindow g₁ ρ.val).re
            - (xiDivisor ρ.val : ℝ) *
              (mellinWindow g₂ ρ.val * mellinWindow g₂ ρ.val).re) / 2 := by
    funext ρ
    rw [mellinWindow_add (mellinIntegrable_of_isWindow h₁ ρ.val)
      (mellinIntegrable_of_isWindow h₂ ρ.val)]
    have hexp :
        (mellinWindow g₁ ρ.val + mellinWindow g₂ ρ.val) *
            (mellinWindow g₁ ρ.val + mellinWindow g₂ ρ.val)
          = mellinWindow g₁ ρ.val * mellinWindow g₁ ρ.val
            + mellinWindow g₁ ρ.val * mellinWindow g₂ ρ.val
            + mellinWindow g₂ ρ.val * mellinWindow g₁ ρ.val
            + mellinWindow g₂ ρ.val * mellinWindow g₂ ρ.val := by
      ring
    rw [hexp, Complex.add_re, Complex.add_re, Complex.add_re,
      mul_comm (mellinWindow g₂ ρ.val) (mellinWindow g₁ ρ.val)]
    ring
  rw [hterm]
  exact ((hSsum.sub hS₁).sub hS₂).div_const 2

/-- On compact smooth windows, polarization of the proved zero-side explicit
formula identifies the two bilinear forms exactly. -/
theorem weilFormBilinear_eq_zeroBilinear {x : ℝ} (hx : 1 < x)
    {g₁ g₂ : ℝ → ℝ} (h₁ : IsWindow x g₁) (h₂ : IsWindow x g₂) :
    PairGram.weilFormBilinear x g₁ g₂ = zeroBilinear g₁ g₂ := by
  have hsum : IsWindow x (g₁ + g₂) := by
    simpa using isWindow_pencil h₁ h₂ 1
  have hInt₁ : ∀ ρ : XiZeros, MellinIntegrable g₁ ρ.val :=
    fun ρ => mellinIntegrable_of_isWindow h₁ ρ.val
  have hInt₂ : ∀ ρ : XiZeros, MellinIntegrable g₂ ρ.val :=
    fun ρ => mellinIntegrable_of_isWindow h₂ ρ.val
  have hS₁ := summable_zeroForm_term hx h₁
  have hS₂ := summable_zeroForm_term hx h₂
  have hSB := summable_zeroBilinear_term hx h₁ h₂
  have hpolar := zeroForm_add hInt₁ hInt₂ hS₁ hS₂ hSB
  unfold PairGram.weilFormBilinear
  change (weilForm x (g₁ + g₂) - weilForm x g₁ - weilForm x g₂) / 2 =
    zeroBilinear g₁ g₂
  rw [← zeroForm_eq_weilForm x hx (g₁ + g₂) hsum,
    ← zeroForm_eq_weilForm x hx g₁ h₁,
    ← zeroForm_eq_weilForm x hx g₂ h₂,
    hpolar]
  ring

#print axioms RHClose.MixedWeilBridge.mellinIntegrable_of_isWindow
#print axioms RHClose.MixedWeilBridge.summable_zeroBilinear_term
#print axioms RHClose.MixedWeilBridge.weilFormBilinear_eq_zeroBilinear

end RHClose.MixedWeilBridge
