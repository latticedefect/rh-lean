import RiemannHypothesis.ZeroSideForm

/-!
# MixedMellinControl — a uniform Mellin bound controls the mixed zero form

For a compact smooth window `h`, this file first proves absolute summability of

```text
rho |-> xiDivisor(rho) * ‖mellinWindow h rho‖.
```

The proof specializes `GuinandWeil.mellinWindow_decay_uniform` to the critical strip and
uses `Hadamard.xiZeros_summable_divisor_inv_sq`, following the dyadic-majorant reduction in
`Assembly.zeroSum_summable_complex` but for one Mellin transform rather than an
autocorrelation transform.

It then proves that a uniform bound `‖mellinWindow g rho‖ <= epsilon` at every zeta zero
controls the actual mixed form `zeroBilinear g h`.  The summability of the mixed series is
derived from the same norm majorant; it is not assumed.

Search before implementation: `SpherePacking/`, vendored Mathlib,
`ClassicalRH/`, `PrimeNumberTheoremAnd/`, `RiemannHypothesis/`, and `RHClose/` were searched
for `Summable mellinWindow`, `mellinWindow Summable`, `uniform mellin`,
`divisor norm mellin`, `zeroBilinear bound`, `norm tsum`, and `tsum norm`.  No existing
single-transform or mixed-form theorem has these statements.  The exact reusable anchors
are `RiemannHypothesis.GuinandWeil.mellinWindow_decay_uniform`,
`RiemannHypothesis.Xi.xiZeros_summable_divisor_inv_sq`, `xiDivisor_nonneg`, and
`RiemannHypothesis.zeroBilinear`.
-/

set_option maxHeartbeats 800000
set_option maxRecDepth 2000

namespace RHClose.MixedMellinControl

open MeasureTheory
open RiemannHypothesis
open RiemannHypothesis.ExplicitFormulaWindows
open RiemannHypothesis.GuinandWeil
open RiemannHypothesis.Xi

/-- A compact smooth window has an absolutely summable divisor-weighted single Mellin
transform over the nontrivial zeros. -/
theorem summable_divisor_mul_norm_mellinWindow (x : ℝ) (hx : 1 < x)
    (h : ℝ → ℝ) (hh : IsWindow x h) :
    Summable (fun rho : XiZeros =>
      (xiDivisor rho.val : ℝ) * ‖mellinWindow h rho.val‖) := by
  obtain ⟨C, hC⟩ := mellinWindow_decay_uniform x hx h hh 0 1
  have hbound : ∀ rho : XiZeros,
      ‖mellinWindow h rho.val‖ ≤ C / ‖rho.val‖ ^ 2 := by
    intro rho
    obtain ⟨_, hre0, hre1⟩ := (xi_zero_iff rho.val).mp rho.property
    have hmem : rho.val.re ∈ Set.Icc (0 : ℝ) 1 := ⟨hre0.le, hre1.le⟩
    have hz : (rho.val.re : ℂ) + (rho.val.im : ℂ) * Complex.I = rho.val :=
      Complex.re_add_im rho.val
    have hstep := hC rho.val.re hmem rho.val.im
    rw [hz] at hstep
    have hCnn : 0 ≤ C := by
      have hnonneg : 0 ≤ C / (1 + rho.val.im ^ 2) :=
        le_trans (norm_nonneg _) hstep
      have hpos : (0 : ℝ) < 1 + rho.val.im ^ 2 := by positivity
      by_contra hneg
      push_neg at hneg
      exact absurd hnonneg (not_le.mpr (div_neg_of_neg_of_pos hneg hpos))
    have hnormsq : ‖rho.val‖ ^ 2 = rho.val.re ^ 2 + rho.val.im ^ 2 := by
      have hsquared := Complex.sq_norm_sub_sq_re rho.val
      linarith
    have hre_sq_le : rho.val.re ^ 2 ≤ 1 := by
      nlinarith [hre0, hre1]
    have hle : ‖rho.val‖ ^ 2 ≤ 1 + rho.val.im ^ 2 := by
      rw [hnormsq]
      linarith
    have hrho_ne : rho.val ≠ 0 := by
      intro hzero
      rw [hzero] at hre0
      simp at hre0
    have hnormpos : (0 : ℝ) < ‖rho.val‖ := norm_pos_iff.mpr hrho_ne
    have hposrho : (0 : ℝ) < ‖rho.val‖ ^ 2 := pow_pos hnormpos 2
    exact hstep.trans (div_le_div_of_nonneg_left hCnn hposrho hle)
  have hnonneg : ∀ rho : XiZeros,
      0 ≤ (xiDivisor rho.val : ℝ) * ‖mellinWindow h rho.val‖ := fun rho =>
    mul_nonneg (xiDivisor_nonneg rho.val) (norm_nonneg _)
  have hmajor : ∀ rho : XiZeros,
      (xiDivisor rho.val : ℝ) * ‖mellinWindow h rho.val‖
        ≤ C * ((xiDivisor rho.val : ℝ) / ‖rho.val‖ ^ 2) := by
    intro rho
    calc
      (xiDivisor rho.val : ℝ) * ‖mellinWindow h rho.val‖
          ≤ (xiDivisor rho.val : ℝ) * (C / ‖rho.val‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hbound rho) (xiDivisor_nonneg rho.val)
      _ = C * ((xiDivisor rho.val : ℝ) / ‖rho.val‖ ^ 2) := by ring
  exact Summable.of_nonneg_of_le hnonneg hmajor
    (xiZeros_summable_divisor_inv_sq.mul_left C)

/-- A uniform Mellin bound at every nontrivial zero controls the mixed zero-side form
against a fixed compact window.  Absolute summability of the mixed series is proved from
the displayed majorant. -/
theorem abs_zeroBilinear_le_of_uniform_mellin
    (x : ℝ) (hx : 1 < x) (h : ℝ → ℝ) (hh : IsWindow x h)
    (g : ℝ → ℝ) (epsilon : ℝ) (_hepsilon : 0 ≤ epsilon)
    (hg : ∀ rho : XiZeros, ‖mellinWindow g rho.val‖ ≤ epsilon) :
    |zeroBilinear g h| ≤ epsilon *
      ∑' rho : XiZeros, (xiDivisor rho.val : ℝ) * ‖mellinWindow h rho.val‖ := by
  let term : XiZeros → ℝ := fun rho =>
    (xiDivisor rho.val : ℝ) *
      (mellinWindow g rho.val * mellinWindow h rho.val).re
  let weight : XiZeros → ℝ := fun rho =>
    (xiDivisor rho.val : ℝ) * ‖mellinWindow h rho.val‖
  have hweight : Summable weight := by
    simpa only [weight] using summable_divisor_mul_norm_mellinWindow x hx h hh
  have hmajorSummable : Summable (fun rho => epsilon * weight rho) :=
    hweight.mul_left epsilon
  have htermBound : ∀ rho : XiZeros, ‖term rho‖ ≤ epsilon * weight rho := by
    intro rho
    have hdivisor : 0 ≤ (xiDivisor rho.val : ℝ) := xiDivisor_nonneg rho.val
    simp only [term, weight, Real.norm_eq_abs, abs_mul, abs_of_nonneg hdivisor]
    calc
      (xiDivisor rho.val : ℝ) *
          |(mellinWindow g rho.val * mellinWindow h rho.val).re|
          ≤ (xiDivisor rho.val : ℝ) *
              ‖mellinWindow g rho.val * mellinWindow h rho.val‖ :=
        mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hdivisor
      _ = (xiDivisor rho.val : ℝ) *
              (‖mellinWindow g rho.val‖ * ‖mellinWindow h rho.val‖) := by
        rw [norm_mul]
      _ ≤ (xiDivisor rho.val : ℝ) *
              (epsilon * ‖mellinWindow h rho.val‖) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hg rho) (norm_nonneg _)) hdivisor
      _ = epsilon *
              ((xiDivisor rho.val : ℝ) * ‖mellinWindow h rho.val‖) := by ring
  have hterm : Summable term :=
    Summable.of_norm_bounded hmajorSummable htermBound
  unfold zeroBilinear
  change |∑' rho : XiZeros, term rho| ≤ epsilon * ∑' rho : XiZeros, weight rho
  rw [← Real.norm_eq_abs]
  calc
    ‖∑' rho : XiZeros, term rho‖ ≤ ∑' rho : XiZeros, ‖term rho‖ :=
      norm_tsum_le_tsum_norm hterm.norm
    _ ≤ ∑' rho : XiZeros, epsilon * weight rho :=
      hterm.norm.tsum_le_tsum htermBound hmajorSummable
    _ = epsilon * ∑' rho : XiZeros, weight rho := tsum_mul_left

#print axioms RHClose.MixedMellinControl.summable_divisor_mul_norm_mellinWindow
#print axioms RHClose.MixedMellinControl.abs_zeroBilinear_le_of_uniform_mellin

end RHClose.MixedMellinControl
