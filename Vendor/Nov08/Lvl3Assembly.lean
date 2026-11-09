-- VENDORED from intake/raw/plans_2026-11-08/level_three/band_port/RiemannHypothesis/Assembly.lean@6bca1bb1 (whole file; commit 6bca1bb1, the thesis band reduction (sliced port), module Assembly): the module laid out at Gate A as Plans.Nov08.Lvl3Assembly, minus the
-- declarations frozen in [], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit50. Do not edit; regenerate.
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Vendor.Nov08.Lvl3ExplicitFormulaWindows
import Vendor.Nov08.Lvl3WeilForm

-- PORT (2026-11-08): the declarations of RiemannHypothesis.Assembly that the band theorems use (closure/band_closure.txt),
-- sliced from intake/raw/thesis_rh/lean_rh_final/RiemannHypothesis/Assembly.lean by band_port/slice.py.
set_option autoImplicit false
set_option relaxedAutoImplicit false
open Complex MeasureTheory
open RiemannHypothesis
open RiemannHypothesis.ExplicitFormulaWindows
open scoped ArithmeticFunction
namespace RiemannHypothesis.Assembly
/-- **Definitional bridge**: the driving multiplier IS the zero transform — the
transform of the autocorrelation `A_g` equals `zeroTransform g`. -/
lemma mellinWindow_autocorr_eq (g : ℝ → ℝ) (ρ : ℂ) :
    mellinWindow (autocorr g) ρ = zeroTransform g ρ := rfl
/-- **The autocorrelation of a window is a window at level `x²`** (even, smooth,
supported in `|t| ≤ log x = log(x²)/2`).  Feeds every leg that applies a corpus
lemma proved for `mellinWindow (·)` to the window `autocorr g`.

REMAINING: smoothness of `autocorr g` (convolution of a smooth compact-support
window with itself) and the support bound (`autocorr_eq_zero_of_window`, already
proved in `WeilForm.lean`, gives the support half). -/
lemma autocorr_isWindow (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) :
    IsWindow (x ^ 2) (autocorr g) := by
  have hx0 : 0 < x := by linarith
  have hlog2 : Real.log (x ^ 2) = 2 * Real.log x := by
    rw [sq, Real.log_mul hx0.ne' hx0.ne']; ring
  have hgc : HasCompactSupport g := by
    refine HasCompactSupport.intro (isCompact_Icc
      (a := -(Real.log x / 2)) (b := Real.log x / 2)) ?_
    intro w hw
    have habs : Real.log x / 2 < |w| := by
      rcases abs_cases w with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        · simp only [Set.mem_Icc, not_and_or, not_le] at hw
          rcases hw with h | h <;> [skip; skip] <;> rw [h1] <;> linarith
    exact hg.support w habs
  have hloc : MeasureTheory.LocallyIntegrable g := hg.smooth.continuous.locallyIntegrable
  have hgS : ContDiff ℝ (⊤ : ℕ∞) g := hg.smooth
  have hconvDiff : ContDiff ℝ (⊤ : ℕ∞)
      (MeasureTheory.convolution g g (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume) :=
    HasCompactSupport.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hgc hloc hgS
  have heq : MeasureTheory.convolution g g (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume
      = autocorr g := by
    funext t
    have step1 : (∫ w : ℝ, g w * g (t - w)) = ∫ w : ℝ, g w * g (w - t) := by
      congr 1
      funext w
      have hev : g (t - w) = g (w - t) := by
        rw [show t - w = -(w - t) by ring, hg.even (w - t)]
      rw [hev]
    have step2 : (∫ w : ℝ, g w * g (w - t)) = ∫ w : ℝ, g w * g (w + t) := by
      calc (∫ w : ℝ, g w * g (w - t))
          = ∫ w : ℝ, g (w + t) * g (w + t - t) :=
            (MeasureTheory.integral_add_right_eq_self (fun w => g w * g (w - t)) t).symm
        _ = ∫ w : ℝ, g w * g (w + t) := by
            congr 1; funext w; rw [add_sub_cancel_right, mul_comm]
    show MeasureTheory.convolution g g (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t
        = autocorr g t
    rw [MeasureTheory.convolution_mul, step1, step2]
    rfl
  rw [heq] at hconvDiff
  refine ⟨hconvDiff, autocorr_neg g, ?_⟩
  intro w hw
  rw [hlog2] at hw
  have hw' : Real.log x < |w| := by linarith
  exact autocorr_eq_zero_of_window x hx g hg w hw'
section PrivateBricks
open scoped ArithmeticFunction
end PrivateBricks
section LegCBricks
end LegCBricks
end RiemannHypothesis.Assembly
