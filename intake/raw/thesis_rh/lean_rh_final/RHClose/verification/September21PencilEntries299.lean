import RHClose.MonoMoments
import RHClose.verification.September21DirichletKernel299
import RiemannHypothesis.BandKernel

/-!
Every entry of the `(1, 2.99]` pencil, explicitly.

Three pieces that were never joined:

* `MatrixBlock.blockMat_eq` — the entries through the moments `monoCosh`,
  `monoCos` and the collapsed multiplier;
* `RHClose.MonoMoments` — closed recurrences for both moments
  (`monoCosh_zero/succ`, `monoCos_zero/succ/at_zero`), making them elementary
  in `sinh(a/2)`, `cosh(a/2)`, `sin(aτ)`, `cos(aτ)`. This module is imported
  by nothing else in the tree;
* `September21DirichletKernel299` — at `x = 2.99` the prime leg of the
  multiplier is the single cosine `(log 2/√2)·cos(τ log 2)`.

Together the pencil entries contain no unevaluated special function: the only
remaining analytic object is `archKernel`, which has a proved nonnegative
series (`LevyEnergy.archKernel_series`, `termK_nonneg`, `summable_termK`) with
a proved majorant at `τ = 45` (`BandHypotheses299.termK_45_le`).

This file performs the substitution. It certifies no numeral.
-/

namespace RHClose.Verification.PencilEntries299

open MeasureTheory
open RiemannHypothesis RiemannHypothesis.MatrixBlock RiemannHypothesis.BandKernel
open RiemannHypothesis.WindowL2
open RHClose.Verification.DirichletKernel299

noncomputable section

/-- **The pencil entries at `x = 2.99`, with the prime leg explicit.** -/
theorem blockMat_299_eq {a : ℝ} (J : ℕ) (j k : Fin J) :
    blockMat (299 / 100 : ℝ) T₀ a J j k =
      2 * monoCosh a j * monoCosh a k +
        StabilityBand.farFloor (299 / 100 : ℝ) T₀ * gram a J j k +
        (1 / Real.pi) * ∫ τ in Set.Ioc (0 : ℝ) T₀,
          monoCos a j τ * monoCos a k τ *
            ((archKernel τ -
                2 * (Real.log 2 * (2 : ℝ) ^ (-(1 : ℝ) / 2) *
                  Real.cos (τ * Real.log 2))) -
              StabilityBand.farFloor (299 / 100 : ℝ) T₀) := by
  rw [blockMat_eq]
  have hint : (∫ τ in Set.Ioc (0 : ℝ) T₀,
        monoCos a j τ * monoCos a k τ *
          (Collapse.collapsedMultiplier (299 / 100 : ℝ) τ -
            StabilityBand.farFloor (299 / 100 : ℝ) T₀)) =
      ∫ τ in Set.Ioc (0 : ℝ) T₀,
        monoCos a j τ * monoCos a k τ *
          ((archKernel τ -
              2 * (Real.log 2 * (2 : ℝ) ^ (-(1 : ℝ) / 2) *
                Real.cos (τ * Real.log 2))) -
            StabilityBand.farFloor (299 / 100 : ℝ) T₀) := by
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
    intro τ _
    simp only [Collapse.collapsedMultiplier, dirichletKernel_299]
  rw [hint]

/-- The same for the Gram side, recorded so the pencil comparison is stated
entirely in elementary moments. -/
theorem gram_eq_moment {a : ℝ} (J : ℕ) (j k : Fin J) :
    gram a J j k = ∫ w in box a, w ^ (2 * (j : ℕ)) * w ^ (2 * (k : ℕ)) :=
  gram_eq_integral J j k

end

end RHClose.Verification.PencilEntries299

#print axioms RHClose.Verification.PencilEntries299.blockMat_299_eq
#print axioms RHClose.Verification.PencilEntries299.gram_eq_moment
