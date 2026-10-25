import RHClose.PolyaKernelComparisonObstruction
import Mathlib.Analysis.SpecificLimits.Basic

/-!
The Lévy exponential weights sum to the candidate kernel.

`PolyaLevyEnergyLimit.fullWeightedLevyTerm` weights the weighted jump at
translation `u` by `exp (-(2k + 1/2) u)`. Summing the geometric series over
`k` gives exactly
`candidateKernel u = exp (-u/2) / (1 - exp (-2u))` for `u > 0`.

So the archimedean half of the Pólya weighted energy is a JUMP (Lévy) form:
a double integral of `(f w - f (w+u))²` against `Φ(w)Φ(w+u)` and the kernel
`candidateKernel`. It is not a local Dirichlet form.

This file proves the pointwise series identity only. It does not interchange
the sum with the `u`-integral and makes no energy identification.
-/

namespace RHClose.Verification.LevyKernelSeries

open RHClose.PolyaKernelComparisonObstruction

theorem exp_neg_two_lt_one {u : ℝ} (hu : 0 < u) : Real.exp (-2 * u) < 1 := by
  rw [Real.exp_lt_one_iff]; linarith

/-- **The Lévy weights are a geometric series summing to `candidateKernel`.** -/
theorem tsum_levy_weight {u : ℝ} (hu : 0 < u) :
    ∑' k : ℕ, Real.exp (-(2 * (k : ℝ) + 1 / 2) * u) = candidateKernel u := by
  have hterm : ∀ k : ℕ, Real.exp (-(2 * (k : ℝ) + 1 / 2) * u) =
      Real.exp (-u / 2) * Real.exp (-2 * u) ^ k := by
    intro k
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  rw [tsum_congr hterm, tsum_mul_left,
    tsum_geometric_of_lt_one (Real.exp_nonneg _) (exp_neg_two_lt_one hu)]
  unfold candidateKernel
  ring

end RHClose.Verification.LevyKernelSeries

#print axioms RHClose.Verification.LevyKernelSeries.tsum_levy_weight
