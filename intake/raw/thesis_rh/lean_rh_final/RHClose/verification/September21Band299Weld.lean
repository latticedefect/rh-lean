import RHClose.BandHypotheses299
import RHClose.LegendreBlock

/-!
The `(1, 2.99]` band, welded to one named hypothesis.

`BandHypotheses299` proves `hδ_299` and `hS_299` in the kernel.
`LegendreBlock` (sorry-free since 2026-09-14) proves the even-Legendre
reduction `hM_of_legendre`, whose Gram is diagonal.

Composing them leaves ONE hypothesis for unconditional Weil positivity on
`(1, 2.99]`: the 45x45 Legendre-basis pencil `hML`. Everything else in the
chain is a theorem.

Why 2.99 rather than 2: the unconditional band from `TheSwing` stops at
`min 2 (exp θ)` because the prime comb is EMPTY below 2. At 2.99 the comb
contains `n = 2`, so this band is the first with arithmetic switched on.

This file discharges no numerics. `hML` remains the arb-certified, not
kernel-checked, matrix statement.
-/

namespace RHClose.Verification.Band299Weld

open RiemannHypothesis RiemannHypothesis.BandKernel
open RiemannHypothesis.WindowL2 RiemannHypothesis.MatrixBlock
open RHClose.BandHypotheses299 RHClose.LegendreBlock

noncomputable section

/-- `halfWidth (2.99) > 0`, needed to apply the Legendre reduction. -/
theorem halfWidth_299_pos : 0 < halfWidth x₀ := by
  unfold halfWidth x₀
  exact div_pos (Real.log_pos (by norm_num)) (by norm_num)

/-- **The band from the Legendre pencil alone.** Every other hypothesis of
`BandKernel.stability_band_299` is discharged in the kernel. -/
theorem stability_band_299_of_legendre
    (hML : ∀ d : Fin J₀ → ℝ,
      lam * (∑ i : Fin J₀, d i ^ 2 *
          (2 * halfWidth x₀ / (4 * ((i : ℕ) : ℝ) + 1)))
        ≤ ∑ i : Fin J₀, ∑ l : Fin J₀,
            d i * d l * crossForm x₀ T₀ (halfWidth x₀)
              (legLp (halfWidth x₀) (i : ℕ)) (legLp (halfWidth x₀) (l : ℕ))) :
    ∀ y : ℝ, 1 < y → y ≤ x₀ → ∀ g : ℝ → ℝ, IsWindow y g → 0 ≤ weilForm y g :=
  stability_band_299_of_hM (hM_of_legendre halfWidth_299_pos hML)

end

end RHClose.Verification.Band299Weld

#print axioms RHClose.Verification.Band299Weld.halfWidth_299_pos
#print axioms RHClose.Verification.Band299Weld.stability_band_299_of_legendre
