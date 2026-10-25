import RHClose.verification.September21Band299Weld
import RiemannHypothesis.TowerLimit

/-!
The `(1, 2.99]` band as a `TowerLimitIdentity`, shrinking the axiom's domain.

`BrandtTowerWitness.towerLimitIdentity_of_bathtub` covers `(1, bathtubThreshold)`
by the constant-sequence witness `N ↦ weilForm x g`, nonnegative because the
bathtub band is unconditional. `bathtubThreshold < 2`, since below 2 the prime
comb is empty.

`September21Band299Weld.stability_band_299_of_legendre` gives the same
nonnegativity on `(1, 2.99]` from the single hypothesis `hML`. Feeding it the
same constant witness extends `TowerLimitIdentity` past the prime threshold,
so `Closed.lean`'s deep-regime axiom is needed only on `[2.99, ∞)` rather than
on `[bathtubThreshold, ∞)`.

`hML` is not discharged here.
-/

namespace RHClose.Verification.TowerBand299

open RiemannHypothesis RiemannHypothesis.BandKernel
open RiemannHypothesis.WindowL2 RiemannHypothesis.MatrixBlock
open RHClose.LegendreBlock RHClose.Verification.Band299Weld

noncomputable section

/-- **`TowerLimitIdentity` on `(1, 2.99]` from the Legendre pencil.** -/
theorem towerLimitIdentity_of_band299
    (hML : ∀ d : Fin J₀ → ℝ,
      lam * (∑ i : Fin J₀, d i ^ 2 *
          (2 * halfWidth x₀ / (4 * ((i : ℕ) : ℝ) + 1)))
        ≤ ∑ i : Fin J₀, ∑ l : Fin J₀,
            d i * d l * crossForm x₀ T₀ (halfWidth x₀)
              (legLp (halfWidth x₀) (i : ℕ)) (legLp (halfWidth x₀) (l : ℕ)))
    (x : ℝ) (hx1 : 1 < x) (hxle : x ≤ x₀) :
    RiemannHypothesis.TowerLimit.TowerLimitIdentity x := by
  intro g hg
  exact ⟨fun _ => weilForm x g,
    fun _ => stability_band_299_of_legendre hML x hx1 hxle g hg,
    tendsto_const_nhds⟩

end

end RHClose.Verification.TowerBand299

#print axioms RHClose.Verification.TowerBand299.towerLimitIdentity_of_band299
