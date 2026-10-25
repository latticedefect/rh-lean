import RHClose.PolyaProbability
import RHClose.verification.September20RicciSelbergComparison

/-!
Weld between the Ricci/Selberg area comparison and the Pólya gap door.

`RHClose.PolyaWeightedIdentity.polyaGap_iff_rh` already proves that the
inequality `(1/8) * polyaVarianceCorrection f ≤ polyaWeightedEnergy f`,
on every window, is equivalent to RH. `September20RicciSelbergComparison`
proves that a `(3/2)/m` measure domination together with a `3/16`
Poincaré constant yields exactly that `1/8`.

This file composes the two. It does NOT construct the window map, does not
prove Selberg's bound, does not construct the Ricci-limit metric, and does
not prove RH. Its content is that the two named analytic inputs below are
jointly sufficient: the transfer measure `mu`, the domination, and the
`3/16` energy comparison are hypotheses, not axioms.
-/

namespace RHClose.Verification.PolyaRicciWindowBridge

open MeasureTheory ProbabilityTheory
open RiemannHypothesis RiemannHypothesis.ExplicitFormulaWindows
open RHClose.PolyaWeightedIdentity RHClose.PolyaProbability
open RHClose.Verification.RicciSelbergComparison

noncomputable section

/-- The Pólya gap follows from a transfer probability measure that
dominates the Pólya measure by `(3/2)/m` and carries a `3/16` Poincaré
comparison against the Pólya weighted energy. Both are hypotheses. -/
theorem polyaGap_of_ricci_window_transfer
    (mu : Measure ℝ) [IsProbabilityMeasure mu] {m : ℝ} (hm : 0 < m)
    (hdom : polyaMeasure ≤ ENNReal.ofReal ((3 / 2 : ℝ) / m) • mu)
    (hL2 : ∀ {x : ℝ} {f : ℝ → ℝ}, IsWindow x f → MemLp f 2 mu)
    (hSelberg : ∀ {x : ℝ} {f : ℝ → ℝ}, IsWindow x f →
        (3 / 16 : ℝ) * variance f mu ≤ m * polyaWeightedEnergy f) :
    PolyaGap := by
  intro x hx f hf
  have h := eighth_gap_after_area_comparison hm hdom (hL2 hf) (hSelberg hf)
  rw [variance_eq_polyaVarianceCorrection hf] at h
  rwa [mul_div_cancel_left₀ _ hm.ne'] at h

/-- Consequently those two analytic inputs imply the Riemann hypothesis.
Neither input is established here. -/
theorem rh_of_ricci_window_transfer
    (mu : Measure ℝ) [IsProbabilityMeasure mu] {m : ℝ} (hm : 0 < m)
    (hdom : polyaMeasure ≤ ENNReal.ofReal ((3 / 2 : ℝ) / m) • mu)
    (hL2 : ∀ {x : ℝ} {f : ℝ → ℝ}, IsWindow x f → MemLp f 2 mu)
    (hSelberg : ∀ {x : ℝ} {f : ℝ → ℝ}, IsWindow x f →
        (3 / 16 : ℝ) * variance f mu ≤ m * polyaWeightedEnergy f) :
    RiemannHypothesis.RiemannHypothesis :=
  polyaGap_iff_rh.mp
    (polyaGap_of_ricci_window_transfer mu hm hdom hL2 hSelberg)

end

end RHClose.Verification.PolyaRicciWindowBridge

#print axioms RHClose.Verification.PolyaRicciWindowBridge.polyaGap_of_ricci_window_transfer
#print axioms RHClose.Verification.PolyaRicciWindowBridge.rh_of_ricci_window_transfer
