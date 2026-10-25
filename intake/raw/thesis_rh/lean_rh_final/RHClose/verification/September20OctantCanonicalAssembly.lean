import RHClose.OctantEnergyProfile
import RHClose.OctantVarianceProfile

/-!
Assembly of the octant close onto the two canonical arithmetic matches.

`OctantVarianceProfile.riemannHypothesis_of_octantCanonicalMatch` still takes
`EnergyPackingApprox` directly, while
`OctantEnergyProfile.energyPackingApprox_of_canonicalMatch` already derives
that predicate from `CanonicalPackingMatch`. This file composes them, so both
remaining premises are the finite-level arithmetic matches.

NOTE 2026-09-21: REDUNDANT. `OctantEnergyProfile.riemannHypothesis_of_
octantCanonicalMatches` (OctantEnergyProfile.lean:554) already states exactly
this composition. Kept only so the duplication is recorded; prefer that one.

Both analytic halves are already proved upstream: the canonical taper's
archimedean limit and the canonical profile's Lebesgue covariance limit.
This file proves no match and does not prove RH.
-/

namespace RHClose.Verification.OctantCanonicalAssembly

open Filter ProbabilityTheory
open scoped Topology
open RiemannHypothesis RiemannHypothesis.PolyaKernel
open RHClose.InvoluteQToP RHClose.GoldenHorizonTraceClose
open RHClose.OctantPolyaLimits RHClose.OctantEnergyProfile
open RHClose.OctantVarianceProfile

noncomputable section

/-- RH from the two canonical arithmetic matches alone. Neither match is
established here; the analytic taper and profile limits they compose with
are already proved upstream. -/
theorem riemannHypothesis_of_canonicalMatches
    {Level : Type*} {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (metric : (k : ℕ) → HeckeEichlerMetric (G.tower (rung k)))
    (window : ℝ → (ℝ → ℝ) → ℕ → ℕ → ℝ)
    (e0 e1 : ℝ) (chi0 chi1 : ℕ → ℝ)
    (hlevels : Tendsto (fun k ↦ G.levelPrime (rung k)) atTop atTop)
    (hpack : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
      CanonicalPackingMatch G rung metric (window x f) f)
    (hcov : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
      CanonicalCovarianceMatch G rung (window x f) f) :
    RiemannHypothesis.RiemannHypothesis :=
  riemannHypothesis_of_octantCanonicalMatch G rung metric window e0 e1 chi0 chi1
    hlevels
    (fun x hx f hf ↦ energyPackingApprox_of_canonicalMatch G rung metric
      (window x f) hx hf (hpack x hx f hf))
    hcov

end

end RHClose.Verification.OctantCanonicalAssembly

#print axioms RHClose.Verification.OctantCanonicalAssembly.riemannHypothesis_of_canonicalMatches
