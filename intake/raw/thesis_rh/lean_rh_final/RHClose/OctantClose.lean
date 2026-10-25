import RHClose.OctantTowerNear

/-!
# OctantClose -- the octant route with the near-horizon teeth discharged

`OctantRealizationConverse.riemannHypothesis_of_octantStrictGap` takes `hnull`,
`hnear` and a strict Pólya gap at every window.  `OctantTowerNear.hnear_of_cofinal`
proves `hnear` on every cofinal golden family with nonzero Brandt modules, using
the prime number theorem in short intervals (`prime_between`).  The remaining
inputs are the null directions `hnull` and the strict gap itself.
-/

namespace RHClose.OctantClose

open Filter ProbabilityTheory
open scoped Topology
open RiemannHypothesis
open RHClose.InvoluteQToP
open RHClose.GoldenHorizonTraceClose
open RHClose.PolyaWeightedIdentity
open RHClose.PolyaProbability

noncomputable section

/-- **RH from the octant close on a cofinal family: null directions and a strict
Pólya gap at every window.** -/
theorem riemannHypothesis_of_octant_null_and_strictGap
    {Level : Type*} {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (metric : (k : ℕ) → HeckeEichlerMetric (G.tower (rung k)))
    (hlevels : Tendsto (fun k ↦ G.levelPrime (rung k)) atTop atTop)
    (hH : ∀ᶠ k in atTop, 0 < G.height (rung k))
    (hnull : ∀ᶠ k in atTop, ∃ b : ℕ → ℝ,
      coherentHorizonTraceSquare (G.tower (rung k)) b = 0 ∧
        0 < horizonOrientationEnergy (G.tower (rung k)) (metric k) b)
    (hgap : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
      variance f polyaMeasure = 0 ∨
        (1 / 8 : ℝ) * variance f polyaMeasure < polyaWeightedEnergy f) :
    RiemannHypothesis.RiemannHypothesis :=
  RHClose.OctantRealizationConverse.riemannHypothesis_of_octantStrictGap G rung metric
    0 0 (fun _ ↦ 0) (fun _ ↦ 0) hlevels hnull
    (RHClose.OctantTowerNear.hnear_of_cofinal G rung metric hlevels hH) hgap

#print axioms riemannHypothesis_of_octant_null_and_strictGap

end

end RHClose.OctantClose
