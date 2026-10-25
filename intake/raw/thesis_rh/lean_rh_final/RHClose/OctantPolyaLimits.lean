import RHClose.KreinThreeColorClose
import RHClose.GoldenHorizonRelativeKernel
import RHClose.GoldenHorizonCovarianceQuadrature

/-!
# OctantPolyaLimits -- the two continuum inputs of the octant close from the proved horizon limits

`KreinThreeColorClose.riemannHypothesis_of_octantDoubleCopy` takes two limits:
the octant copy moment `M₀/16 → Var` and the orientation energy `→ Pólya energy`.
Both targets already have proved finite approximants on every cofinal golden family:

* `GoldenHorizonRelativeKernel.compactGoldenPackingTotalEnergy_tendsto_on_goldenFamily`
  (prime diagonal through `P` + horizon-relative lower-shell packing
  `→ fullWeightedPrimeEnergy + tapered archimedean energy`);
* `GoldenHorizonCovarianceQuadrature.compactHorizonPairCovariance_tendsto_of_natCofinal`
  (horizon pair covariance `→ compact Lebesgue covariance`).

This module feeds the octant close from them.  For each window the inputs are
ε-approximations: a taper (resp. profile) whose compact continuum value is within
ε of the Lévy energy (resp. the variance), and eventual ε-agreement of the octant
quantity with the finite packing energy (resp. pair covariance).
-/

namespace RHClose.OctantPolyaLimits

open Filter ProbabilityTheory
open scoped Topology BigOperators
open RiemannHypothesis RiemannHypothesis.PolyaKernel
open RHClose.InvoluteQToP
open RHClose.CompleteWaveTraceStitch
open RHClose.GoldenHorizonTraceClose
open RHClose.GoldenHorizonRelativeKernel
open RHClose.GoldenHorizonCovarianceQuadrature
open RHClose.PolyaKernelComparisonObstruction
open RHClose.WeightedJumpIdentity
open RHClose.PolyaPrimeEnergyLimit
open RHClose.PolyaLevyEnergyLimit
open RHClose.PolyaWeightedIdentity
open RHClose.PolyaProbability
open RHClose.OctantDoubleCopyKrein
open RHClose.KreinThreeColorClose

noncomputable section

/-- The energy approximation at one window: a one-sided compact taper whose
archimedean value is ε-close to the Lévy energy, with the orientation energy
eventually ε-close to the finite golden packing energy. -/
def EnergyPackingApprox
    {Level : Type*} {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (metric : (k : ℕ) → HeckeEichlerMetric (G.tower (rung k)))
    (coefficient : ℕ → ℕ → ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∃ R : ℝ, ∃ chi : ℝ → ℝ, 0 ≤ R ∧
    (∀ u, u ≤ 0 → chi u = 0) ∧
    ContDiff ℝ 1 (taperedHorizonJumpProfile chi f) ∧
    Function.support (taperedHorizonJumpProfile chi f) ⊆ Set.Icc (-R) R ∧
    taperedHorizonJumpProfile chi f (-R) = 0 ∧
    taperedHorizonJumpProfile chi f R = 0 ∧
    |(∫ u in Set.Ioc (-R) R, chi u * (candidateKernel u * weightedJump Phi f u)) -
        fullWeightedLevyEnergy f| ≤ ε ∧
    ∀ᶠ k in atTop,
      |horizonOrientationEnergy (G.tower (rung k)) (metric k) (coefficient k) -
        compactGoldenPackingTotalEnergy R (G.levelPrime (rung k)) chi f| ≤ ε

/-- The variance approximation at one window: a compact profile whose Lebesgue
covariance is ε-close to the Pólya variance, with the octant copy moment
eventually ε-close to the finite horizon pair covariance. -/
def VarianceCovarianceApprox
    {Level : Type*} {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (coefficient : ℕ → ℕ → ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∃ R : ℝ, ∃ rho : ℝ → ℝ, 0 ≤ R ∧
    CompactHorizonProfile R rho ∧
    CompactHorizonProfile R (fun u ↦ rho u * f u) ∧
    CompactHorizonProfile R (fun u ↦ rho u * f u ^ 2) ∧
    |compactLebesgueCovariance R rho f - variance f polyaMeasure| ≤ ε ∧
    ∀ᶠ k in atTop,
      |(1 / 16 : ℝ) * octantCopyMoment (G.tower (rung k))
          (Finset.Ico 1 (G.levelPrime (rung k)))
          (coherentHorizonCoefficient (G.levelPrime (rung k)) (coefficient k))
          (fun _ ↦ 1) -
        compactHorizonPairCovariance R (G.levelPrime (rung k)) rho f| ≤ ε

/-- **The energy limit from the proved golden packing limit.** -/
theorem orientationEnergy_tendsto_of_packingApprox
    {Level : Type*} {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (metric : (k : ℕ) → HeckeEichlerMetric (G.tower (rung k)))
    (coefficient : ℕ → ℕ → ℝ)
    (hlevels : Tendsto (fun k ↦ G.levelPrime (rung k)) atTop atTop)
    {x : ℝ} (hx : 1 < x) {f : ℝ → ℝ} (hf : IsWindow x f)
    (happrox : EnergyPackingApprox G rung metric coefficient f) :
    Tendsto (fun k ↦ horizonOrientationEnergy (G.tower (rung k)) (metric k)
      (coefficient k)) atTop (nhds (polyaWeightedEnergy f)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R, chi, hR, hchi, hF, hFsupp, hFlo, hFhi, harch, hev⟩ := happrox (ε / 4) (by positivity)
  have hlim := compactGoldenPackingTotalEnergy_tendsto_on_goldenFamily G rung hlevels hx hR hf
    chi hchi hF hFsupp hFlo hFhi
  have hlim' : ∀ᶠ k in atTop,
      |compactGoldenPackingTotalEnergy R (G.levelPrime (rung k)) chi f -
        (fullWeightedPrimeEnergy f +
          ∫ u in Set.Ioc (-R) R, chi u * (candidateKernel u * weightedJump Phi f u))| < ε / 4 := by
    have h := (Metric.tendsto_nhds.mp hlim) (ε / 4) (by positivity)
    simpa [Real.dist_eq] using h
  have hL : |(fullWeightedPrimeEnergy f +
      ∫ u in Set.Ioc (-R) R, chi u * (candidateKernel u * weightedJump Phi f u)) -
      polyaWeightedEnergy f| ≤ ε / 4 := by
    have heq : (fullWeightedPrimeEnergy f +
        ∫ u in Set.Ioc (-R) R, chi u * (candidateKernel u * weightedJump Phi f u)) -
        polyaWeightedEnergy f =
        (∫ u in Set.Ioc (-R) R, chi u * (candidateKernel u * weightedJump Phi f u)) -
          fullWeightedLevyEnergy f := by
      unfold polyaWeightedEnergy; ring
    rw [heq]; exact harch
  filter_upwards [hev, hlim'] with k hk1 hk2
  rw [Real.dist_eq]
  have t1 := abs_sub_le (horizonOrientationEnergy (G.tower (rung k)) (metric k) (coefficient k))
      (compactGoldenPackingTotalEnergy R (G.levelPrime (rung k)) chi f) (polyaWeightedEnergy f)
  have t2 := abs_sub_le (compactGoldenPackingTotalEnergy R (G.levelPrime (rung k)) chi f)
      (fullWeightedPrimeEnergy f +
        ∫ u in Set.Ioc (-R) R, chi u * (candidateKernel u * weightedJump Phi f u))
      (polyaWeightedEnergy f)
  linarith [hk1, hk2.le, hL]

/-- **The variance limit from the proved horizon covariance quadrature.** -/
theorem copyMoment_tendsto_of_covarianceApprox
    {Level : Type*} {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (coefficient : ℕ → ℕ → ℝ)
    (hlevels : Tendsto (fun k ↦ G.levelPrime (rung k)) atTop atTop)
    {f : ℝ → ℝ}
    (happrox : VarianceCovarianceApprox G rung coefficient f) :
    Tendsto (fun k ↦ (1 / 16 : ℝ) * octantCopyMoment (G.tower (rung k))
        (Finset.Ico 1 (G.levelPrime (rung k)))
        (coherentHorizonCoefficient (G.levelPrime (rung k)) (coefficient k))
        (fun _ ↦ 1))
      atTop (nhds (variance f polyaMeasure)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R, rho, hR, h0, h1, h2, harch, hev⟩ := happrox (ε / 4) (by positivity)
  have hlim := compactHorizonPairCovariance_tendsto_of_natCofinal hlevels hR rho f h0 h1 h2
  have hlim' : ∀ᶠ k in atTop,
      |compactHorizonPairCovariance R (G.levelPrime (rung k)) rho f -
        compactLebesgueCovariance R rho f| < ε / 4 := by
    have h := (Metric.tendsto_nhds.mp hlim) (ε / 4) (by positivity)
    simpa [Real.dist_eq] using h
  have hL : |compactLebesgueCovariance R rho f - variance f polyaMeasure| ≤ ε / 4 := harch
  filter_upwards [hev, hlim'] with k hk1 hk2
  rw [Real.dist_eq]
  have t1 := abs_sub_le
      ((1 / 16 : ℝ) * octantCopyMoment (G.tower (rung k)) (Finset.Ico 1 (G.levelPrime (rung k)))
        (coherentHorizonCoefficient (G.levelPrime (rung k)) (coefficient k)) (fun _ ↦ (1 : ℝ)))
      (compactHorizonPairCovariance R (G.levelPrime (rung k)) rho f) (variance f polyaMeasure)
  have t2 := abs_sub_le (compactHorizonPairCovariance R (G.levelPrime (rung k)) rho f)
      (compactLebesgueCovariance R rho f) (variance f polyaMeasure)
  linarith [hk1, hk2.le, hL]

/-- **RH from the octant double copy and the horizon approximations.** -/
theorem riemannHypothesis_of_octantHorizonApprox
    {Level : Type*} {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (metric : (k : ℕ) → HeckeEichlerMetric (G.tower (rung k)))
    (window : ℝ → (ℝ → ℝ) → ℕ → ℕ → ℝ)
    (e0 e1 : ℝ) (chi0 chi1 : ℕ → ℝ)
    (hlevels : Tendsto (fun k ↦ G.levelPrime (rung k)) atTop atTop)
    (henergy : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
      EnergyPackingApprox G rung metric (window x f) f)
    (hvar : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
      VarianceCovarianceApprox G rung (window x f) f) :
    RiemannHypothesis.RiemannHypothesis :=
  riemannHypothesis_of_octantDoubleCopy G rung metric window e0 e1 chi0 chi1 hlevels
    (fun x _ f hf ↦ copyMoment_tendsto_of_covarianceApprox G rung (window x f)
      hlevels (hvar x ‹_› f hf))
    (fun x hx f hf ↦ orientationEnergy_tendsto_of_packingApprox G rung metric
      (window x f) hlevels hx hf (henergy x hx f hf))

#print axioms orientationEnergy_tendsto_of_packingApprox
#print axioms copyMoment_tendsto_of_covarianceApprox
#print axioms riemannHypothesis_of_octantHorizonApprox

end

end RHClose.OctantPolyaLimits
