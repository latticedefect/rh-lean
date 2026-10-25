import RHClose.OctantEnergyProfile

/-!
# OctantRealization -- the octant close as one exact per-level realization

`OctantEnergyProfile.riemannHypothesis_of_octantCanonicalMatches` takes, for
every window, two ε-matches against the canonical taper and profile.  Both
follow from one exact statement at every large level: a coefficient whose
orientation energy is the Pólya energy and whose octant copy moment over
sixteen is the Pólya variance.

`PolyaPairRealization` is that statement.  This module proves

* realization for every window implies RH (through the proved profile limits);
* realization at one level already forces the window's sharp gap
  `(1/8) Var ≤ E` (the finite parallelogram half).
-/

namespace RHClose.OctantRealization

open Filter ProbabilityTheory MeasureTheory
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
open RHClose.OctantPolyaLimits
open RHClose.OctantVarianceProfile
open RHClose.OctantEnergyProfile

noncomputable section

/-- Exact realization of the Pólya pair at every large level: the orientation
energy is the Pólya energy and the octant copy moment over sixteen is the Pólya
variance. -/
def PolyaPairRealization
    {Level : Type*} {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (metric : (k : ℕ) → HeckeEichlerMetric (G.tower (rung k)))
    (coefficient : ℕ → ℕ → ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ᶠ k in atTop,
    horizonOrientationEnergy (G.tower (rung k)) (metric k) (coefficient k) =
        polyaWeightedEnergy f ∧
      (1 / 16 : ℝ) * octantCopyMoment (G.tower (rung k))
          (Finset.Ico 1 (G.levelPrime (rung k)))
          (coherentHorizonCoefficient (G.levelPrime (rung k)) (coefficient k))
          (fun _ ↦ 1) =
        variance f polyaMeasure

/-- **Realization gives the canonical covariance match.** -/
theorem canonicalCovarianceMatch_of_realization
    {Level : Type*} {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (metric : (k : ℕ) → HeckeEichlerMetric (G.tower (rung k)))
    (coefficient : ℕ → ℕ → ℝ)
    (hlevels : Tendsto (fun k ↦ G.levelPrime (rung k)) atTop atTop)
    {x : ℝ} (hx : 1 < x) {f : ℝ → ℝ} (hf : IsWindow x f)
    (hreal : PolyaPairRealization G rung metric coefficient f) :
    CanonicalCovarianceMatch G rung coefficient f := by
  unfold CanonicalCovarianceMatch
  unfold PolyaPairRealization at hreal
  intro ε hε
  have hcov := compactLebesgueCovariance_polyaProfile_tendsto hx hf
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp
    ((Metric.tendsto_nhds.mp hcov) (ε / 2) (by positivity))
  refine ⟨max R₀ 0, fun R hR ↦ ?_⟩
  have hR0 : 0 ≤ R := le_trans (le_max_right _ _) hR
  have hRR₀ : R₀ ≤ R := le_trans (le_max_left _ _) hR
  have hL : |compactLebesgueCovariance R (polyaProfile R) f -
      variance f polyaMeasure| < ε / 2 := by
    simpa [Real.dist_eq] using hR₀ R hRR₀
  obtain ⟨h0, h1, h2⟩ := polyaProfile_compact hf R
  have hlim := compactHorizonPairCovariance_tendsto_of_natCofinal hlevels hR0
    (polyaProfile R) f h0 h1 h2
  have hlim' := (Metric.tendsto_nhds.mp hlim) (ε / 2) (by positivity)
  filter_upwards [hreal, hlim'] with k hk hk'
  rw [hk.2]
  rw [Real.dist_eq] at hk'
  rw [abs_lt] at hL hk'
  rw [abs_le]
  obtain ⟨hL1, hL2⟩ := hL
  obtain ⟨hk1, hk2⟩ := hk'
  constructor <;> linarith

/-- **Realization gives the canonical packing match.** -/
theorem canonicalPackingMatch_of_realization
    {Level : Type*} {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (metric : (k : ℕ) → HeckeEichlerMetric (G.tower (rung k)))
    (coefficient : ℕ → ℕ → ℝ)
    (hlevels : Tendsto (fun k ↦ G.levelPrime (rung k)) atTop atTop)
    {x : ℝ} (hx : 1 < x) {f : ℝ → ℝ} (hf : IsWindow x f)
    (hreal : PolyaPairRealization G rung metric coefficient f) :
    CanonicalPackingMatch G rung metric coefficient f := by
  unfold CanonicalPackingMatch
  unfold PolyaPairRealization at hreal
  intro ε hε
  have hlevy := levyTaper_integral_tendsto hx hf
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp
    ((Metric.tendsto_nhds.mp hlevy) (ε / 2) (by positivity))
  refine ⟨max R₀ 1, fun R hR ↦ ?_⟩
  have hR1 : 1 ≤ R := le_trans (le_max_right _ _) hR
  have hRR₀ : R₀ ≤ R := le_trans (le_max_left _ _) hR
  have hRpos : 0 < R := by linarith
  have hδ : 0 < 1 / R := one_div_pos.mpr hRpos
  have hL : |(∫ u in Set.Ioc (-R) R,
      levyTaper (1 / R) R u * (candidateKernel u * weightedJump Phi f u)) -
      fullWeightedLevyEnergy f| < ε / 2 := by
    simpa [Real.dist_eq] using hR₀ R hRR₀
  obtain ⟨hchi, hF, hFsupp, hFlo, hFhi⟩ := levyTaper_profile hf hδ R
  have hlim := compactGoldenPackingTotalEnergy_tendsto_on_goldenFamily G rung hlevels
    hx hRpos.le hf (levyTaper (1 / R) R) hchi hF hFsupp hFlo hFhi
  have hlim' := (Metric.tendsto_nhds.mp hlim) (ε / 2) (by positivity)
  have hE : polyaWeightedEnergy f = fullWeightedLevyEnergy f + fullWeightedPrimeEnergy f := rfl
  filter_upwards [hreal, hlim'] with k hk hk'
  rw [hk.1]
  rw [Real.dist_eq] at hk'
  rw [abs_lt] at hL hk'
  rw [abs_le]
  obtain ⟨hL1, hL2⟩ := hL
  obtain ⟨hk1, hk2⟩ := hk'
  constructor <;> linarith

/-- **RH from exact realization of the Pólya pair at every window.** -/
theorem riemannHypothesis_of_octantRealization
    {Level : Type*} {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (metric : (k : ℕ) → HeckeEichlerMetric (G.tower (rung k)))
    (window : ℝ → (ℝ → ℝ) → ℕ → ℕ → ℝ)
    (e0 e1 : ℝ) (chi0 chi1 : ℕ → ℝ)
    (hlevels : Tendsto (fun k ↦ G.levelPrime (rung k)) atTop atTop)
    (hreal : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
      PolyaPairRealization G rung metric (window x f) f) :
    RiemannHypothesis.RiemannHypothesis :=
  riemannHypothesis_of_octantCanonicalMatches G rung metric window e0 e1 chi0 chi1
    hlevels
    (fun x hx f hf ↦ canonicalPackingMatch_of_realization G rung metric
      (window x f) hlevels hx hf (hreal x hx f hf))
    (fun x hx f hf ↦ canonicalCovarianceMatch_of_realization G rung metric
      (window x f) hlevels hx hf (hreal x hx f hf))

/-- **Realization forces the window's sharp gap.**  At a realizing level the
copy moment over sixteen is four times the coherent trace square, and the
parallelogram half bounds half of that trace square by the orientation
energy. -/
theorem sharpGap_window_of_realization
    {Level : Type*} {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (metric : (k : ℕ) → HeckeEichlerMetric (G.tower (rung k)))
    (coefficient : ℕ → ℕ → ℝ) (f : ℝ → ℝ)
    (hreal : PolyaPairRealization G rung metric coefficient f) :
    (1 / 8 : ℝ) * variance f polyaMeasure ≤ polyaWeightedEnergy f := by
  unfold PolyaPairRealization at hreal
  obtain ⟨k, hE, hV⟩ := hreal.exists
  have hhalf :=
    RHClose.CanonicalHeckePacketTrace.half_coherentHorizonTraceSquare_le_orientationEnergy
      (G.tower (rung k)) (metric k) (coefficient k)
  have hcoh := octantCopyMoment_coherent_eq (G.tower (rung k)) (coefficient k)
  rw [hcoh] at hV
  rw [hE] at hhalf
  linarith

#print axioms canonicalCovarianceMatch_of_realization
#print axioms canonicalPackingMatch_of_realization
#print axioms riemannHypothesis_of_octantRealization
#print axioms sharpGap_window_of_realization

end

end RHClose.OctantRealization
