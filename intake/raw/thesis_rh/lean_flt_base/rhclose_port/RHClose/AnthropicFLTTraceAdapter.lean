import RHClose.GoldenHorizonTraceClose
import RHClose.GoldenHorizonCovarianceQuadrature

/-!
# AnthropicFLTTraceAdapter -- cut-trace expansion at the RHClose frontier

The selected Anthropic FLT source now includes the fixed-level cuspidal basis,
cut-trace, spectral `HasSum`, and two-point cusp-projection theorems.  Those
theorems provide the automorphic expansion of a cut trace.  RHClose already
provides the coherent Brandt trace square and the compact horizon covariance.

This module records their exact meeting point.  It deliberately separates:

1. `CuspidalCutTraceExpansion`, the finite cut-trace packet expansion supplied
   by the FLT theorem;
2. `BrandtCutTraceWeld`, the still-required identification of the concrete
   RHClose Hecke operator with that automorphic convolution operator; and
3. `BrandtCovarianceWeld`, the still-required matrix-coefficient identification
   of the packet sum with the explicit horizon covariance.

Once those equalities are supplied at every rung, the existing three-moment
quadrature proves the coherent-trace limit.  Together with the already
separate orientation-energy limit this constructs
`GoldenHorizonSecondMomentLimits`, hence the existing conditional RH consumer.

The upstream source statements and proofs are pinned under
`../../external/anthropic_flt_selected_2026_09_12`.  They use Lean 4.33.1 and
are not imported directly into this Lean 4.28 project.
-/

namespace RHClose.AnthropicFLTTraceAdapter

open Filter ProbabilityTheory
open scoped BigOperators Topology
open RiemannHypothesis RiemannHypothesis.PolyaKernel
open RHClose.InvoluteQToP
open RHClose.GoldenHorizonTraceClose
open RHClose.GoldenHorizonCovarianceQuadrature
open RHClose.PolyaWeightedIdentity
open RHClose.PolyaSpectralGap
open RHClose.PolyaProbability

noncomputable section

variable {H p : ℕ}

/-- The finite fixed-Hecke-class consequence of the Anthropic FLT cut-trace
theorem: a cut trace is the sum of its orthonormal cuspidal packets.

`packetContribution` is intentionally abstract here because the upstream
integrals live in the Lean 4.33.1 automorphic hierarchy. -/
structure CuspidalCutTraceExpansion where
  cutTrace : ℝ
  packetCount : ℕ
  packetContribution : Fin packetCount → ℝ
  cutTrace_eq_packetSum :
    cutTrace = ∑ i, packetContribution i

/-- The arithmetic-automorphic weld not supplied by either library alone:
the square of RHClose's concrete complete Hecke operator is the FLT cut trace
for the chosen test kernel and cuspidal cut. -/
structure BrandtCutTraceWeld (S : InvolutedHeckeTower H p)
    (coefficient : ℕ → ℝ) extends CuspidalCutTraceExpansion where
  brandtTrace_eq_cutTrace :
    coherentHorizonTraceSquare S coefficient = cutTrace

/-- The remaining pointwise matrix-coefficient weld: after identifying the
Brandt operator with the automorphic convolution operator, its full packet sum
is the explicit finite horizon covariance. -/
structure BrandtCovarianceWeld (S : InvolutedHeckeTower H p)
    (coefficient : ℕ → ℝ) (R : ℝ) (P : ℕ)
    (rho f : ℝ → ℝ) extends BrandtCutTraceWeld S coefficient where
  packetSum_eq_covariance :
    (∑ i, packetContribution i) =
      compactHorizonPairCovariance R P rho f

/-- The three exact equalities compose without losing any cross-packet term. -/
theorem coherentTraceSquare_eq_compactCovariance
    (S : InvolutedHeckeTower H p) (coefficient : ℕ → ℝ)
    (R : ℝ) (P : ℕ) (rho f : ℝ → ℝ)
    (D : BrandtCovarianceWeld S coefficient R P rho f) :
    coherentHorizonTraceSquare S coefficient =
      compactHorizonPairCovariance R P rho f := by
  calc
    coherentHorizonTraceSquare S coefficient = D.cutTrace :=
      D.brandtTrace_eq_cutTrace
    _ = ∑ i, D.packetContribution i := D.cutTrace_eq_packetSum
    _ = compactHorizonPairCovariance R P rho f :=
      D.packetSum_eq_covariance

/-- A levelwise FLT/Brandt/covariance weld turns the already-proved compact
quadrature into the coherent Brandt trace-square limit. -/
theorem coherentTrace_tendsto_of_fltCovarianceWeld
    {Level : Type*}
    {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (coefficient : ℕ → ℕ → ℝ)
    {R : ℝ} (hR : 0 ≤ R) (rho f : ℝ → ℝ)
    (h0 : CompactHorizonProfile R rho)
    (h1 : CompactHorizonProfile R (fun u ↦ rho u * f u))
    (h2 : CompactHorizonProfile R (fun u ↦ rho u * f u ^ 2))
    (hlevels : Tendsto (fun k ↦ G.levelPrime (rung k)) atTop atTop)
    (D : ∀ k, BrandtCovarianceWeld (G.tower (rung k)) (coefficient k)
      R (G.levelPrime (rung k)) rho f) :
    Tendsto
      (fun k ↦ coherentHorizonTraceSquare (G.tower (rung k)) (coefficient k))
      atTop (nhds (compactLebesgueCovariance R rho f)) := by
  rw [show
    (fun k ↦ coherentHorizonTraceSquare (G.tower (rung k)) (coefficient k)) =
      (fun k ↦ compactHorizonPairCovariance R
        (G.levelPrime (rung k)) rho f) by
      funext k
      exact coherentTraceSquare_eq_compactCovariance
        (G.tower (rung k)) (coefficient k) R
        (G.levelPrime (rung k)) rho f (D k)]
  exact compactHorizonPairCovariance_tendsto_of_natCofinal
    hlevels hR rho f h0 h1 h2

/-- The exact data needed to use the Anthropic FLT expansion uniformly for
every Pólya window.  The `weld` field is now the sharply isolated
Brandt-to-automorphic calculation; the three profile fields and final equality
make compact-cutoff exhaustion explicit rather than hiding it in the adapter. -/
structure TraceLimitSupplier
    {Level : Type*}
    {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (coefficient : ℝ → (ℝ → ℝ) → ℕ → ℕ → ℝ) where
  radius : ℝ → (ℝ → ℝ) → ℝ
  density : ℝ → (ℝ → ℝ) → ℝ → ℝ
  radius_nonneg : ∀ x f, 0 ≤ radius x f
  density_profile : ∀ x f,
    CompactHorizonProfile (radius x f) (density x f)
  first_profile : ∀ x f,
    CompactHorizonProfile (radius x f) (fun u ↦ density x f u * f u)
  second_profile : ∀ x f,
    CompactHorizonProfile (radius x f) (fun u ↦ density x f u * f u ^ 2)
  weld : ∀ x f k,
    BrandtCovarianceWeld (G.tower (rung k)) (coefficient x f k)
      (radius x f) (G.levelPrime (rung k)) (density x f) f
  compactCovariance_eq_variance : ∀ x f,
    compactLebesgueCovariance (radius x f) (density x f) f =
      variance f polyaMeasure

/-- The trace supplier discharges exactly the coherent-trace field of
`GoldenHorizonSecondMomentLimits`. -/
theorem TraceLimitSupplier.coherentTrace_tendsto
    {Level : Type*}
    {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    {G : GoldenPrimeWaveFamily F} {rung : ℕ → Level}
    {coefficient : ℝ → (ℝ → ℝ) → ℕ → ℕ → ℝ}
    (A : TraceLimitSupplier G rung coefficient)
    (hlevels : Tendsto (fun k ↦ G.levelPrime (rung k)) atTop atTop)
    (x : ℝ) (f : ℝ → ℝ) :
    Tendsto
      (fun k ↦ coherentHorizonTraceSquare (G.tower (rung k))
        (coefficient x f k))
      atTop (nhds (variance f polyaMeasure)) := by
  have h := coherentTrace_tendsto_of_fltCovarianceWeld
    G rung (fun k ↦ coefficient x f k)
    (A.radius_nonneg x f) (A.density x f) f
    (A.density_profile x f) (A.first_profile x f)
    (A.second_profile x f) hlevels (A.weld x f)
  rw [A.compactCovariance_eq_variance x f] at h
  exact h

/-- Full inputs for the existing golden-horizon close, with the coherent trace
field factored through the imported FLT cut-trace architecture. -/
structure SecondMomentSupplier
    {Level : Type*}
    {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level) where
  metric : (k : ℕ) → HeckeEichlerMetric (G.tower (rung k))
  coefficient : ℝ → (ℝ → ℝ) → ℕ → ℕ → ℝ
  levelPrime_tendsto : Tendsto (fun k ↦ G.levelPrime (rung k)) atTop atTop
  orientationEnergy_tendsto : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ,
    IsWindow x f →
      Tendsto
        (fun k ↦ horizonOrientationEnergy (G.tower (rung k)) (metric k)
          (coefficient x f k))
        atTop (nhds (polyaWeightedEnergy f))
  trace : TraceLimitSupplier G rung coefficient

/-- Convert the factored FLT supplier into the exact interface consumed by the
existing golden one-eighth proof. -/
def SecondMomentSupplier.toGoldenHorizonSecondMomentLimits
    {Level : Type*}
    {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    {G : GoldenPrimeWaveFamily F} {rung : ℕ → Level}
    (A : SecondMomentSupplier G rung) :
    GoldenHorizonSecondMomentLimits G rung where
  metric := A.metric
  coefficient := A.coefficient
  levelPrime_tendsto := A.levelPrime_tendsto
  orientationEnergy_tendsto := A.orientationEnergy_tendsto
  coherentTrace_tendsto := by
    intro x _ f _
    exact A.trace.coherentTrace_tendsto A.levelPrime_tendsto x f

/-- Terminal consumer: a fully instantiated arithmetic weld plus the existing
orientation-energy limit proves RH.  This theorem does not construct those
inputs. -/
theorem riemannHypothesis_of_anthropicFLTSecondMomentSupplier
    {Level : Type*}
    {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (p₀ : Level) (i₀ : F.Orbit p₀)
    (A : SecondMomentSupplier G rung) :
    RiemannHypothesis.RiemannHypothesis :=
  riemannHypothesis_of_goldenHorizonSecondMomentLimits
    G rung p₀ i₀ A.toGoldenHorizonSecondMomentLimits

#print axioms coherentTraceSquare_eq_compactCovariance
#print axioms coherentTrace_tendsto_of_fltCovarianceWeld
#print axioms TraceLimitSupplier.coherentTrace_tendsto
#print axioms SecondMomentSupplier.toGoldenHorizonSecondMomentLimits
#print axioms riemannHypothesis_of_anthropicFLTSecondMomentSupplier

end

end RHClose.AnthropicFLTTraceAdapter
