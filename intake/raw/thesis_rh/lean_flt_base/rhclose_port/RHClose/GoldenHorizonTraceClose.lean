import RHClose.CompleteWaveTraceStitch

/-!
# GoldenHorizonTraceClose -- the complete finite wave connected to RH

This is the assembly module for the current golden-horizon route.  At every
finite rung it uses the *complete* lower Hecke wave, formed before taking any
Born square.  The endpoint involution therefore retains every cross-prime and
cross-prime-power term.  The golden two-root identity extracts exactly one
eighth of the coherent trace square and leaves the already-proved nonnegative
mirror remainder.

The only new interface is `GoldenHorizonSecondMomentLimits`.  It states the two
genuinely analytic identifications still required along a cofinal family:

* the complete two-orientation finite energy tends to `polyaWeightedEnergy`;
* the coherent full trace square tends to Pólya variance.

Given those two limits, the finite inequality passes to the limit, supplies
`PolyaSpectralGap.SharpGap`, and the existing exact Pólya/Weil criterion gives
RH.  Thus this file puts the whole route in one Lean dependency chain without
silently replacing either remaining second-moment limit by an assumption with
a different name.
-/

namespace RHClose.GoldenHorizonTraceClose

open Filter Matrix ProbabilityTheory
open scoped BigOperators Topology
open RiemannHypothesis RiemannHypothesis.PolyaKernel
open RHClose.InvoluteQToP
open RHClose.GlobalWaveTraceEnergy
open RHClose.GlobalBornSquareChannel
open RHClose.GoldenHorizonMirrorBoost
open RHClose.CompleteWaveTraceStitch
open RHClose.PolyaWeightedIdentity
open RHClose.PolyaProbability
open RHClose.PolyaSpectralGap

noncomputable section

variable {H p : ℕ}

/-- The sum of both complete endpoint-mirror orientations over the reciprocal
Eichler coordinate basis.  Each orientation is assembled before squaring. -/
def horizonOrientationEnergy (S : InvolutedHeckeTower H p)
    (M : HeckeEichlerMetric S) (coefficient : ℕ → ℝ) : ℝ :=
  ∑ i,
    (weightedNormSquare (fun j ↦ 1 / M.weight j)
        (forwardCompleteHorizonWave S coefficient (eichlerCoordinate M i)) +
      weightedNormSquare (fun j ↦ 1 / M.weight j)
        (reflectedCompleteHorizonWave S coefficient (eichlerCoordinate M i)))

/-- The trace square of the one coherent all-tooth operator.  This includes
the full double sum in the Hecke indices. -/
def coherentHorizonTraceSquare (S : InvolutedHeckeTower H p)
    (coefficient : ℕ → ℝ) : ℝ :=
  Matrix.trace
    (completeHeckeOperator S (Finset.Ico 1 p)
          (coherentHorizonCoefficient p coefficient) *
      completeHeckeOperator S (Finset.Ico 1 p)
          (coherentHorizonCoefficient p coefficient))

/-- The total explicit golden mirror remainder over the same coordinate
basis. -/
def horizonMirrorRemainder (S : InvolutedHeckeTower H p)
    (M : HeckeEichlerMetric S) (coefficient : ℕ → ℝ) : ℝ :=
  ∑ i, completeHorizonGoldenRemainder (fun j ↦ 1 / M.weight j)
    (forwardCompleteHorizonWave S coefficient (eichlerCoordinate M i))
    (reflectedCompleteHorizonWave S coefficient (eichlerCoordinate M i))

/-- The assembled finite identity in its compact public form. -/
theorem horizonOrientationEnergy_eq_eighth_trace_add_remainder
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (coefficient : ℕ → ℝ)
    (a b : ℝ) (ha : a ^ 2 + a - 1 = 0) (hb : b ^ 2 + b - 1 = 0)
    (hab : a ≠ b) :
    horizonOrientationEnergy S M coefficient =
      (1 / 8 : ℝ) * coherentHorizonTraceSquare S coefficient +
        horizonMirrorRemainder S M coefficient := by
  exact sum_horizonOrientations_eq_eighth_trace_add_remainder
    S M coefficient a b ha hb hab

/-- The finite complete-wave `1/8` inequality.  Its proof uses only the
golden identity and positivity of the explicit remainder. -/
theorem eighth_coherentHorizonTraceSquare_le_orientationEnergy
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (coefficient : ℕ → ℝ)
    (a b : ℝ) (ha : a ^ 2 + a - 1 = 0) (hb : b ^ 2 + b - 1 = 0)
    (hab : a ≠ b) :
    (1 / 8 : ℝ) * coherentHorizonTraceSquare S coefficient ≤
      horizonOrientationEnergy S M coefficient := by
  exact eighth_trace_le_sum_horizonOrientations
    S M coefficient a b ha hb hab

/-- The exact remaining continuum supplier for the complete-wave route.

`levelPrime_tendsto` records that the walk really is cofinal through the level
primes.  The two other fields are the two second-moment identifications: the
right side of the finite inequality tends to the full Pólya jump energy, and
its coherent trace square tends to variance. -/
structure GoldenHorizonSecondMomentLimits {Level : Type*}
    {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level) where
  metric : (k : ℕ) → HeckeEichlerMetric (G.tower (rung k))
  coefficient : (x : ℝ) → (ℝ → ℝ) → (k : ℕ) → ℕ → ℝ
  levelPrime_tendsto : Tendsto (fun k ↦ G.levelPrime (rung k)) atTop atTop
  orientationEnergy_tendsto : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ,
    IsWindow x f →
      Tendsto
        (fun k ↦ horizonOrientationEnergy (G.tower (rung k)) (metric k)
          (coefficient x f k))
        atTop (nhds (polyaWeightedEnergy f))
  coherentTrace_tendsto : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ,
    IsWindow x f →
      Tendsto
        (fun k ↦ coherentHorizonTraceSquare (G.tower (rung k))
          (coefficient x f k))
        atTop (nhds (variance f polyaMeasure))

/-- **Complete-wave close to the sharp gap.**  The finite golden involution
inequality is applied at every rung and passed through exactly the two stated
second-moment limits. -/
theorem sharpGap_of_goldenHorizonSecondMomentLimits {Level : Type*}
    {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (p₀ : Level) (i₀ : F.Orbit p₀)
    (L : GoldenHorizonSecondMomentLimits G rung) : SharpGap := by
  intro x hx f hf
  have hfinite : ∀ k : ℕ,
      (1 / 8 : ℝ) * coherentHorizonTraceSquare (G.tower (rung k))
          (L.coefficient x f k) ≤
        horizonOrientationEnergy (G.tower (rung k)) (L.metric k)
          (L.coefficient x f k) := by
    intro k
    exact eighth_coherentHorizonTraceSquare_le_orientationEnergy
      (G.tower (rung k)) (L.metric k) (L.coefficient x f k)
      (F.rootA p₀ i₀) (F.rootB p₀ i₀)
      (F.rootA_spec p₀ i₀) (F.rootB_spec p₀ i₀) (F.roots_ne p₀ i₀)
  have hleft :
      Tendsto
        (fun k ↦ (1 / 8 : ℝ) *
          coherentHorizonTraceSquare (G.tower (rung k))
            (L.coefficient x f k))
        atTop (nhds ((1 / 8 : ℝ) * variance f polyaMeasure)) :=
    tendsto_const_nhds.mul (L.coherentTrace_tendsto x hx f hf)
  exact le_of_tendsto_of_tendsto hleft
    (L.orientationEnergy_tendsto x hx f hf) (Eventually.of_forall hfinite)

/-- **The whole assembled implication.**  A cofinal golden family satisfying
the two displayed complete-wave second-moment limits proves RH through the
already-verified sharp Pólya spectral-gap equivalence. -/
theorem riemannHypothesis_of_goldenHorizonSecondMomentLimits
    {Level : Type*}
    {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (p₀ : Level) (i₀ : F.Orbit p₀)
    (L : GoldenHorizonSecondMomentLimits G rung) :
    RiemannHypothesis.RiemannHypothesis :=
  sharpGap_iff_rh.mp
    (sharpGap_of_goldenHorizonSecondMomentLimits G rung p₀ i₀ L)

#print axioms horizonOrientationEnergy_eq_eighth_trace_add_remainder
#print axioms eighth_coherentHorizonTraceSquare_le_orientationEnergy
#print axioms sharpGap_of_goldenHorizonSecondMomentLimits
#print axioms riemannHypothesis_of_goldenHorizonSecondMomentLimits

end

end RHClose.GoldenHorizonTraceClose
