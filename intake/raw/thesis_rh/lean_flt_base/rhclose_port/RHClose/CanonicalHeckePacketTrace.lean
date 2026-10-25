import RHClose.JacquetLanglandsAdelicLift
import Mathlib.Analysis.Matrix.Spectrum

/-!
# CanonicalHeckePacketTrace -- exact finite spectral packets for the RH trace

The reciprocal-Eichler normalization already makes every Brandt Hecke matrix
real symmetric.  Therefore the complete all-tooth operator is real symmetric
as well, and the spectral theorem turns its trace square into the sum of the
squares of its eigenvalues.

This removes any need to *assume* a finite packet expansion.  The remaining
RH input is analytic/arithmetic: identify this explicit nonnegative packet sum
with the compact horizon covariance along a cofinal golden-prime tower, and
control the orientation-energy limit.  No continuum limit is asserted here.
-/

namespace RHClose.CanonicalHeckePacketTrace

open Filter Matrix ProbabilityTheory
open scoped BigOperators Topology
open RiemannHypothesis RiemannHypothesis.PolyaKernel
open RHClose.InvoluteQToP
open RHClose.InvolutedBornWave
open RHClose.GlobalBornSquareChannel
open RHClose.GlobalWaveTraceEnergy
open RHClose.GoldenHorizonMirrorBoost
open RHClose.CompleteWaveTraceStitch
open RHClose.GoldenHorizonTraceClose
open RHClose.JacquetLanglandsAdelicLift
open RHClose.GoldenHorizonCovarianceQuadrature
open RHClose.PolyaWeightedIdentity
open RHClose.PolyaProbability

noncomputable section

variable {H p : ℕ}

/-- Spectral Parseval for a real Hermitian matrix: its squared trace energy is
the sum of the squared eigenvalues, with multiplicity. -/
theorem trace_mul_self_eq_sum_eigenvalues_sq
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : A.IsHermitian) :
    Matrix.trace (A * A) = ∑ i, (hA.eigenvalues i) ^ 2 := by
  conv_lhs => rw [hA.spectral_theorem]
  simp only [Unitary.conjStarAlgAut_apply]
  rw [show
      (hA.eigenvectorUnitary : Matrix n n ℝ) *
            diagonal (RCLike.ofReal ∘ hA.eigenvalues) *
          star (hA.eigenvectorUnitary : Matrix n n ℝ) *
            ((hA.eigenvectorUnitary : Matrix n n ℝ) *
              diagonal (RCLike.ofReal ∘ hA.eigenvalues) *
                star (hA.eigenvectorUnitary : Matrix n n ℝ)) =
      (hA.eigenvectorUnitary : Matrix n n ℝ) *
          (diagonal (RCLike.ofReal ∘ hA.eigenvalues) *
            diagonal (RCLike.ofReal ∘ hA.eigenvalues)) *
              star (hA.eigenvectorUnitary : Matrix n n ℝ) by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc
          (star (hA.eigenvectorUnitary : Matrix n n ℝ))
          (hA.eigenvectorUnitary : Matrix n n ℝ),
          Unitary.coe_star_mul_self, Matrix.one_mul]]
  rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul,
    Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  apply Finset.sum_congr rfl
  intro i hi
  simp [Function.comp_apply, pow_two]

/-- The complete operator in canonical reciprocal-Eichler coordinates is real
Hermitian.  This is the finite self-adjointness needed by spectral Parseval. -/
theorem canonicalCompleteAdelicOperator_isHermitian
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (support : Finset ℕ) (coefficient : ℕ → ℝ) :
    (completeAdelicOperator (canonicalNormalizedHeckeLift S M)
      support coefficient).IsHermitian := by
  show (completeAdelicOperator (canonicalNormalizedHeckeLift S M)
      support coefficient)ᴴ = _
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  unfold completeAdelicOperator
  simp only [Matrix.transpose_sum, Matrix.transpose_smul,
    canonicalNormalizedHeckeLift_adjoint]

/-- The concrete squared eigenvalue carried by one canonical finite packet. -/
def canonicalPacketContribution
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (support : Finset ℕ) (coefficient : ℕ → ℝ) (i : Fin H) : ℝ :=
  ((canonicalCompleteAdelicOperator_isHermitian S M support coefficient).eigenvalues i) ^ 2

/-- **Exact finite packet expansion.**  The full coherent trace square is the
sum of the canonical squared packet eigenvalues.  It includes multiplicities
and every cross-prime term because the complete operator is assembled before
diagonalization. -/
theorem coherentHorizonTraceSquare_eq_sum_canonicalPacketContribution
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (coefficient : ℕ → ℝ) :
    coherentHorizonTraceSquare S coefficient =
      ∑ i, canonicalPacketContribution S M (Finset.Ico 1 p)
        (coherentHorizonCoefficient p coefficient) i := by
  unfold coherentHorizonTraceSquare canonicalPacketContribution
  rw [← (canonicalNormalizedHeckeLift S M).trace_completeAdelic_sq]
  exact trace_mul_self_eq_sum_eigenvalues_sq
    (completeAdelicOperator (canonicalNormalizedHeckeLift S M)
      (Finset.Ico 1 p) (coherentHorizonCoefficient p coefficient))
    (canonicalCompleteAdelicOperator_isHermitian S M (Finset.Ico 1 p)
      (coherentHorizonCoefficient p coefficient))

/-- Each canonical packet contribution is nonnegative. -/
theorem canonicalPacketContribution_nonneg
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (support : Finset ℕ) (coefficient : ℕ → ℝ) (i : Fin H) :
    0 ≤ canonicalPacketContribution S M support coefficient i := by
  exact sq_nonneg _

/-- The canonical finite spectral expansion supplies the abstract packet
interface used by the trace adapter, without importing or assuming an
automorphic trace formula. -/
def canonicalCuspidalCutTraceExpansion
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (coefficient : ℕ → ℝ) :
    RHClose.AnthropicFLTTraceAdapter.CuspidalCutTraceExpansion where
  cutTrace := coherentHorizonTraceSquare S coefficient
  packetCount := H
  packetContribution := canonicalPacketContribution S M (Finset.Ico 1 p)
    (coherentHorizonCoefficient p coefficient)
  cutTrace_eq_packetSum :=
    coherentHorizonTraceSquare_eq_sum_canonicalPacketContribution S M coefficient

/-- Consequently the finite Brandt-to-cut-trace weld is no longer an RH
assumption: it is furnished canonically by spectral Parseval. -/
def canonicalBrandtCutTraceWeld
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (coefficient : ℕ → ℝ) :
    RHClose.AnthropicFLTTraceAdapter.BrandtCutTraceWeld S coefficient where
  toCuspidalCutTraceExpansion :=
    canonicalCuspidalCutTraceExpansion S M coefficient
  brandtTrace_eq_cutTrace := rfl

/-- After finite spectral Parseval, the old three-equality covariance weld is
constructed from just the one substantive equality that remains: the
canonical squared-packet sum equals the explicit horizon covariance. -/
def canonicalBrandtCovarianceWeld_of_packetSum_eq
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (coefficient : ℕ → ℝ) (R : ℝ) (P : ℕ) (rho f : ℝ → ℝ)
    (hmatch :
      (∑ i, canonicalPacketContribution S M (Finset.Ico 1 p)
        (coherentHorizonCoefficient p coefficient) i) =
          RHClose.GoldenHorizonCovarianceQuadrature.compactHorizonPairCovariance
            R P rho f) :
    RHClose.AnthropicFLTTraceAdapter.BrandtCovarianceWeld
      S coefficient R P rho f where
  toBrandtCutTraceWeld := canonicalBrandtCutTraceWeld S M coefficient
  packetSum_eq_covariance := hmatch

/-- Direct finite-to-continuum trace bridge.  Once the canonical packet sum
is identified with the explicit compact horizon covariance at each level,
the existing three-moment quadrature proves the coherent trace-square limit.
No automorphic cut trace is needed for this implication. -/
theorem coherentTrace_tendsto_of_canonicalPacketCovariance
    {Level : Type*}
    {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (metric : (k : ℕ) → HeckeEichlerMetric (G.tower (rung k)))
    (coefficient : ℕ → ℕ → ℝ)
    {R : ℝ} (hR : 0 ≤ R) (rho f : ℝ → ℝ)
    (h0 : CompactHorizonProfile R rho)
    (h1 : CompactHorizonProfile R (fun u ↦ rho u * f u))
    (h2 : CompactHorizonProfile R (fun u ↦ rho u * f u ^ 2))
    (hlevels : Tendsto (fun k ↦ G.levelPrime (rung k)) atTop atTop)
    (hmatch : ∀ k,
      (∑ i, canonicalPacketContribution (G.tower (rung k)) (metric k)
        (Finset.Ico 1 (G.levelPrime (rung k)))
        (coherentHorizonCoefficient (G.levelPrime (rung k))
          (coefficient k)) i) =
        compactHorizonPairCovariance R (G.levelPrime (rung k)) rho f) :
    Tendsto
      (fun k ↦ coherentHorizonTraceSquare (G.tower (rung k))
        (coefficient k))
      atTop (nhds (compactLebesgueCovariance R rho f)) := by
  rw [show
    (fun k ↦ coherentHorizonTraceSquare (G.tower (rung k))
      (coefficient k)) =
      (fun k ↦ compactHorizonPairCovariance R
        (G.levelPrime (rung k)) rho f) by
      funext k
      rw [coherentHorizonTraceSquare_eq_sum_canonicalPacketContribution]
      exact hmatch k]
  exact compactHorizonPairCovariance_tendsto_of_natCofinal
    hlevels hR rho f h0 h1 h2

/-- The second opaque moment hypothesis can be replaced by an explicit
remainder comparison.  If the coherent trace tends to Pólya variance and the
finite mirror remainder differs negligibly from the already-proved aligned
Pólya residual, then the full orientation energy tends to Pólya energy. -/
theorem orientationEnergy_tendsto_of_trace_and_remainderResidual
    {Level : Type*}
    {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (p₀ : Level) (i₀ : F.Orbit p₀)
    (metric : (k : ℕ) → HeckeEichlerMetric (G.tower (rung k)))
    (coefficient : ℕ → ℕ → ℝ)
    (hlevels : Tendsto (fun k ↦ G.levelPrime (rung k)) atTop atTop)
    {x : ℝ} (hx : 1 < x) {f : ℝ → ℝ} (hf : IsWindow x f)
    (htrace : Tendsto
      (fun k ↦ coherentHorizonTraceSquare (G.tower (rung k))
        (coefficient k))
      atTop (nhds (variance f polyaMeasure)))
    (hremainder : Tendsto
      (fun k ↦
        horizonMirrorRemainder (G.tower (rung k)) (metric k)
            (coefficient k) -
          goldenPolyaLevelResidual G rung f k)
      atTop (nhds 0)) :
    Tendsto
      (fun k ↦ horizonOrientationEnergy (G.tower (rung k)) (metric k)
        (coefficient k))
      atTop (nhds (polyaWeightedEnergy f)) := by
  have hresidual := goldenPolyaLevelResidual_tendsto G rung hlevels hx hf
  have hrem : Tendsto
      (fun k ↦ horizonMirrorRemainder (G.tower (rung k)) (metric k)
        (coefficient k))
      atTop (nhds (polyaWeightedEnergy f -
        (1 / 8 : ℝ) * variance f polyaMeasure)) := by
    have hadd := hremainder.add hresidual
    simpa only [sub_add_cancel, zero_add] using hadd
  have hscaled : Tendsto
      (fun k ↦ (1 / 8 : ℝ) *
        coherentHorizonTraceSquare (G.tower (rung k)) (coefficient k))
      atTop (nhds ((1 / 8 : ℝ) * variance f polyaMeasure)) :=
    tendsto_const_nhds.mul htrace
  have hsum := hscaled.add hrem
  rw [show
    (fun k ↦ horizonOrientationEnergy (G.tower (rung k)) (metric k)
      (coefficient k)) =
      (fun k ↦
        (1 / 8 : ℝ) * coherentHorizonTraceSquare (G.tower (rung k))
            (coefficient k) +
          horizonMirrorRemainder (G.tower (rung k)) (metric k)
            (coefficient k)) by
      funext k
      exact horizonOrientationEnergy_eq_eighth_trace_add_remainder
        (G.tower (rung k)) (metric k) (coefficient k)
        (F.rootA p₀ i₀) (F.rootB p₀ i₀)
        (F.rootA_spec p₀ i₀) (F.rootB_spec p₀ i₀)
        (F.roots_ne p₀ i₀)]
  convert hsum using 1
  all_goals ring_nf

/-- The unsplit parallelogram identity gives a stronger finite lower bound
than the golden extraction: half of the coherent trace square is already
bounded by the two-orientation energy. -/
theorem half_coherentHorizonTraceSquare_le_orientationEnergy
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (coefficient : ℕ → ℝ) :
    (1 / 2 : ℝ) * coherentHorizonTraceSquare S coefficient ≤
      horizonOrientationEnergy S M coefficient := by
  let weight : Fin H → ℝ := fun j ↦ 1 / M.weight j
  let coherent : ℕ → ℝ := coherentHorizonCoefficient p coefficient
  have htrace :
      (∑ i, weightedNormSquare weight
        (completeHeckeWave S (Finset.Ico 1 p) coherent
          (eichlerCoordinate M i))) =
        coherentHorizonTraceSquare S coefficient := by
    have h := sum_completeWave_photonLoad_eq_trace_operator_sq
      S M (Finset.Ico 1 p) coherent
    simp_rw [weightedPhotonLoad_eq_weightedNormSquare] at h
    simpa only [coherentHorizonTraceSquare] using h
  rw [← htrace, Finset.mul_sum]
  unfold horizonOrientationEnergy
  apply Finset.sum_le_sum
  intro i hi
  let plus := forwardCompleteHorizonWave S coefficient (eichlerCoordinate M i)
  let minus := reflectedCompleteHorizonWave S coefficient (eichlerCoordinate M i)
  have hpar := weightedNormSquare_add_sub weight plus minus
  have hdiff : 0 ≤ weightedNormSquare weight (plus - minus) :=
    weightedNormSquare_nonneg weight (plus - minus)
      (fun j ↦ one_div_nonneg.mpr (M.weight_pos j).le)
  have hcoherent : plus + minus =
      completeHeckeWave S (Finset.Ico 1 p) coherent
        (eichlerCoordinate M i) := by
    exact forward_add_reflected_eq_coherentWave S coefficient
      (eichlerCoordinate M i)
  change (1 / 2 : ℝ) * weightedNormSquare weight
      (completeHeckeWave S (Finset.Ico 1 p) coherent
        (eichlerCoordinate M i)) ≤
    weightedNormSquare weight plus + weightedNormSquare weight minus
  rw [← hcoherent, hpar]
  linarith

/-- The analytic inequality forced by the complete two-orientation trace
architecture.  Its constant is `1/2`, four times the desired golden `1/8`. -/
def StrongHalfGap : Prop :=
  ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
    (1 / 2 : ℝ) * variance f polyaMeasure ≤ polyaWeightedEnergy f

/-- Any supplier satisfying the two limits of the complete trace route would
prove the much stronger half-gap, directly from the finite parallelogram
bound.  This is a structural diagnostic on that route, independent of FLT or
Jacquet--Langlands. -/
theorem strongHalfGap_of_goldenHorizonSecondMomentLimits
    {Level : Type*}
    {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (L : GoldenHorizonSecondMomentLimits G rung) : StrongHalfGap := by
  intro x hx f hf
  have hfinite : ∀ k : ℕ,
      (1 / 2 : ℝ) * coherentHorizonTraceSquare (G.tower (rung k))
          (L.coefficient x f k) ≤
        horizonOrientationEnergy (G.tower (rung k)) (L.metric k)
          (L.coefficient x f k) := by
    intro k
    exact half_coherentHorizonTraceSquare_le_orientationEnergy
      (G.tower (rung k)) (L.metric k) (L.coefficient x f k)
  have hleft : Tendsto
      (fun k ↦ (1 / 2 : ℝ) *
        coherentHorizonTraceSquare (G.tower (rung k))
          (L.coefficient x f k))
      atTop (nhds ((1 / 2 : ℝ) * variance f polyaMeasure)) :=
    tendsto_const_nhds.mul (L.coherentTrace_tendsto x hx f hf)
  exact le_of_tendsto_of_tendsto hleft
    (L.orientationEnergy_tendsto x hx f hf) (Eventually.of_forall hfinite)

/-- A single admissible window below the half-gap rules out the complete
two-orientation second-moment supplier.  This theorem does not assert that
such a certified witness has already been constructed. -/
theorem no_goldenHorizonSecondMomentLimits_of_halfGap_counterexample
    {Level : Type*}
    {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (x : ℝ) (hx : 1 < x) (f : ℝ → ℝ) (hf : IsWindow x f)
    (hcounter : polyaWeightedEnergy f <
      (1 / 2 : ℝ) * variance f polyaMeasure) :
    GoldenHorizonSecondMomentLimits G rung → False := by
  intro L
  exact (not_le_of_gt hcounter)
    (strongHalfGap_of_goldenHorizonSecondMomentLimits G rung L x hx f hf)

#print axioms trace_mul_self_eq_sum_eigenvalues_sq
#print axioms canonicalCompleteAdelicOperator_isHermitian
#print axioms coherentHorizonTraceSquare_eq_sum_canonicalPacketContribution
#print axioms canonicalPacketContribution_nonneg
#print axioms canonicalCuspidalCutTraceExpansion
#print axioms canonicalBrandtCutTraceWeld
#print axioms canonicalBrandtCovarianceWeld_of_packetSum_eq
#print axioms coherentTrace_tendsto_of_canonicalPacketCovariance
#print axioms orientationEnergy_tendsto_of_trace_and_remainderResidual
#print axioms half_coherentHorizonTraceSquare_le_orientationEnergy
#print axioms strongHalfGap_of_goldenHorizonSecondMomentLimits
#print axioms no_goldenHorizonSecondMomentLimits_of_halfGap_counterexample

end

end RHClose.CanonicalHeckePacketTrace
