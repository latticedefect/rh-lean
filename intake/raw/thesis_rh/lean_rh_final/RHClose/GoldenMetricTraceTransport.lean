import RHClose.CompleteWaveTraceStitch
import RHClose.HeckeEnergyGram
import RHClose.SignedMetricCovariantGolden

/-!
# GoldenMetricTraceTransport -- trace through a metric-corrected golden packet

The concrete level-167 construction supplies two exact identities: an
isometric embedding of the octant `A₂` plane into the reciprocal-Eichler
Brandt module, and an intertwining identity for the Hecke action.  This file
extracts the general consequence needed by the trace route.

If `Eᵀ D E = G` and `B E = E A`, then the metric left inverse

`G⁻¹ Eᵀ D`

compresses `B` back to `A`.  In particular, the trace of the compressed
operator and of its square are exactly `trace A` and `trace (A²)`.  The same
statement holds after assembling the complete finite Hecke sum, so every
cross-shell term is retained before the square is taken.

These are algebraic transport theorems, not an assertion that the required
golden packet exists at a cofinal family of golden level primes.  The varying
levels are the golden primes `P`; the prime-wave specialization contains every
prime `Q ≤ P`, while the general finite-support theorem also permits the
prime-power teeth.  Constructing that levelwise family and proving the
continuum trace limits remain separate.
-/

namespace RHClose.GoldenMetricTraceTransport

open Matrix
open scoped BigOperators
open RHClose.InvoluteQToP
open RHClose.InvolutedBornWave
open RHClose.CompleteWaveTraceStitch
open RHClose.MetricCovariantGolden
open RHClose.SignedMetricCovariantGolden

noncomputable section

/-- The inverse of the octant `A₂` Gram matrix. -/
def octantGramInv : Matrix (Fin 2) (Fin 2) ℝ :=
  !![2 / 3, 1 / 3; 1 / 3, 2 / 3]

theorem octantGramInv_mul_octantGram :
    octantGramInv * octantGram = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [octantGramInv, octantGram, Matrix.mul_apply, Fin.sum_univ_two]

/-- The metric compression of an ambient operator through an embedded
two-dimensional packet. -/
def metricCompression {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D B : Matrix ι ι ℝ) (E : Matrix ι (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  octantGramInv * (E.transpose * D * B * E)

/-- Isometry plus intertwining makes metric compression exact. -/
theorem metricCompression_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D B : Matrix ι ι ℝ) (E : Matrix ι (Fin 2) ℝ)
    (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hmetric : E.transpose * D * E = octantGram)
    (hintertwines : B * E = E * A) :
    metricCompression D B E = A := by
  unfold metricCompression
  calc
    octantGramInv * (E.transpose * D * B * E) =
        octantGramInv * ((E.transpose * D * E) * A) := by
      simp only [Matrix.mul_assoc, hintertwines]
    _ = octantGramInv * (octantGram * A) := by rw [hmetric]
    _ = (octantGramInv * octantGram) * A := by rw [Matrix.mul_assoc]
    _ = A := by rw [octantGramInv_mul_octantGram, Matrix.one_mul]

/-- The metric-compressed ambient trace is the intrinsic packet trace. -/
theorem trace_metricCompression_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D B : Matrix ι ι ℝ) (E : Matrix ι (Fin 2) ℝ)
    (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hmetric : E.transpose * D * E = octantGram)
    (hintertwines : B * E = E * A) :
    Matrix.trace (metricCompression D B E) = Matrix.trace A := by
  rw [metricCompression_eq D B E A hmetric hintertwines]

/-- Squaring in the ambient module before compression retains the complete
packet square. -/
theorem trace_metricCompression_sq_eq
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D B : Matrix ι ι ℝ) (E : Matrix ι (Fin 2) ℝ)
    (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hmetric : E.transpose * D * E = octantGram)
    (hintertwines : B * E = E * A) :
    Matrix.trace (metricCompression D (B * B) E) =
      Matrix.trace (A * A) := by
  apply trace_metricCompression_eq D (B * B) E (A * A) hmetric
  calc
    (B * B) * E = B * (B * E) := by rw [Matrix.mul_assoc]
    _ = B * (E * A) := by rw [hintertwines]
    _ = (B * E) * A := by rw [Matrix.mul_assoc]
    _ = (E * A) * A := by rw [hintertwines]
    _ = E * (A * A) := by rw [Matrix.mul_assoc]

variable {H p : ℕ} {Level : Type*}

/-- An actual metric-corrected embedding of one signed golden Hecke packet.
Unlike the abstract shell family, this structure includes the missing map
into the ambient Brandt module and requires every Hecke shell to intertwine. -/
structure GoldenHeckeMetricEmbedding
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (F : SignedGoldenShellFamily Level) (P : Level) where
  embed : Matrix (Fin H) (Fin 2) ℝ
  isometry : embed.transpose * RHClose.HeckeEnergyGram.normGram M * embed =
    octantGram
  intertwines : ∀ n : ℕ,
    realHeckeMatrix S n * embed = embed * F.sourceAction P n

/-- The intrinsic two-dimensional complete Hecke operator. -/
def goldenCompleteOperator (F : SignedGoldenShellFamily Level) (P : Level)
    (support : Finset ℕ) (coefficient : ℕ → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  ∑ n ∈ support, coefficient n • F.sourceAction P n

/-- The actual complete ambient Hecke sum intertwines with the complete
golden packet sum. -/
theorem GoldenHeckeMetricEmbedding.complete_intertwines
    {S : InvolutedHeckeTower H p} {M : HeckeEichlerMetric S}
    {F : SignedGoldenShellFamily Level} {P : Level}
    (E : GoldenHeckeMetricEmbedding S M F P)
    (support : Finset ℕ) (coefficient : ℕ → ℝ) :
    completeHeckeOperator S support coefficient * E.embed =
      E.embed * goldenCompleteOperator F P support coefficient := by
  unfold completeHeckeOperator goldenCompleteOperator
  simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul,
    Matrix.mul_smul, E.intertwines]

/-- Trace of the metric-compressed complete ambient sum equals the intrinsic
golden-packet trace. -/
theorem GoldenHeckeMetricEmbedding.complete_trace_eq
    {S : InvolutedHeckeTower H p} {M : HeckeEichlerMetric S}
    {F : SignedGoldenShellFamily Level} {P : Level}
    (E : GoldenHeckeMetricEmbedding S M F P)
    (support : Finset ℕ) (coefficient : ℕ → ℝ) :
    Matrix.trace (metricCompression (RHClose.HeckeEnergyGram.normGram M)
      (completeHeckeOperator S support coefficient) E.embed) =
    Matrix.trace (goldenCompleteOperator F P support coefficient) := by
  exact trace_metricCompression_eq _ _ _ _ E.isometry
    (E.complete_intertwines support coefficient)

/-- Trace of the square of the assembled ambient sum equals the square of
the assembled packet sum.  Thus all cross-prime interference survives the
metric transport. -/
theorem GoldenHeckeMetricEmbedding.complete_square_trace_eq
    {S : InvolutedHeckeTower H p} {M : HeckeEichlerMetric S}
    {F : SignedGoldenShellFamily Level} {P : Level}
    (E : GoldenHeckeMetricEmbedding S M F P)
    (support : Finset ℕ) (coefficient : ℕ → ℝ) :
    Matrix.trace (metricCompression (RHClose.HeckeEnergyGram.normGram M)
      (completeHeckeOperator S support coefficient *
        completeHeckeOperator S support coefficient) E.embed) =
    Matrix.trace (goldenCompleteOperator F P support coefficient *
      goldenCompleteOperator F P support coefficient) := by
  exact trace_metricCompression_sq_eq _ _ _ _ E.isometry
    (E.complete_intertwines support coefficient)

/-! ## The selected golden-prime tower

This wrapper deliberately ranges only over the levels already indexed by a
`GoldenPrimeWaveFamily`.  Each such level is prime because its
`InvolutedHeckeTower` contains `level_prime`; the intended `Level` is the
subtype of resonance levels carrying the factor `X²+X-1`, not the later
broader inert-prime convention `(5/P)=-1`.  No embedding at a non-resonant
prime is requested by this specialization.  The broader all-prime tower from
the global proof path remains expressible by allowing `Orbit P` to be empty.
-/

/-- One metric-corrected packet embedding at every selected golden prime.
This is useful when a distinguished packet has been chosen, but it does not
yet account for levels containing several golden-orbit copies. -/
structure SingleGoldenPrimeMetricTraceFamily
    {O : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily O) (F : SignedGoldenShellFamily Level) where
  metric : (P : Level) → HeckeEichlerMetric (G.tower P)
  packet : (P : Level) →
    GoldenHeckeMetricEmbedding (G.tower P) (metric P) F P

/-- At every golden-prime rung, the square of the full inner Hecke sum has
exactly the intrinsic golden-packet trace. -/
theorem SingleGoldenPrimeMetricTraceFamily.complete_square_trace_eq
    {O : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    {G : GoldenPrimeWaveFamily O} {F : SignedGoldenShellFamily Level}
    (T : SingleGoldenPrimeMetricTraceFamily G F) (P : Level)
    (support : Finset ℕ) (coefficient : ℕ → ℝ) :
    Matrix.trace (metricCompression
      (RHClose.HeckeEnergyGram.normGram (T.metric P))
      (completeHeckeOperator (G.tower P) support coefficient *
        completeHeckeOperator (G.tower P) support coefficient)
      (T.packet P).embed) =
    Matrix.trace (goldenCompleteOperator F P support coefficient *
      goldenCompleteOperator F P support coefficient) :=
  (T.packet P).complete_square_trace_eq support coefficient

/-- The exact moving-wave specialization: at a golden level prime `P`, retain
all and only the Hecke primes `Q ≤ P` before squaring and taking the packet
trace. -/
theorem SingleGoldenPrimeMetricTraceFamily.primeWave_square_trace_eq
    {O : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    {G : GoldenPrimeWaveFamily O} {F : SignedGoldenShellFamily Level}
    (T : SingleGoldenPrimeMetricTraceFamily G F) (P : Level)
    (coefficient : ℕ → ℝ) :
    Matrix.trace (metricCompression
      (RHClose.HeckeEnergyGram.normGram (T.metric P))
      (completeHeckeOperator (G.tower P)
          (primeWaveSupport (G.levelPrime P)) coefficient *
        completeHeckeOperator (G.tower P)
          (primeWaveSupport (G.levelPrime P)) coefficient)
      (T.packet P).embed) =
    Matrix.trace
      (goldenCompleteOperator F P (primeWaveSupport (G.levelPrime P))
          coefficient *
        goldenCompleteOperator F P (primeWaveSupport (G.levelPrime P))
          coefficient) :=
  T.complete_square_trace_eq P (primeWaveSupport (G.levelPrime P)) coefficient

/-! ## Every golden orbit copy, with multiplicity

`GoldenOrbitFamily.Orbit P` is retained here because some golden primes carry
more than one copy of the quadratic factor.  The shell coefficients and the
embedding are indexed by the dependent pair `⟨P,i⟩`, so no copy is silently
identified with another.  Pairwise metric orthogonality is recorded because
it is needed when these packet traces are reassembled as a sector of the full
ambient trace.
-/

/-- Metric-corrected embeddings of every golden-orbit copy at every selected
golden prime. -/
structure GoldenPrimeMetricTraceFamily
    {O : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily O)
    (F : SignedGoldenShellFamily (Sigma O.Orbit)) where
  metric : (P : Level) → HeckeEichlerMetric (G.tower P)
  packet : (P : Level) → (i : O.Orbit P) →
    GoldenHeckeMetricEmbedding (G.tower P) (metric P) F ⟨P, i⟩
  pairwise_orthogonal : ∀ P i j, i ≠ j →
    (packet P i).embed.transpose * RHClose.HeckeEnergyGram.normGram (metric P) *
        (packet P j).embed = 0

/-- Each golden copy satisfies the exact all-`Q ≤ P` moving-wave trace
identity. -/
theorem GoldenPrimeMetricTraceFamily.orbit_primeWave_square_trace_eq
    {O : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    {G : GoldenPrimeWaveFamily O}
    {F : SignedGoldenShellFamily (Sigma O.Orbit)}
    (T : GoldenPrimeMetricTraceFamily G F) (P : Level) (i : O.Orbit P)
    (coefficient : ℕ → ℝ) :
    Matrix.trace (metricCompression
      (RHClose.HeckeEnergyGram.normGram (T.metric P))
      (completeHeckeOperator (G.tower P)
          (primeWaveSupport (G.levelPrime P)) coefficient *
        completeHeckeOperator (G.tower P)
          (primeWaveSupport (G.levelPrime P)) coefficient)
      (T.packet P i).embed) =
    Matrix.trace
      (goldenCompleteOperator F ⟨P, i⟩
          (primeWaveSupport (G.levelPrime P)) coefficient *
        goldenCompleteOperator F ⟨P, i⟩
          (primeWaveSupport (G.levelPrime P)) coefficient) :=
  (T.packet P i).complete_square_trace_eq
    (primeWaveSupport (G.levelPrime P)) coefficient

/-- Summing the packet identity over every golden orbit preserves the actual
multiplicity at the level prime. -/
theorem GoldenPrimeMetricTraceFamily.sum_orbit_primeWave_square_trace_eq
    {O : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    {G : GoldenPrimeWaveFamily O}
    {F : SignedGoldenShellFamily (Sigma O.Orbit)}
    (T : GoldenPrimeMetricTraceFamily G F) (P : Level)
    (coefficient : ℕ → ℝ) :
    letI := G.orbitFintype P
    (∑ i : O.Orbit P,
      Matrix.trace (metricCompression
        (RHClose.HeckeEnergyGram.normGram (T.metric P))
        (completeHeckeOperator (G.tower P)
            (primeWaveSupport (G.levelPrime P)) coefficient *
          completeHeckeOperator (G.tower P)
            (primeWaveSupport (G.levelPrime P)) coefficient)
        (T.packet P i).embed)) =
      ∑ i : O.Orbit P,
        Matrix.trace
          (goldenCompleteOperator F ⟨P, i⟩
              (primeWaveSupport (G.levelPrime P)) coefficient *
            goldenCompleteOperator F ⟨P, i⟩
              (primeWaveSupport (G.levelPrime P)) coefficient) := by
  letI := G.orbitFintype P
  apply Finset.sum_congr rfl
  intro i hi
  exact T.orbit_primeWave_square_trace_eq P i coefficient

#print axioms octantGramInv_mul_octantGram
#print axioms metricCompression_eq
#print axioms trace_metricCompression_eq
#print axioms trace_metricCompression_sq_eq
#print axioms GoldenHeckeMetricEmbedding.complete_intertwines
#print axioms GoldenHeckeMetricEmbedding.complete_trace_eq
#print axioms GoldenHeckeMetricEmbedding.complete_square_trace_eq
#print axioms SingleGoldenPrimeMetricTraceFamily.complete_square_trace_eq
#print axioms SingleGoldenPrimeMetricTraceFamily.primeWave_square_trace_eq
#print axioms GoldenPrimeMetricTraceFamily.orbit_primeWave_square_trace_eq
#print axioms GoldenPrimeMetricTraceFamily.sum_orbit_primeWave_square_trace_eq

end

end RHClose.GoldenMetricTraceTransport
