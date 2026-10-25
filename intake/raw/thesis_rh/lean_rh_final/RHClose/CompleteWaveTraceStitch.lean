import RHClose.GlobalWaveTraceEnergy
import RHClose.InvolutedBornWave
import RHClose.GoldenHorizonMirrorBoost

/-!
# CompleteWaveTraceStitch -- the complete Born Gram is the full trace square

The complete Born-wave modules retain every cross-index height pairing, while
`GlobalWaveTraceEnergy` works with traces over the reciprocal-Eichler
orthonormal coordinate basis.  This file identifies those two presentations.

For the canonical coordinates `sqrt(weight i) * e_i`, summing

`<T_m e_i, T_n e_i>`

over `i` is exactly `trace(T_m T_n)`.  Consequently, summing the complete
Born photon load over that already-existing basis is the trace of the square
of the complete Hecke operator.  No extra cross-packet tight-frame or Heegner
orthogonality hypothesis is required for this finite identity.

This is a finite assembly theorem.  It does not identify the resulting trace
square with the continuum Polya variance or provide a cofinal arithmetic
tower, and therefore does not prove RH.
-/

namespace RHClose.CompleteWaveTraceStitch

open Matrix
open scoped BigOperators
open RHClose.InvoluteQToP
open RHClose.InvolutedBornWave
open RHClose.GlobalBornSquareChannel
open RHClose.GlobalWaveTraceEnergy
open RHClose.GoldenHorizonMirrorBoost
open RHClose.GoldenEighth

noncomputable section

variable {H p : ℕ}

/-- The trace pairing of two real Hecke operators. -/
def waveTraceProduct (S : InvolutedHeckeTower H p) (m n : ℕ) : ℝ :=
  Matrix.trace (realHeckeMatrix S m * realHeckeMatrix S n)

/-- The single operator obtained by assembling every tooth before squaring. -/
def completeHeckeOperator (S : InvolutedHeckeTower H p)
    (support : Finset ℕ) (coefficient : ℕ → ℝ) :
    Matrix (Fin H) (Fin H) ℝ :=
  ∑ n ∈ support, coefficient n • realHeckeMatrix S n

/-- Acting with the assembled operator is definitionally the complete Hecke
wave. -/
theorem completeHeckeOperator_mulVec
    (S : InvolutedHeckeTower H p) (support : Finset ℕ)
    (coefficient : ℕ → ℝ) (psi : Fin H → ℝ) :
    completeHeckeOperator S support coefficient *ᵥ psi =
      completeHeckeWave S support coefficient psi := by
  simp [completeHeckeOperator, completeHeckeWave,
    Matrix.sum_mulVec, Matrix.smul_mulVec]

/-- Squaring after assembly retains the full double sum of cross-tooth
products. -/
theorem completeHeckeOperator_sq
    (S : InvolutedHeckeTower H p) (support : Finset ℕ)
    (coefficient : ℕ → ℝ) :
    completeHeckeOperator S support coefficient *
        completeHeckeOperator S support coefficient =
      ∑ m ∈ support, ∑ n ∈ support,
        (coefficient m * coefficient n) •
          (realHeckeMatrix S m * realHeckeMatrix S n) := by
  unfold completeHeckeOperator
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- The trace of the assembled operator square is the complete trace-product
Gram. -/
theorem trace_completeHeckeOperator_sq
    (S : InvolutedHeckeTower H p) (support : Finset ℕ)
    (coefficient : ℕ → ℝ) :
    Matrix.trace (completeHeckeOperator S support coefficient *
      completeHeckeOperator S support coefficient) =
      ∑ m ∈ support, ∑ n ∈ support,
        coefficient m * coefficient n * waveTraceProduct S m n := by
  rw [completeHeckeOperator_sq]
  simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
    waveTraceProduct]

/-- On coprime indices the complete trace-product kernel collapses to the
ordinary Hecke trace by the tower's existing multiplicativity law. -/
theorem waveTraceProduct_eq_waveTrace_of_coprime
    (S : InvolutedHeckeTower H p) (m n : ℕ) (hcop : Nat.Coprime m n) :
    waveTraceProduct S m n = waveTrace S (m * n) := by
  have hmul : realHeckeMatrix S m * realHeckeMatrix S n =
      realHeckeMatrix S (m * n) := by
    have hmulR := congrArg
      (fun A : Matrix (Fin H) (Fin H) ℤ => A.map (Int.cast : ℤ → ℝ))
      (S.toHeckeTower.multiplicative m n hcop)
    change (S.toHeckeTower.T m * S.toHeckeTower.T n).map
        (Int.cast : ℤ → ℝ) =
      (S.toHeckeTower.T (m * n)).map (Int.cast : ℤ → ℝ) at hmulR
    rw [Matrix.map_mul_intCast] at hmulR
    simpa [realHeckeMatrix] using hmulR
  unfold waveTraceProduct
  rw [hmul]
  simp [waveTrace, realHeckeMatrix, Matrix.trace]

/-- The real trace product is the cast of the integral Hecke trace product. -/
theorem waveTraceProduct_eq_intTrace
    (S : InvolutedHeckeTower H p) (m n : ℕ) :
    waveTraceProduct S m n =
      (((S.toHeckeTower.T m * S.toHeckeTower.T n).trace : ℤ) : ℝ) := by
  unfold waveTraceProduct realHeckeMatrix
  rw [← Matrix.map_mul_intCast]
  simp [Matrix.trace]

/-- At a good prime the diagonal Born trace contains the exact scalar identity
channel `q * H`, not an estimate. -/
theorem waveTraceProduct_prime_sq
    (S : InvolutedHeckeTower H p) (q : ℕ)
    (hq : Nat.Prime q) (hgood : ¬ q ∣ p) :
    waveTraceProduct S q q = waveTrace S (q ^ 2) + q * H := by
  rw [waveTraceProduct_eq_intTrace]
  rw [RHClose.GlobalBornSquareChannel.hecke_prime_square
    S.toHeckeTower q hq hgood]
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one]
  simp [waveTrace]

/-- The shared-prime-power product is reduced by the existing Ihara/Hecke
recursion.  This is the non-coprime step needed when the complete trace square
contains two teeth supported at the same good prime. -/
theorem realHeckeMatrix_prime_mul_primePow
    (S : InvolutedHeckeTower H p) (q k : ℕ)
    (hq : Nat.Prime q) (hgood : ¬ q ∣ p) :
    realHeckeMatrix S q * realHeckeMatrix S (q ^ (k + 1)) =
      realHeckeMatrix S (q ^ (k + 2)) +
        (q : ℝ) • realHeckeMatrix S (q ^ k) := by
  have hrec := S.toHeckeTower.recursion q k hq hgood
  have hrec' :
      S.toHeckeTower.T q * S.toHeckeTower.T (q ^ (k + 1)) =
        S.toHeckeTower.T (q ^ (k + 2)) +
          (q : ℤ) • S.toHeckeTower.T (q ^ k) := by
    rw [hrec]
    abel
  have hcast := congrArg (Int.castRingHom ℝ).mapMatrix hrec'
  simp only [RingHom.mapMatrix_apply, map_add, map_zsmul, Matrix.map_mul] at hcast
  change (S.toHeckeTower.T q).map (Int.cast : ℤ → ℝ) *
      (S.toHeckeTower.T (q ^ (k + 1))).map (Int.cast : ℤ → ℝ) =
    (S.toHeckeTower.T (q ^ (k + 2))).map (Int.cast : ℤ → ℝ) +
      (q : ℝ) • (S.toHeckeTower.T (q ^ k)).map (Int.cast : ℤ → ℝ)
  simpa only [natCast_zsmul, Nat.cast_smul_eq_nsmul] using hcast

/-- Trace form of the shared-prime-power recurrence. -/
theorem waveTraceProduct_prime_mul_primePow
    (S : InvolutedHeckeTower H p) (q k : ℕ)
    (hq : Nat.Prime q) (hgood : ¬ q ∣ p) :
    waveTraceProduct S q (q ^ (k + 1)) =
      waveTrace S (q ^ (k + 2)) +
        q * waveTrace S (q ^ k) := by
  unfold waveTraceProduct
  rw [realHeckeMatrix_prime_mul_primePow S q k hq hgood,
    Matrix.trace_add, Matrix.trace_smul]
  simp only [smul_eq_mul]
  simp [waveTrace, realHeckeMatrix, Matrix.trace]

/-- One reciprocal-Eichler orthonormal coordinate turns the height pairing
into the corresponding diagonal entry of the operator product. -/
theorem heightGram_eichlerCoordinate_eq_product_diag
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (m n : ℕ) (i : Fin H) :
    RHClose.DeBruijnBudget.heightGram M.toHeckeInnerProduct
        (eichlerCoordinate M i) m n =
      (realHeckeMatrix S m * realHeckeMatrix S n) i i := by
  unfold RHClose.DeBruijnBudget.heightGram
  rw [M.toHeckeInnerProduct.selfAdjoint]
  rw [Matrix.mulVec_mulVec]
  change M.toHeckeInnerProduct.ip (eichlerCoordinate M i)
      ((realHeckeMatrix S m * realHeckeMatrix S n) *ᵥ
        eichlerCoordinate M i) = _
  change (∑ j, eichlerCoordinate M i j *
      (((realHeckeMatrix S m * realHeckeMatrix S n) *ᵥ
        eichlerCoordinate M i) j) / M.weight j) = _
  rw [Finset.sum_eq_single i]
  · simp only [eichlerCoordinate, if_pos, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single i]
    · rw [if_pos rfl]
      field_simp [(M.weight_pos i).ne']
      rw [Real.sq_sqrt (M.weight_pos i).le]
      ring
    · intro j _ hji
      simp [hji]
    · simp
  · intro j _ hji
    simp [eichlerCoordinate, hji]
  · simp

/-- Parseval over the existing reciprocal-Eichler coordinates: the sum of
all height-Gram entries is the trace product. -/
theorem sum_heightGram_eichlerCoordinate_eq_waveTraceProduct
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (m n : ℕ) :
    (∑ i, RHClose.DeBruijnBudget.heightGram M.toHeckeInnerProduct
      (eichlerCoordinate M i) m n) = waveTraceProduct S m n := by
  simp_rw [heightGram_eichlerCoordinate_eq_product_diag S M m n]
  rfl

/-- The complete cross-index Gram, summed over the canonical basis, is the
coefficient contraction of the Hecke trace-product kernel. -/
theorem sum_complete_heightGram_eq_traceProductGram
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (support : Finset ℕ) (coefficient : ℕ → ℝ) :
    (∑ i, ∑ m ∈ support, ∑ n ∈ support,
      coefficient m * coefficient n *
        RHClose.DeBruijnBudget.heightGram M.toHeckeInnerProduct
          (eichlerCoordinate M i) m n) =
      ∑ m ∈ support, ∑ n ∈ support,
        coefficient m * coefficient n * waveTraceProduct S m n := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  rw [← Finset.mul_sum]
  rw [sum_heightGram_eichlerCoordinate_eq_waveTraceProduct S M m n]

/-- **Full-basis Born/trace stitch.** Summing the complete Born photon load
over the existing reciprocal-Eichler orthonormal coordinates is exactly the
full trace-product Gram, retaining every cross-tooth term. -/
theorem sum_completeWave_photonLoad_eq_traceProductGram
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (support : Finset ℕ) (coefficient : ℕ → ℝ) :
    (∑ i, weightedPhotonLoad (fun j => 1 / M.weight j)
      (completeHeckeWave S support coefficient (eichlerCoordinate M i))) =
      ∑ m ∈ support, ∑ n ∈ support,
        coefficient m * coefficient n * waveTraceProduct S m n := by
  simp_rw [completeWave_photonLoad_eq_heightGram S M support coefficient]
  exact sum_complete_heightGram_eq_traceProductGram S M support coefficient

/-- The strongest finite assembly: the full-basis Born load is literally the
trace of the square of the one operator formed before any mode or tooth is
split. -/
theorem sum_completeWave_photonLoad_eq_trace_operator_sq
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (support : Finset ℕ) (coefficient : ℕ → ℝ) :
    (∑ i, weightedPhotonLoad (fun j => 1 / M.weight j)
      (completeHeckeWave S support coefficient (eichlerCoordinate M i))) =
      Matrix.trace (completeHeckeOperator S support coefficient *
        completeHeckeOperator S support coefficient) := by
  rw [sum_completeWave_photonLoad_eq_traceProductGram S M support coefficient]
  exact (trace_completeHeckeOperator_sq S support coefficient).symm

/-- Dirac/Born positivity in the joined coordinates: the trace square of the
complete assembled Hecke operator is nonnegative because it is the sum of the
actual reciprocal-Eichler norm squares of its columns. -/
theorem trace_completeHeckeOperator_sq_nonneg
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (support : Finset ℕ) (coefficient : ℕ → ℝ) :
    0 ≤ Matrix.trace (completeHeckeOperator S support coefficient *
      completeHeckeOperator S support coefficient) := by
  rw [← sum_completeWave_photonLoad_eq_trace_operator_sq
    S M support coefficient]
  apply Finset.sum_nonneg
  intro i hi
  unfold weightedPhotonLoad pointwiseSquare
  apply Finset.sum_nonneg
  intro j hj
  exact mul_nonneg (one_div_nonneg.mpr (M.weight_pos j).le) (sq_nonneg _)

/-! ## The complete horizon involution, now in trace-square coordinates -/

/-- The coefficient of a tooth in the coherent sum of the two normalized
horizon orientations. -/
def coherentHorizonCoefficient (p : ℕ) (coefficient : ℕ → ℝ) (n : ℕ) : ℝ :=
  forwardHorizonCoefficient p coefficient n +
    reflectedHorizonCoefficient p coefficient n

/-- Adding the two complete horizon waves is the same as adding their
coefficients first and applying the complete Hecke operator once.  In
particular, no cross-tooth term is discarded by the orientation split. -/
theorem forward_add_reflected_eq_coherentWave
    (S : InvolutedHeckeTower H p) (coefficient : ℕ → ℝ)
    (psi : Fin H → ℝ) :
    forwardCompleteHorizonWave S coefficient psi +
        reflectedCompleteHorizonWave S coefficient psi =
      completeHeckeWave S (Finset.Ico 1 p)
        (coherentHorizonCoefficient p coefficient) psi := by
  classical
  funext i
  unfold forwardCompleteHorizonWave reflectedCompleteHorizonWave
    completeHeckeWave coherentHorizonCoefficient
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  simp only [smul_eq_mul]
  ring

/-- **Full-basis horizon/trace assembly.** Sum both normalized horizon
orientations over the reciprocal-Eichler coordinate basis. The result is
exactly one eighth of the trace square of the coherent all-tooth operator,
plus the explicit sum of the nonnegative golden mirror remainders.

This is the finite identity suggested by assembling before splitting: the
endpoint involution acts on a complete `Q^e < p` wave, and ordinary Parseval
turns its coherent Born photon load into a trace square. -/
theorem sum_horizonOrientations_eq_eighth_trace_add_remainder
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (coefficient : ℕ → ℝ)
    (a b : ℝ) (ha : a ^ 2 + a - 1 = 0) (hb : b ^ 2 + b - 1 = 0)
    (hab : a ≠ b) :
    (∑ i,
        (weightedNormSquare (fun j => 1 / M.weight j)
            (forwardCompleteHorizonWave S coefficient
              (eichlerCoordinate M i)) +
          weightedNormSquare (fun j => 1 / M.weight j)
            (reflectedCompleteHorizonWave S coefficient
              (eichlerCoordinate M i)))) =
      (1 / 8 : ℝ) *
          Matrix.trace
            (completeHeckeOperator S (Finset.Ico 1 p)
                (coherentHorizonCoefficient p coefficient) *
              completeHeckeOperator S (Finset.Ico 1 p)
                (coherentHorizonCoefficient p coefficient)) +
        ∑ i, completeHorizonGoldenRemainder (fun j => 1 / M.weight j)
          (forwardCompleteHorizonWave S coefficient
            (eichlerCoordinate M i))
          (reflectedCompleteHorizonWave S coefficient
            (eichlerCoordinate M i)) := by
  let weight : Fin H → ℝ := fun j => 1 / M.weight j
  let coherent : ℕ → ℝ := coherentHorizonCoefficient p coefficient
  have hsplit :
      (∑ i,
          (weightedNormSquare weight
              (forwardCompleteHorizonWave S coefficient
                (eichlerCoordinate M i)) +
            weightedNormSquare weight
              (reflectedCompleteHorizonWave S coefficient
                (eichlerCoordinate M i)))) =
        (∑ i,
          ((1 / 8 : ℝ) * weightedNormSquare weight
              (completeHeckeWave S (Finset.Ico 1 p) coherent
                (eichlerCoordinate M i)) +
            completeHorizonGoldenRemainder weight
              (forwardCompleteHorizonWave S coefficient
                (eichlerCoordinate M i))
              (reflectedCompleteHorizonWave S coefficient
                (eichlerCoordinate M i)))) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hgold := completeOrientations_eq_goldenPhoton_add_remainder
      weight
      (forwardCompleteHorizonWave S coefficient (eichlerCoordinate M i))
      (reflectedCompleteHorizonWave S coefficient (eichlerCoordinate M i))
      a b ha hb hab
    rw [goldenOrbitTraceCosSq_eq_eighth a b ha hb hab] at hgold
    rw [forward_add_reflected_eq_coherentWave S coefficient
      (eichlerCoordinate M i)] at hgold
    exact hgold
  rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
  have htrace :
      (∑ i, weightedNormSquare weight
        (completeHeckeWave S (Finset.Ico 1 p) coherent
          (eichlerCoordinate M i))) =
        Matrix.trace
          (completeHeckeOperator S (Finset.Ico 1 p) coherent *
            completeHeckeOperator S (Finset.Ico 1 p) coherent) := by
    calc
      (∑ i, weightedNormSquare weight
          (completeHeckeWave S (Finset.Ico 1 p) coherent
            (eichlerCoordinate M i))) =
          ∑ i, weightedPhotonLoad weight
            (completeHeckeWave S (Finset.Ico 1 p) coherent
              (eichlerCoordinate M i)) := by
            apply Finset.sum_congr rfl
            intro i hi
            exact (completeWave_photonLoad_eq_normSquare S
              (Finset.Ico 1 p) coherent weight (eichlerCoordinate M i)).symm
      _ = Matrix.trace
          (completeHeckeOperator S (Finset.Ico 1 p) coherent *
            completeHeckeOperator S (Finset.Ico 1 p) coherent) := by
            exact sum_completeWave_photonLoad_eq_trace_operator_sq
              S M (Finset.Ico 1 p) coherent
  rw [htrace]

/-- The trace-square photon contribution is bounded above by the total of the
two complete horizon orientations. This is the exact finite golden `1/8`
inequality, with all cross-prime interference retained. -/
theorem eighth_trace_le_sum_horizonOrientations
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (coefficient : ℕ → ℝ)
    (a b : ℝ) (ha : a ^ 2 + a - 1 = 0) (hb : b ^ 2 + b - 1 = 0)
    (hab : a ≠ b) :
    (1 / 8 : ℝ) *
        Matrix.trace
          (completeHeckeOperator S (Finset.Ico 1 p)
              (coherentHorizonCoefficient p coefficient) *
            completeHeckeOperator S (Finset.Ico 1 p)
              (coherentHorizonCoefficient p coefficient)) ≤
      ∑ i,
        (weightedNormSquare (fun j => 1 / M.weight j)
            (forwardCompleteHorizonWave S coefficient
              (eichlerCoordinate M i)) +
          weightedNormSquare (fun j => 1 / M.weight j)
            (reflectedCompleteHorizonWave S coefficient
              (eichlerCoordinate M i))) := by
  rw [sum_horizonOrientations_eq_eighth_trace_add_remainder
    S M coefficient a b ha hb hab]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i hi =>
    completeHorizonGoldenRemainder_nonneg
      (fun j => 1 / M.weight j)
      (forwardCompleteHorizonWave S coefficient (eichlerCoordinate M i))
      (reflectedCompleteHorizonWave S coefficient (eichlerCoordinate M i))
      (fun j => one_div_nonneg.mpr (M.weight_pos j).le))

#print axioms heightGram_eichlerCoordinate_eq_product_diag
#print axioms sum_heightGram_eichlerCoordinate_eq_waveTraceProduct
#print axioms sum_complete_heightGram_eq_traceProductGram
#print axioms sum_completeWave_photonLoad_eq_traceProductGram
#print axioms completeHeckeOperator_mulVec
#print axioms completeHeckeOperator_sq
#print axioms trace_completeHeckeOperator_sq
#print axioms waveTraceProduct_eq_waveTrace_of_coprime
#print axioms waveTraceProduct_eq_intTrace
#print axioms waveTraceProduct_prime_sq
#print axioms realHeckeMatrix_prime_mul_primePow
#print axioms waveTraceProduct_prime_mul_primePow
#print axioms sum_completeWave_photonLoad_eq_trace_operator_sq
#print axioms trace_completeHeckeOperator_sq_nonneg
#print axioms forward_add_reflected_eq_coherentWave
#print axioms sum_horizonOrientations_eq_eighth_trace_add_remainder
#print axioms eighth_trace_le_sum_horizonOrientations

end

end RHClose.CompleteWaveTraceStitch
