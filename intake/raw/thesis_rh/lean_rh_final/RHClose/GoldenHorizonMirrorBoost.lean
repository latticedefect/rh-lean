import RHClose.GoldenHorizonRelativeKernel
import RHClose.InvolutedBornWave

/-!
# GoldenHorizonMirrorBoost -- the endpoint mirror is a Lorentz split

On the positive horizon half-line, reflect the Pólya kernel across the
terminal level.  The two positive orientation weights are

`w₊(u) = k(u)` and `w₋(u) = -k(-u) = exp(-u) k(u)`.

Their normalized imbalance is exactly `tanh (u/2)`, and the residual
coefficient in the unequal-embedding Born-square decomposition is exactly
`1 / cosh(u/2)^2`.  Consequently the already verified golden `1/8` split is
not an unrelated normalization: it applies directly to the endpoint-mirror
pair with the Lorentz boost and its complementary square appearing
automatically.

These are pointwise finite algebraic identities.  They do not construct the
Kerr/Hecke realization, identify the coherent square with Pólya variance, or
prove RH.
-/

namespace RHClose.GoldenHorizonMirrorBoost

open Matrix
open RiemannHypothesis.PolyaKernel
open RHClose.GoldenHorizonRelativeKernel
open RHClose.PolyaKernelComparisonObstruction
open RHClose.InvolutedBornWave
open RHClose.InvoluteQToP
open RHClose.GlobalBornSquareChannel
open RHClose.GoldenEighth

noncomputable section

/-- The forward, lower-shell orientation of the horizon kernel. -/
def forwardHorizonWeight (u : ℝ) : ℝ :=
  candidateKernel u

/-- The positive weight carried by the reflected orientation. -/
def reflectedHorizonWeight (u : ℝ) : ℝ :=
  Real.exp (-u) * candidateKernel u

theorem candidateKernel_pos {u : ℝ} (hu : 0 < u) :
    0 < candidateKernel u := by
  unfold candidateKernel
  exact div_pos (Real.exp_pos _)
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))

theorem forwardHorizonWeight_pos {u : ℝ} (hu : 0 < u) :
    0 < forwardHorizonWeight u := by
  exact candidateKernel_pos hu

theorem reflectedHorizonWeight_pos {u : ℝ} (hu : 0 < u) :
    0 < reflectedHorizonWeight u := by
  exact mul_pos (Real.exp_pos _) (candidateKernel_pos hu)

/-- Detailed balance across the endpoint mirror. -/
theorem candidateKernel_neg_eq {u : ℝ} (hu : 0 < u) :
    candidateKernel (-u) = -Real.exp (-u) * candidateKernel u := by
  have hden : 1 - Real.exp (-2 * u) ≠ 0 :=
    ne_of_gt (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
  have hmirrorDen :
      1 - Real.exp (2 * u) =
        -Real.exp (2 * u) * (1 - Real.exp (-2 * u)) := by
    have hprod : Real.exp (2 * u) * Real.exp (-2 * u) = 1 := by
      rw [← Real.exp_add]
      norm_num
    rw [mul_sub, mul_one]
    nlinarith [hprod]
  have hnum :
      Real.exp (u / 2) =
        Real.exp (-u) * Real.exp (-u / 2) * Real.exp (2 * u) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  unfold candidateKernel
  rw [show -(-u) / 2 = u / 2 by ring,
    show -2 * (-u) = 2 * u by ring]
  rw [hmirrorDen]
  have hratio :
      Real.exp (u / 2) / Real.exp (2 * u) =
        Real.exp (-u) * Real.exp (-u / 2) := by
    apply (div_eq_iff (Real.exp_ne_zero _)).2
    simpa [mul_assoc] using hnum
  calc
    Real.exp (u / 2) /
          (-Real.exp (2 * u) * (1 - Real.exp (-2 * u))) =
        -(Real.exp (u / 2) / Real.exp (2 * u)) /
          (1 - Real.exp (-2 * u)) := by
            field_simp [hden, Real.exp_ne_zero]
    _ = -(Real.exp (-u) * Real.exp (-u / 2)) /
          (1 - Real.exp (-2 * u)) := by rw [hratio]
    _ = -Real.exp (-u) *
          (Real.exp (-u / 2) / (1 - Real.exp (-2 * u))) := by ring

theorem reflectedHorizonWeight_eq_neg_candidateKernel_neg {u : ℝ}
    (hu : 0 < u) :
    reflectedHorizonWeight u = -candidateKernel (-u) := by
  rw [candidateKernel_neg_eq hu]
  unfold reflectedHorizonWeight
  ring

/-- The endpoint-mirror imbalance is the half-rapidity velocity. -/
theorem horizon_embeddingImbalance_eq_tanh {u : ℝ} (hu : 0 < u) :
    embeddingImbalance (forwardHorizonWeight u) (reflectedHorizonWeight u) =
      Real.tanh (u / 2) := by
  have hk : candidateKernel u ≠ 0 := (candidateKernel_pos hu).ne'
  have hsumexp : 1 + Real.exp (-u) ≠ 0 := by positivity
  unfold embeddingImbalance forwardHorizonWeight reflectedHorizonWeight
  rw [Real.tanh_eq]
  have heh : Real.exp (u / 2) ≠ 0 := (Real.exp_pos _).ne'
  have hhalf' : Real.exp (-(u / 2)) = (Real.exp (u / 2))⁻¹ := by
    rw [Real.exp_neg]
  have hfull : Real.exp (-u) = (Real.exp (u / 2))⁻¹ ^ 2 := by
    rw [show -u = -(u / 2) + -(u / 2) by ring, Real.exp_add,
      show Real.exp (-(u / 2)) = (Real.exp (u / 2))⁻¹ by rw [Real.exp_neg]]
    ring
  rw [hfull, hhalf']
  field_simp

/-- The complementary unequal-embedding coefficient is the half-rapidity
`sech²`; this is the exact nonnegative remainder left by the coherent mode. -/
theorem horizon_remainderCoefficient_eq_inv_cosh_sq {u : ℝ} (hu : 0 < u) :
    4 * forwardHorizonWeight u * reflectedHorizonWeight u /
        (forwardHorizonWeight u + reflectedHorizonWeight u) ^ 2 =
      1 / Real.cosh (u / 2) ^ 2 := by
  have hk : candidateKernel u ≠ 0 := (candidateKernel_pos hu).ne'
  have hsumexp : 1 + Real.exp (-u) ≠ 0 := by positivity
  unfold forwardHorizonWeight reflectedHorizonWeight
  rw [Real.cosh_eq]
  have heh : Real.exp (u / 2) ≠ 0 := (Real.exp_pos _).ne'
  have hhalf' : Real.exp (-(u / 2)) = (Real.exp (u / 2))⁻¹ := by
    rw [Real.exp_neg]
  have hfull : Real.exp (-u) = (Real.exp (u / 2))⁻¹ ^ 2 := by
    rw [show -u = -(u / 2) + -(u / 2) by ring, Real.exp_add,
      show Real.exp (-(u / 2)) = (Real.exp (u / 2))⁻¹ by rw [Real.exp_neg]]
    ring
  rw [hfull, hhalf']
  field_simp
  ring

theorem horizon_weight_sum_ne_zero {u : ℝ} (hu : 0 < u) :
    forwardHorizonWeight u + reflectedHorizonWeight u ≠ 0 :=
  ne_of_gt (add_pos (forwardHorizonWeight_pos hu)
    (reflectedHorizonWeight_pos hu))

/-- Forward orientation as a normalized share of the mirror pair. -/
def forwardHorizonShare (u : ℝ) : ℝ :=
  forwardHorizonWeight u /
    (forwardHorizonWeight u + reflectedHorizonWeight u)

/-- Reflected orientation as a normalized share of the mirror pair. -/
def reflectedHorizonShare (u : ℝ) : ℝ :=
  reflectedHorizonWeight u /
    (forwardHorizonWeight u + reflectedHorizonWeight u)

theorem horizonShares_add {u : ℝ} (hu : 0 < u) :
    forwardHorizonShare u + reflectedHorizonShare u = 1 := by
  unfold forwardHorizonShare reflectedHorizonShare
  field_simp [horizon_weight_sum_ne_zero hu]

theorem forwardHorizonShare_pos {u : ℝ} (hu : 0 < u) :
    0 < forwardHorizonShare u := by
  unfold forwardHorizonShare
  exact div_pos (forwardHorizonWeight_pos hu)
    (add_pos (forwardHorizonWeight_pos hu) (reflectedHorizonWeight_pos hu))

theorem reflectedHorizonShare_pos {u : ℝ} (hu : 0 < u) :
    0 < reflectedHorizonShare u := by
  unfold reflectedHorizonShare
  exact div_pos (reflectedHorizonWeight_pos hu)
    (add_pos (forwardHorizonWeight_pos hu) (reflectedHorizonWeight_pos hu))

theorem forwardHorizonShare_eq_logistic {u : ℝ} (hu : 0 < u) :
    forwardHorizonShare u = 1 / (1 + Real.exp (-u)) := by
  have hk : candidateKernel u ≠ 0 := (candidateKernel_pos hu).ne'
  unfold forwardHorizonShare forwardHorizonWeight reflectedHorizonWeight
  field_simp

theorem reflectedHorizonShare_eq_logistic {u : ℝ} (hu : 0 < u) :
    reflectedHorizonShare u =
      Real.exp (-u) / (1 + Real.exp (-u)) := by
  have hk : candidateKernel u ≠ 0 := (candidateKernel_pos hu).ne'
  unfold reflectedHorizonShare forwardHorizonWeight reflectedHorizonWeight
  field_simp

/-- The normalized forward share is exactly the squared positive half-ratio
Weyl branch divided by the total ratio-channel weight. -/
theorem forwardHorizonShare_eq_weylRatio {u : ℝ} (hu : 0 < u) :
    forwardHorizonShare u =
      Real.exp (u / 2) / (2 * Real.cosh (u / 2)) := by
  rw [forwardHorizonShare_eq_logistic hu, Real.cosh_eq]
  have he : Real.exp (-u) * Real.exp (u / 2) = Real.exp (-(u / 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  field_simp [Real.exp_ne_zero]
  rw [add_mul, one_mul, he]

/-- The normalized reflected share is the squared negative half-ratio Weyl
branch divided by the same total ratio-channel weight. -/
theorem reflectedHorizonShare_eq_weylRatio {u : ℝ} (hu : 0 < u) :
    reflectedHorizonShare u =
      Real.exp (-u / 2) / (2 * Real.cosh (u / 2)) := by
  rw [reflectedHorizonShare_eq_logistic hu, Real.cosh_eq]
  have he : Real.exp (-u) * Real.exp (u / 2) = Real.exp (-(u / 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  field_simp [Real.exp_ne_zero]
  rw [mul_add, add_mul, one_mul, he]

/-- The difference of the two normalized orientation shares is the Lorentz
boost parameter. -/
theorem horizonShares_sub_eq_tanh {u : ℝ} (hu : 0 < u) :
    forwardHorizonShare u - reflectedHorizonShare u =
      Real.tanh (u / 2) := by
  calc
    forwardHorizonShare u - reflectedHorizonShare u =
        embeddingImbalance (forwardHorizonWeight u)
          (reflectedHorizonWeight u) := by
            unfold forwardHorizonShare reflectedHorizonShare embeddingImbalance
            field_simp [horizon_weight_sum_ne_zero hu]
    _ = Real.tanh (u / 2) := horizon_embeddingImbalance_eq_tanh hu

/-- The product of the two normalized shares is the complementary Lorentz
square. -/
theorem four_mul_horizonShares_eq_inv_cosh_sq {u : ℝ} (hu : 0 < u) :
    4 * forwardHorizonShare u * reflectedHorizonShare u =
      1 / Real.cosh (u / 2) ^ 2 := by
  rw [← horizon_remainderCoefficient_eq_inv_cosh_sq hu]
  unfold forwardHorizonShare reflectedHorizonShare
  field_simp [horizon_weight_sum_ne_zero hu]

/-- Unit-normalized positive half-ratio Weyl amplitude. -/
def forwardHorizonAmplitude (u : ℝ) : ℝ :=
  Real.exp (u / 4) / Real.sqrt (2 * Real.cosh (u / 2))

/-- Unit-normalized negative half-ratio Weyl amplitude. -/
def reflectedHorizonAmplitude (u : ℝ) : ℝ :=
  Real.exp (-u / 4) / Real.sqrt (2 * Real.cosh (u / 2))

theorem forwardHorizonAmplitude_sq_eq_share {u : ℝ} (hu : 0 < u) :
    forwardHorizonAmplitude u ^ 2 = forwardHorizonShare u := by
  rw [forwardHorizonShare_eq_weylRatio hu]
  unfold forwardHorizonAmplitude
  rw [div_pow, Real.sq_sqrt (mul_nonneg (by norm_num) (Real.cosh_pos _).le),
    ← Real.exp_nat_mul]
  congr 2
  ring

theorem reflectedHorizonAmplitude_sq_eq_share {u : ℝ} (hu : 0 < u) :
    reflectedHorizonAmplitude u ^ 2 = reflectedHorizonShare u := by
  rw [reflectedHorizonShare_eq_weylRatio hu]
  unfold reflectedHorizonAmplitude
  rw [div_pow, Real.sq_sqrt (mul_nonneg (by norm_num) (Real.cosh_pos _).le),
    ← Real.exp_nat_mul]
  congr 2
  ring

/-- At an actual lower shell, the forward orientation share is the endpoint
mass ratio `P/(P+n)`. -/
theorem forwardHorizonShare_horizonDistance {P n : ℕ}
    (hn : 0 < n) (hnP : n < P) :
    forwardHorizonShare (horizonDistance P n) =
      (P : ℝ) / ((P : ℝ) + (n : ℝ)) := by
  rw [forwardHorizonShare_eq_logistic (horizonDistance_pos hn hnP),
    exp_neg_horizonDistance hn hnP]
  have hP : (P : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (lt_trans hn hnP))
  field_simp

/-- At an actual lower shell, the reflected orientation share is the shell
mass ratio `n/(P+n)`. -/
theorem reflectedHorizonShare_horizonDistance {P n : ℕ}
    (hn : 0 < n) (hnP : n < P) :
    reflectedHorizonShare (horizonDistance P n) =
      (n : ℝ) / ((P : ℝ) + (n : ℝ)) := by
  rw [reflectedHorizonShare_eq_logistic (horizonDistance_pos hn hnP),
    exp_neg_horizonDistance hn hnP]
  have hP : (P : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (lt_trans hn hnP))
  field_simp

/-- Every lower tooth carries more than half of its squared magnitude in the
forward endpoint orientation.  Hence this is not a uniformly vanishing
two-mode profile. -/
theorem half_lt_forwardHorizonShare_horizonDistance {P n : ℕ}
    (hn : 0 < n) (hnP : n < P) :
    (1 / 2 : ℝ) < forwardHorizonShare (horizonDistance P n) := by
  rw [forwardHorizonShare_horizonDistance hn hnP]
  have hP : (0 : ℝ) < P := by exact_mod_cast (lt_trans hn hnP)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hnP_R : (n : ℝ) < P := by exact_mod_cast hnP
  have hden : (0 : ℝ) < P + n := add_pos hP hnR
  apply (div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hden).2
  linarith

/-- Exact endpoint-mirror Born square.  The two horizon orientations produce
the coherent boost and its complementary square, with no discarded cross
term. -/
theorem horizonMirror_square_decomposition {u : ℝ} (hu : 0 < u)
    (r x y : ℝ) :
    (forwardHorizonWeight u * (x + r * y) ^ 2 +
        reflectedHorizonWeight u * (x - r * y) ^ 2) /
        (forwardHorizonWeight u + reflectedHorizonWeight u) =
      (x + Real.tanh (u / 2) * r * y) ^ 2 +
        (1 / Real.cosh (u / 2) ^ 2) * (r * y) ^ 2 := by
  rw [unequalEmbedding_square_decomposition _ _ r x y
      (horizon_weight_sum_ne_zero hu),
    horizon_embeddingImbalance_eq_tanh hu,
    horizon_remainderCoefficient_eq_inv_cosh_sq hu]

/-- The complete endpoint-mirror square is the golden photon channel plus a
manifest sum-of-squares remainder with the exact hyperbolic coefficients. -/
theorem horizonMirror_square_eq_goldenPhoton_add_remainder {u : ℝ}
    (hu : 0 < u) (r x y a b : ℝ)
    (ha : a ^ 2 + a - 1 = 0) (hb : b ^ 2 + b - 1 = 0)
    (hab : a ≠ b) :
    (forwardHorizonWeight u * (x + r * y) ^ 2 +
        reflectedHorizonWeight u * (x - r * y) ^ 2) /
        (forwardHorizonWeight u + reflectedHorizonWeight u) =
      orbitTraceCosSq (a + b) 2 *
          (x + Real.tanh (u / 2) * r * y) ^ 2 +
        (7 / 8 : ℝ) * (x + Real.tanh (u / 2) * r * y) ^ 2 +
        (1 / Real.cosh (u / 2) ^ 2) * (r * y) ^ 2 := by
  rw [goldenOrbitTraceCosSq_eq_eighth a b ha hb hab,
    horizonMirror_square_decomposition hu]
  ring

/-- The post-photon endpoint-mirror remainder is nonnegative. -/
theorem horizonMirror_goldenRemainder_nonneg (u r x y : ℝ) :
    0 ≤ (7 / 8 : ℝ) * (x + Real.tanh (u / 2) * r * y) ^ 2 +
      (1 / Real.cosh (u / 2) ^ 2) * (r * y) ^ 2 := by
  exact add_nonneg
    (mul_nonneg (by norm_num) (sq_nonneg _))
    (mul_nonneg (div_nonneg zero_le_one (sq_nonneg _)) (sq_nonneg _))

/-! ## The complete `Q^e < P` wave: sum first, square second -/

/-- Coefficient of a lower Hecke tooth in the forward horizon orientation. -/
def forwardHorizonCoefficient (P : ℕ) (coefficient : ℕ → ℝ) (n : ℕ) : ℝ :=
  forwardHorizonAmplitude (horizonDistance P n) * coefficient n

/-- Coefficient of the same tooth in the reflected horizon orientation. -/
def reflectedHorizonCoefficient (P : ℕ) (coefficient : ℕ → ℝ) (n : ℕ) : ℝ :=
  reflectedHorizonAmplitude (horizonDistance P n) * coefficient n

/-- Normalizing the mirror orientations does not alter the diagonal magnitude
of any lower tooth. -/
theorem horizonCoefficient_diagonal_conservation {P n : ℕ}
    (hn : 0 < n) (hnP : n < P) (coefficient : ℕ → ℝ) :
    forwardHorizonCoefficient P coefficient n ^ 2 +
        reflectedHorizonCoefficient P coefficient n ^ 2 =
      coefficient n ^ 2 := by
  have hu : 0 < horizonDistance P n := horizonDistance_pos hn hnP
  unfold forwardHorizonCoefficient reflectedHorizonCoefficient
  rw [mul_pow, mul_pow, forwardHorizonAmplitude_sq_eq_share hu,
    reflectedHorizonAmplitude_sq_eq_share hu]
  nlinarith [horizonShares_add hu]

/-- The complete lower-shell Hecke wave in the forward orientation.  The
finite sum is formed before its Born square, hence it retains every
cross-prime term. -/
def forwardCompleteHorizonWave {H P : ℕ} (S : InvolutedHeckeTower H P)
    (coefficient : ℕ → ℝ) (psi : Fin H → ℝ) : Fin H → ℝ :=
  completeHeckeWave S (Finset.Ico 1 P)
    (forwardHorizonCoefficient P coefficient) psi

/-- The complete lower-shell Hecke wave in the endpoint-reflected
orientation. -/
def reflectedCompleteHorizonWave {H P : ℕ} (S : InvolutedHeckeTower H P)
    (coefficient : ℕ → ℝ) (psi : Fin H → ℝ) : Fin H → ℝ :=
  completeHeckeWave S (Finset.Ico 1 P)
    (reflectedHorizonCoefficient P coefficient) psi

/-- A diagonal nonnegative metric makes every weighted norm square
nonnegative. -/
theorem weightedNormSquare_nonneg {ι : Type*} [Fintype ι]
    (weight wave : ι → ℝ) (hweight : ∀ i, 0 ≤ weight i) :
    0 ≤ weightedNormSquare weight wave := by
  unfold weightedNormSquare
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hweight i) (sq_nonneg _)

/-- Weighted parallelogram identity.  It is applied only after each
orientation has accumulated the entire Hecke wave. -/
theorem weightedNormSquare_add_sub {ι : Type*} [Fintype ι]
    (weight plus minus : ι → ℝ) :
    weightedNormSquare weight plus + weightedNormSquare weight minus =
      (1 / 2 : ℝ) * weightedNormSquare weight (plus + minus) +
        (1 / 2 : ℝ) * weightedNormSquare weight (plus - minus) := by
  unfold weightedNormSquare
  rw [← Finset.sum_add_distrib]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

/-- Remainder after extracting the golden photon from the coherent sum of
the two complete horizon orientations. -/
def completeHorizonGoldenRemainder {ι : Type*} [Fintype ι]
    (weight plus minus : ι → ℝ) : ℝ :=
  (3 / 8 : ℝ) * weightedNormSquare weight (plus + minus) +
    (1 / 2 : ℝ) * weightedNormSquare weight (plus - minus)

/-- **Cross-prime golden split.**  Both `plus` and `minus` may themselves be
complete all-tooth Hecke sums.  Thus all mixed prime-power terms remain
inside the three displayed norm squares. -/
theorem completeOrientations_eq_goldenPhoton_add_remainder
    {ι : Type*} [Fintype ι] (weight plus minus : ι → ℝ)
    (a b : ℝ) (ha : a ^ 2 + a - 1 = 0) (hb : b ^ 2 + b - 1 = 0)
    (hab : a ≠ b) :
    weightedNormSquare weight plus + weightedNormSquare weight minus =
      orbitTraceCosSq (a + b) 2 *
          weightedNormSquare weight (plus + minus) +
        completeHorizonGoldenRemainder weight plus minus := by
  rw [weightedNormSquare_add_sub,
    goldenOrbitTraceCosSq_eq_eighth a b ha hb hab]
  unfold completeHorizonGoldenRemainder
  ring

theorem completeHorizonGoldenRemainder_nonneg
    {ι : Type*} [Fintype ι] (weight plus minus : ι → ℝ)
    (hweight : ∀ i, 0 ≤ weight i) :
    0 ≤ completeHorizonGoldenRemainder weight plus minus := by
  unfold completeHorizonGoldenRemainder
  exact add_nonneg
    (mul_nonneg (by norm_num)
      (weightedNormSquare_nonneg weight (plus + minus) hweight))
    (mul_nonneg (by norm_num)
      (weightedNormSquare_nonneg weight (plus - minus) hweight))

/-- Direct specialization of the cross-prime split to the two complete
horizon-weighted `Q^e < P` Hecke waves. -/
theorem completeHorizonHeckeWaves_eq_goldenPhoton_add_remainder
    {H P : ℕ} (S : InvolutedHeckeTower H P)
    (coefficient : ℕ → ℝ) (weight : Fin H → ℝ) (psi : Fin H → ℝ)
    (a b : ℝ) (ha : a ^ 2 + a - 1 = 0) (hb : b ^ 2 + b - 1 = 0)
    (hab : a ≠ b) :
    weightedNormSquare weight
        (forwardCompleteHorizonWave S coefficient psi) +
      weightedNormSquare weight
        (reflectedCompleteHorizonWave S coefficient psi) =
      orbitTraceCosSq (a + b) 2 *
          weightedNormSquare weight
            (forwardCompleteHorizonWave S coefficient psi +
              reflectedCompleteHorizonWave S coefficient psi) +
        completeHorizonGoldenRemainder weight
          (forwardCompleteHorizonWave S coefficient psi)
          (reflectedCompleteHorizonWave S coefficient psi) := by
  exact completeOrientations_eq_goldenPhoton_add_remainder _ _ _ _ _
    ha hb hab

/-- The coherent sum of the two complete orientations is odd under the same
ramified endpoint involution. -/
theorem completeHorizonCoherentWave_odd
    {H P : ℕ} (S : InvolutedHeckeTower H P)
    (coefficient : ℕ → ℝ) (psi : Fin H → ℝ)
    (hodd : realHeckeMatrix S P *ᵥ psi = -psi) :
    realHeckeMatrix S P *ᵥ
        (forwardCompleteHorizonWave S coefficient psi +
          reflectedCompleteHorizonWave S coefficient psi) =
      -(forwardCompleteHorizonWave S coefficient psi +
          reflectedCompleteHorizonWave S coefficient psi) := by
  unfold forwardCompleteHorizonWave reflectedCompleteHorizonWave
  rw [Matrix.mulVec_add,
    completeHeckeWave_odd S (Finset.Ico 1 P)
      (forwardHorizonCoefficient P coefficient) psi hodd,
    completeHeckeWave_odd S (Finset.Ico 1 P)
      (reflectedHorizonCoefficient P coefficient) psi hodd]
  abel

/-- Generic weighted interference identity for a wave that is odd under its
endpoint action. -/
theorem weightedPairing_endpoint_eq_neg_norm {ι : Type*} [Fintype ι]
    (weight wave endpoint : ι → ℝ) (hendpoint : endpoint = -wave) :
    weightedPairing weight wave endpoint =
      -weightedNormSquare weight wave := by
  rw [hendpoint]
  unfold weightedPairing weightedNormSquare
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.neg_apply]
  ring

/-- **Endpoint-interference form of the complete cross-prime split.**  The
ramified involution acts only after both horizon-oriented sums have collected
all `Q^e < P` teeth.  Its negative interference is therefore the full
coherent norm, including every cross-prime term; the golden orbit extracts
exactly `1/8` of it and leaves the explicit nonnegative remainder. -/
theorem completeHorizonHeckeWaves_eq_neg_goldenEndpointInterference
    {H P : ℕ} (S : InvolutedHeckeTower H P)
    (coefficient : ℕ → ℝ) (weight : Fin H → ℝ) (psi : Fin H → ℝ)
    (hodd : realHeckeMatrix S P *ᵥ psi = -psi)
    (a b : ℝ) (ha : a ^ 2 + a - 1 = 0) (hb : b ^ 2 + b - 1 = 0)
    (hab : a ≠ b) :
    weightedNormSquare weight
        (forwardCompleteHorizonWave S coefficient psi) +
      weightedNormSquare weight
        (reflectedCompleteHorizonWave S coefficient psi) =
      -orbitTraceCosSq (a + b) 2 *
          weightedPairing weight
            (forwardCompleteHorizonWave S coefficient psi +
              reflectedCompleteHorizonWave S coefficient psi)
            (realHeckeMatrix S P *ᵥ
              (forwardCompleteHorizonWave S coefficient psi +
                reflectedCompleteHorizonWave S coefficient psi)) +
        completeHorizonGoldenRemainder weight
          (forwardCompleteHorizonWave S coefficient psi)
          (reflectedCompleteHorizonWave S coefficient psi) := by
  rw [completeHorizonHeckeWaves_eq_goldenPhoton_add_remainder
    S coefficient weight psi a b ha hb hab]
  have hinterference := weightedPairing_endpoint_eq_neg_norm weight
    (forwardCompleteHorizonWave S coefficient psi +
      reflectedCompleteHorizonWave S coefficient psi)
    (realHeckeMatrix S P *ᵥ
      (forwardCompleteHorizonWave S coefficient psi +
        reflectedCompleteHorizonWave S coefficient psi))
    (completeHorizonCoherentWave_odd S coefficient psi hodd)
  rw [hinterference]
  ring

#print axioms candidateKernel_neg_eq
#print axioms horizon_embeddingImbalance_eq_tanh
#print axioms horizon_remainderCoefficient_eq_inv_cosh_sq
#print axioms horizonShares_add
#print axioms forwardHorizonShare_eq_weylRatio
#print axioms reflectedHorizonShare_eq_weylRatio
#print axioms horizonShares_sub_eq_tanh
#print axioms four_mul_horizonShares_eq_inv_cosh_sq
#print axioms forwardHorizonAmplitude_sq_eq_share
#print axioms reflectedHorizonAmplitude_sq_eq_share
#print axioms forwardHorizonShare_horizonDistance
#print axioms reflectedHorizonShare_horizonDistance
#print axioms half_lt_forwardHorizonShare_horizonDistance
#print axioms horizonCoefficient_diagonal_conservation
#print axioms horizonMirror_square_decomposition
#print axioms horizonMirror_square_eq_goldenPhoton_add_remainder
#print axioms horizonMirror_goldenRemainder_nonneg
#print axioms weightedNormSquare_add_sub
#print axioms completeOrientations_eq_goldenPhoton_add_remainder
#print axioms completeHorizonHeckeWaves_eq_goldenPhoton_add_remainder
#print axioms completeHorizonCoherentWave_odd
#print axioms completeHorizonHeckeWaves_eq_neg_goldenEndpointInterference

end

end RHClose.GoldenHorizonMirrorBoost
