import RHClose.AnthropicFLTTraceAdapter
import RHClose.ThetaDegeneracyTooth
import RHClose.PhotonWardCentering
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.Matrix.Hermitian

/-!
# JacquetLanglandsAdelicLift -- the simultaneous normalized Hecke transfer

The thesis's earlier `Framework/NumberTheory/JacquetLanglandsB2.lean` records
Jacquet--Langlands only as equality of one Brandt eigenvalue with one newform
eigenvalue.  Its quantifiers permit the newform to depend on the prime and do
not provide a common linear map, a norm comparison, or a complete Hecke-wave
identity.

This file gives the stronger object required by RHClose.  A single invertible
map transports every Brandt Hecke operator to one adelic packet space and is
an isometry from the reciprocal Eichler pairing to the packet Petersson
pairing.  The derived theorems prove that the entire all-tooth operator—not
only each eigenvalue—is conjugate across the lift, so its square trace and its
complete-wave norm are preserved with every cross-prime term.

The final adapter keeps the Eisenstein/photon line explicit.  The Anthropic
FLT basis and cut-trace theorem are cuspidal; therefore the full Brandt trace
equals that cut trace only after the separately displayed photon contribution
vanishes.  No existence claim for the arithmetic lift or that cancellation is
made here.
-/

namespace RHClose.JacquetLanglandsAdelicLift

open Matrix
open scoped BigOperators
open RHClose.InvoluteQToP
open RHClose.InvolutedBornWave
open RHClose.CompleteWaveTraceStitch
open RHClose.GoldenHorizonTraceClose
open RHClose.GoldenHorizonCovarianceQuadrature
open RHClose.AnthropicFLTTraceAdapter
open RHClose.PhotonWardCentering

noncomputable section

variable {H p : ℕ}

/-- One simultaneous normalized Jacquet--Langlands coordinate map at a level.

The packet space uses `Fin H` coordinates: one Eisenstein coordinate together
with the cuspidal basis supplied by the adelic construction.  `lift` and
`descend` are recorded separately so no matrix inverse computation is hidden.
The last field is the exact Eichler--Petersson normalization. -/
structure NormalizedHeckeLift
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S) where
  adelicHecke : ℕ → Matrix (Fin H) (Fin H) ℝ
  lift : Matrix (Fin H) (Fin H) ℝ
  descend : Matrix (Fin H) (Fin H) ℝ
  lift_descend : lift * descend = 1
  descend_lift : descend * lift = 1
  intertwines : ∀ n,
    lift * realHeckeMatrix S n = adelicHecke n * lift
  petersson_eq_eichler : ∀ v w : Fin H → ℝ,
    dotProduct (lift *ᵥ v) (lift *ᵥ w) =
      M.toHeckeInnerProduct.ip v w

/-! ## The canonical finite normalization

The positive Eichler weights already construct the metric-normalizing matrix.
This is only a coordinate change: calling the conjugated matrices the actual
automorphic convolution operators still requires the arithmetic
Jacquet--Langlands/FLT identification below. -/

/-- Diagonal change from reciprocal-Eichler coordinates to Euclidean packet
coordinates. -/
def eichlerNormalization
    {S : InvolutedHeckeTower H p} (M : HeckeEichlerMetric S) :
    Matrix (Fin H) (Fin H) ℝ :=
  Matrix.diagonal fun i => 1 / Real.sqrt (M.weight i)

/-- The inverse diagonal change of coordinates. -/
def eichlerDenormalization
    {S : InvolutedHeckeTower H p} (M : HeckeEichlerMetric S) :
    Matrix (Fin H) (Fin H) ℝ :=
  Matrix.diagonal fun i => Real.sqrt (M.weight i)

theorem eichlerNormalization_mul_denormalization
    {S : InvolutedHeckeTower H p} (M : HeckeEichlerMetric S) :
    eichlerNormalization M * eichlerDenormalization M = 1 := by
  rw [eichlerNormalization, eichlerDenormalization,
    Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    simp [(Real.sqrt_pos.2 (M.weight_pos i)).ne']
  · simp [hij]

theorem eichlerDenormalization_mul_normalization
    {S : InvolutedHeckeTower H p} (M : HeckeEichlerMetric S) :
    eichlerDenormalization M * eichlerNormalization M = 1 := by
  rw [eichlerNormalization, eichlerDenormalization,
    Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    simp [(Real.sqrt_pos.2 (M.weight_pos i)).ne']
  · simp [hij]

/-- Every positive Eichler metric therefore has a canonical normalized
coordinate lift.  The adelic matrices here are defined by conjugation; the
remaining arithmetic content is proving that these matrices are the concrete
Anthropic automorphic convolution operators. -/
def canonicalNormalizedHeckeLift
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S) :
    NormalizedHeckeLift S M where
  adelicHecke n :=
    eichlerNormalization M * realHeckeMatrix S n *
      eichlerDenormalization M
  lift := eichlerNormalization M
  descend := eichlerDenormalization M
  lift_descend := eichlerNormalization_mul_denormalization M
  descend_lift := eichlerDenormalization_mul_normalization M
  intertwines := by
    intro n
    rw [Matrix.mul_assoc, Matrix.mul_assoc,
      eichlerDenormalization_mul_normalization M]
    simp
  petersson_eq_eichler := by
    intro v w
    unfold eichlerNormalization HeckeEichlerMetric.toHeckeInnerProduct dotProduct
    simp only [Matrix.mulVec_diagonal]
    apply Finset.sum_congr rfl
    intro i hi
    have hsqrt : Real.sqrt (M.weight i) ≠ 0 :=
      (Real.sqrt_pos.2 (M.weight_pos i)).ne'
    field_simp [hsqrt, (M.weight_pos i).ne']
    rw [Real.sq_sqrt (M.weight_pos i).le]
    ring

/-- The canonical reciprocal-Eichler normalization makes every Brandt Hecke
operator an ordinary real symmetric matrix.  This is the finite spectral
input needed to decompose the class-set carrier into orthogonal Hecke packets;
it uses only detailed balance and does not assume Jacquet--Langlands. -/
theorem canonicalNormalizedHeckeLift_adjoint
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S) (n : ℕ) :
    ((canonicalNormalizedHeckeLift S M).adelicHecke n)ᵀ =
      (canonicalNormalizedHeckeLift S M).adelicHecke n := by
  ext i j
  have hi : Real.sqrt (M.weight i) ≠ 0 :=
    (Real.sqrt_pos.2 (M.weight_pos i)).ne'
  have hj : Real.sqrt (M.weight j) ≠ 0 :=
    (Real.sqrt_pos.2 (M.weight_pos j)).ne'
  have hsqi : Real.sqrt (M.weight i) ^ 2 = M.weight i :=
    Real.sq_sqrt (M.weight_pos i).le
  have hsqj : Real.sqrt (M.weight j) ^ 2 = M.weight j :=
    Real.sq_sqrt (M.weight_pos j).le
  simp only [canonicalNormalizedHeckeLift, eichlerNormalization,
    eichlerDenormalization, Matrix.transpose_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal]
  have hbalance := M.eichler n i j
  change (1 / Real.sqrt (M.weight j)) *
      (((S.toHeckeTower.T n j i : ℤ) : ℝ)) * Real.sqrt (M.weight i) =
    (1 / Real.sqrt (M.weight i)) *
      (((S.toHeckeTower.T n i j : ℤ) : ℝ)) * Real.sqrt (M.weight j)
  field_simp [hi, hj]
  rw [hsqi, hsqj]
  simpa [mul_comm] using hbalance.symm

/-- Casting the integral tower to real matrices preserves the all-index Hecke
commutation law. -/
theorem realHeckeMatrix_commute
    (S : InvolutedHeckeTower H p) (m n : ℕ) :
    realHeckeMatrix S m * realHeckeMatrix S n =
      realHeckeMatrix S n * realHeckeMatrix S m := by
  have hcast := congrArg (Int.castRingHom ℝ).mapMatrix
    (S.toHeckeTower.commute m n)
  simp only [RingHom.mapMatrix_apply] at hcast
  rw [Matrix.map_mul, Matrix.map_mul] at hcast
  simpa [realHeckeMatrix] using hcast

/-- The one canonical normalization preserves simultaneous commutativity of
the entire Hecke tower. -/
theorem canonicalNormalizedHeckeLift_commute
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S) (m n : ℕ) :
    (canonicalNormalizedHeckeLift S M).adelicHecke m *
        (canonicalNormalizedHeckeLift S M).adelicHecke n =
      (canonicalNormalizedHeckeLift S M).adelicHecke n *
        (canonicalNormalizedHeckeLift S M).adelicHecke m := by
  change
    (eichlerNormalization M * realHeckeMatrix S m * eichlerDenormalization M) *
        (eichlerNormalization M * realHeckeMatrix S n * eichlerDenormalization M) =
      (eichlerNormalization M * realHeckeMatrix S n * eichlerDenormalization M) *
        (eichlerNormalization M * realHeckeMatrix S m * eichlerDenormalization M)
  calc
    _ = eichlerNormalization M * realHeckeMatrix S m *
          (eichlerDenormalization M * eichlerNormalization M) *
          realHeckeMatrix S n * eichlerDenormalization M := by
        simp only [Matrix.mul_assoc]
    _ = eichlerNormalization M * realHeckeMatrix S m *
          realHeckeMatrix S n * eichlerDenormalization M := by
        rw [eichlerDenormalization_mul_normalization M]
        simp
    _ = eichlerNormalization M * realHeckeMatrix S n *
          realHeckeMatrix S m * eichlerDenormalization M := by
        simpa only [Matrix.mul_assoc] using congrArg
          (fun A ↦ eichlerNormalization M * A * eichlerDenormalization M)
          (realHeckeMatrix_commute S m n)
    _ = (eichlerNormalization M * realHeckeMatrix S n * eichlerDenormalization M) *
          (eichlerNormalization M * realHeckeMatrix S m * eichlerDenormalization M) := by
        symm
        calc
          _ = eichlerNormalization M * realHeckeMatrix S n *
                (eichlerDenormalization M * eichlerNormalization M) *
                realHeckeMatrix S m * eichlerDenormalization M := by
              simp only [Matrix.mul_assoc]
          _ = eichlerNormalization M * realHeckeMatrix S n *
                realHeckeMatrix S m * eichlerDenormalization M := by
              rw [eichlerDenormalization_mul_normalization M]
              simp

/-- The normalized matrix tower as endomorphisms of its Euclidean packet
space. -/
def canonicalHeckeEnd
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S) (n : ℕ) :
    EuclideanSpace ℝ (Fin H) →ₗ[ℝ] EuclideanSpace ℝ (Fin H) :=
  ((canonicalNormalizedHeckeLift S M).adelicHecke n).toEuclideanLin

/-- Every member of the normalized Hecke family is symmetric on the Euclidean
packet space. -/
theorem canonicalHeckeEnd_isSymmetric
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S) (n : ℕ) :
    (canonicalHeckeEnd S M n).IsSymmetric := by
  unfold canonicalHeckeEnd
  apply Matrix.isHermitian_iff_isSymmetric.mp
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_eq_transpose_of_trivial,
    canonicalNormalizedHeckeLift_adjoint]

/-- The complete normalized Hecke family commutes as linear endomorphisms. -/
theorem canonicalHeckeEnd_pairwise_commute
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S) :
    Pairwise fun m n ↦ Commute (canonicalHeckeEnd S M m) (canonicalHeckeEnd S M n) := by
  intro m n hmn
  rw [commute_iff_eq]
  change
    ((canonicalNormalizedHeckeLift S M).adelicHecke m).toEuclideanLin ∘ₗ
        ((canonicalNormalizedHeckeLift S M).adelicHecke n).toEuclideanLin =
      ((canonicalNormalizedHeckeLift S M).adelicHecke n).toEuclideanLin ∘ₗ
        ((canonicalNormalizedHeckeLift S M).adelicHecke m).toEuclideanLin
  simpa only [Matrix.toLpLin_mul_same] using congrArg Matrix.toEuclideanLin
    (canonicalNormalizedHeckeLift_commute S M m n)

/-- The canonically normalized Brandt tower is exhausted by its all-index
joint Hecke eigenspaces.  Thus the common spectral packet decomposition is a
theorem of the existing tower laws, not a further arithmetic hypothesis. -/
theorem canonicalHeckeEnd_jointEigenspaces_span
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S) :
    (⨆ χ : ℕ → ℝ, ⨅ n, Module.End.eigenspace (canonicalHeckeEnd S M n) (χ n)) = ⊤ := by
  exact LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute
    (canonicalHeckeEnd_isSymmetric S M)
    (canonicalHeckeEnd_pairwise_commute S M)

/-- Membership in one joint packet is exactly the all-index Hecke eigenvalue
law.  This is the finite datum the arithmetic Jacquet--Langlands lift must
carry to the adelic cusp function. -/
theorem mem_canonicalHeckeEnd_jointEigenspace_iff
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (χ : ℕ → ℝ) (x : EuclideanSpace ℝ (Fin H)) :
    x ∈ (⨅ n, Module.End.eigenspace (canonicalHeckeEnd S M n) (χ n)) ↔
      ∀ n, canonicalHeckeEnd S M n x = χ n • x := by
  simp only [Submodule.mem_iInf, Module.End.mem_eigenspace_iff]

/-- The same joint eigenspaces form an internal orthogonal direct sum.  This
is the basis-free form of simultaneous spectral packet decomposition. -/
local instance jointHeckeCharacterDecidableEq : DecidableEq (ℕ → ℝ) :=
  Classical.decEq _

theorem canonicalHeckeEnd_jointEigenspaces_directSum
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S) :
    DirectSum.IsInternal fun χ : ℕ → ℝ ↦
      ⨅ n, Module.End.eigenspace (canonicalHeckeEnd S M n) (χ n) := by
  exact LinearMap.IsSymmetric.LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute
    (canonicalHeckeEnd_isSymmetric S M)
    (canonicalHeckeEnd_pairwise_commute S M)

/-- Every adelic Hecke operator is the conjugate of the corresponding Brandt
operator by the one common lift. -/
theorem NormalizedHeckeLift.adelicHecke_eq_conj
    {S : InvolutedHeckeTower H p} {M : HeckeEichlerMetric S}
    (J : NormalizedHeckeLift S M) (n : ℕ) :
    J.adelicHecke n = J.lift * realHeckeMatrix S n * J.descend := by
  calc
    J.adelicHecke n = J.adelicHecke n * 1 := by rw [mul_one]
    _ = J.adelicHecke n * (J.lift * J.descend) := by rw [J.lift_descend]
    _ = (J.adelicHecke n * J.lift) * J.descend := by rw [Matrix.mul_assoc]
    _ = (J.lift * realHeckeMatrix S n) * J.descend := by
      rw [J.intertwines]

/-- The complete adelic convolution operator assembled from the same
coefficients as the Brandt wave. -/
def completeAdelicOperator
    {S : InvolutedHeckeTower H p} {M : HeckeEichlerMetric S}
    (J : NormalizedHeckeLift S M) (support : Finset ℕ)
    (coefficient : ℕ → ℝ) : Matrix (Fin H) (Fin H) ℝ :=
  ∑ n ∈ support, coefficient n • J.adelicHecke n

/-- Simultaneous intertwining survives the complete finite Hecke sum. -/
theorem NormalizedHeckeLift.complete_intertwines
    {S : InvolutedHeckeTower H p} {M : HeckeEichlerMetric S}
    (J : NormalizedHeckeLift S M) (support : Finset ℕ)
    (coefficient : ℕ → ℝ) :
    J.lift * completeHeckeOperator S support coefficient =
      completeAdelicOperator J support coefficient * J.lift := by
  classical
  unfold completeHeckeOperator completeAdelicOperator
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul, J.intertwines]

/-- The complete adelic operator is conjugate to the complete Brandt operator;
all cross-prime and cross-prime-power terms remain inside this one identity. -/
theorem NormalizedHeckeLift.completeAdelic_eq_conj
    {S : InvolutedHeckeTower H p} {M : HeckeEichlerMetric S}
    (J : NormalizedHeckeLift S M) (support : Finset ℕ)
    (coefficient : ℕ → ℝ) :
    completeAdelicOperator J support coefficient =
      J.lift * completeHeckeOperator S support coefficient * J.descend := by
  calc
    completeAdelicOperator J support coefficient =
        completeAdelicOperator J support coefficient * 1 := by rw [mul_one]
    _ = completeAdelicOperator J support coefficient *
        (J.lift * J.descend) := by rw [J.lift_descend]
    _ = (completeAdelicOperator J support coefficient * J.lift) *
        J.descend := by rw [Matrix.mul_assoc]
    _ = (J.lift * completeHeckeOperator S support coefficient) *
        J.descend := by rw [J.complete_intertwines]

/-- Similarity preserves the trace of the square of the complete operator. -/
theorem NormalizedHeckeLift.trace_completeAdelic_sq
    {S : InvolutedHeckeTower H p} {M : HeckeEichlerMetric S}
    (J : NormalizedHeckeLift S M) (support : Finset ℕ)
    (coefficient : ℕ → ℝ) :
    Matrix.trace
        (completeAdelicOperator J support coefficient *
          completeAdelicOperator J support coefficient) =
      Matrix.trace
        (completeHeckeOperator S support coefficient *
          completeHeckeOperator S support coefficient) := by
  rw [J.completeAdelic_eq_conj]
  have hsq :
      (J.lift * completeHeckeOperator S support coefficient * J.descend) *
          (J.lift * completeHeckeOperator S support coefficient * J.descend) =
        J.lift *
          (completeHeckeOperator S support coefficient *
            completeHeckeOperator S support coefficient) * J.descend := by
    calc
      (J.lift * completeHeckeOperator S support coefficient * J.descend) *
          (J.lift * completeHeckeOperator S support coefficient * J.descend) =
        J.lift * completeHeckeOperator S support coefficient *
          (J.descend * J.lift) *
            completeHeckeOperator S support coefficient * J.descend := by
              simp only [Matrix.mul_assoc]
      _ = J.lift *
          (completeHeckeOperator S support coefficient *
            completeHeckeOperator S support coefficient) * J.descend := by
              rw [J.descend_lift]
              simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [hsq, Matrix.trace_mul_cycle, J.descend_lift, Matrix.one_mul]

/-- The complete wave itself is transported by the simultaneous lift. -/
theorem NormalizedHeckeLift.complete_wave_intertwines
    {S : InvolutedHeckeTower H p} {M : HeckeEichlerMetric S}
    (J : NormalizedHeckeLift S M) (support : Finset ℕ)
    (coefficient : ℕ → ℝ) (v : Fin H → ℝ) :
    completeAdelicOperator J support coefficient *ᵥ (J.lift *ᵥ v) =
      J.lift *ᵥ completeHeckeWave S support coefficient v := by
  calc
    completeAdelicOperator J support coefficient *ᵥ (J.lift *ᵥ v) =
        (completeAdelicOperator J support coefficient * J.lift) *ᵥ v :=
      Matrix.mulVec_mulVec v _ _
    _ = (J.lift * completeHeckeOperator S support coefficient) *ᵥ v := by
      rw [J.complete_intertwines]
    _ = J.lift *ᵥ (completeHeckeOperator S support coefficient *ᵥ v) := by
      rw [Matrix.mulVec_mulVec]
    _ = J.lift *ᵥ completeHeckeWave S support coefficient v := by
      rw [completeHeckeOperator_mulVec]

/-- The normalized lift preserves the complete-wave square in the Petersson
and reciprocal-Eichler metrics. -/
theorem NormalizedHeckeLift.complete_wave_petersson_eq_eichler
    {S : InvolutedHeckeTower H p} {M : HeckeEichlerMetric S}
    (J : NormalizedHeckeLift S M) (support : Finset ℕ)
    (coefficient : ℕ → ℝ) (v : Fin H → ℝ) :
    dotProduct
        (completeAdelicOperator J support coefficient *ᵥ (J.lift *ᵥ v))
        (completeAdelicOperator J support coefficient *ᵥ (J.lift *ᵥ v)) =
      M.toHeckeInnerProduct.ip
        (completeHeckeWave S support coefficient v)
        (completeHeckeWave S support coefficient v) := by
  rw [J.complete_wave_intertwines]
  exact J.petersson_eq_eichler _ _

/-- The additional equality supplied when the FLT cut trace is matched to the
adelic operator transported by Jacquet--Langlands.

The full adelic trace splits into the one-dimensional Eisenstein/photon term
and the cuspidal FLT cut trace.  Because the target horizon covariance is
centered, using the cuspidal cut trace for the full RHClose trace additionally
requires the displayed photon term to vanish. -/
structure CutTraceMatch
    {S : InvolutedHeckeTower H p} {M : HeckeEichlerMetric S}
    (J : NormalizedHeckeLift S M) (support : Finset ℕ)
    (coefficient : ℕ → ℝ) extends CuspidalCutTraceExpansion where
  photonContribution : ℝ
  adelicTrace_eq_photon_add_cutTrace :
    Matrix.trace
        (completeAdelicOperator J support coefficient *
          completeAdelicOperator J support coefficient) =
      photonContribution + cutTrace
  photon_cancelled : photonContribution = 0

/-- The semantically sharpened cut-trace input.  The photon contribution is
not an arbitrary scalar: it is the square of the exact Ward eigenvalue of the
complete Hecke sum.  Thus centering is the single scalar equation
`waveWardMoment = 0`. -/
structure WardCutTraceMatch
    {S : InvolutedHeckeTower H p} {M : HeckeEichlerMetric S}
    (J : NormalizedHeckeLift S M) (support : Finset ℕ)
    (coefficient : ℕ → ℝ) extends CuspidalCutTraceExpansion where
  adelicTrace_eq_wardSquare_add_cutTrace :
    Matrix.trace
        (completeAdelicOperator J support coefficient *
          completeAdelicOperator J support coefficient) =
      waveWardMoment p support coefficient ^ 2 + cutTrace
  ward_centered : waveWardMoment p support coefficient = 0

/-- A Ward-centered trace decomposition supplies the older explicit photon
split, with cancellation proved rather than stored as independent data. -/
def WardCutTraceMatch.toCutTraceMatch
    {S : InvolutedHeckeTower H p} {M : HeckeEichlerMetric S}
    {J : NormalizedHeckeLift S M} {support : Finset ℕ}
    {coefficient : ℕ → ℝ}
    (C : WardCutTraceMatch J support coefficient) :
    CutTraceMatch J support coefficient where
  cutTrace := C.cutTrace
  packetCount := C.packetCount
  packetContribution := C.packetContribution
  cutTrace_eq_packetSum := C.cutTrace_eq_packetSum
  photonContribution := waveWardMoment p support coefficient ^ 2
  adelicTrace_eq_photon_add_cutTrace :=
    C.adelicTrace_eq_wardSquare_add_cutTrace
  photon_cancelled := by rw [C.ward_centered]; norm_num

/-- For the canonical horizon support, changing only the `T_1` coefficient by
`wardCenteredHorizonCoefficient` automatically discharges the Ward-centering
field.  The only remaining datum here is the genuine JL/FLT assertion that
the cuspidal trace equals the Anthropic cut trace. -/
structure CenteredHorizonCutTraceMatch
    {S : InvolutedHeckeTower H p} {M : HeckeEichlerMetric S}
    (J : NormalizedHeckeLift S M) (coefficient : ℕ → ℝ)
    extends CuspidalCutTraceExpansion where
  adelicTrace_eq_wardSquare_add_cutTrace :
    Matrix.trace
        (completeAdelicOperator J (Finset.Ico 1 p)
            (coherentHorizonCoefficient p
              (wardCenteredHorizonCoefficient S coefficient)) *
          completeAdelicOperator J (Finset.Ico 1 p)
            (coherentHorizonCoefficient p
              (wardCenteredHorizonCoefficient S coefficient))) =
      coherentHorizonWardMoment p
          (wardCenteredHorizonCoefficient S coefficient) ^ 2 + cutTrace

/-- The canonical remaining finite Jacquet--Langlands seam.  No coordinate
map is left to choose: the positive Eichler weights determine it.  The single
substantive equality identifies the resulting centered normalized Brandt trace
with the cuspidal cut trace supplied by the Anthropic architecture. -/
structure CanonicalCenteredCutTraceMatch
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (coefficient : ℕ → ℝ) extends CuspidalCutTraceExpansion where
  canonicalTrace_eq_wardSquare_add_cutTrace :
    Matrix.trace
        (completeAdelicOperator (canonicalNormalizedHeckeLift S M)
            (Finset.Ico 1 p)
            (coherentHorizonCoefficient p
              (wardCenteredHorizonCoefficient S coefficient)) *
          completeAdelicOperator (canonicalNormalizedHeckeLift S M)
            (Finset.Ico 1 p)
            (coherentHorizonCoefficient p
              (wardCenteredHorizonCoefficient S coefficient))) =
      coherentHorizonWardMoment p
          (wardCenteredHorizonCoefficient S coefficient) ^ 2 + cutTrace

/-- The canonical seam is exactly the existing centered horizon match at the
canonical normalization. -/
def CanonicalCenteredCutTraceMatch.toCenteredHorizonCutTraceMatch
    {S : InvolutedHeckeTower H p} {M : HeckeEichlerMetric S}
    {coefficient : ℕ → ℝ}
    (C : CanonicalCenteredCutTraceMatch S M coefficient) :
    CenteredHorizonCutTraceMatch (canonicalNormalizedHeckeLift S M)
      coefficient where
  cutTrace := C.cutTrace
  packetCount := C.packetCount
  packetContribution := C.packetContribution
  cutTrace_eq_packetSum := C.cutTrace_eq_packetSum
  adelicTrace_eq_wardSquare_add_cutTrace :=
    C.canonicalTrace_eq_wardSquare_add_cutTrace

/-- The explicit identity-tooth centering theorem turns a centered horizon
JL/FLT trace decomposition into `CutTraceMatch` with no photon-cancellation
hypothesis. -/
def CenteredHorizonCutTraceMatch.toCutTraceMatch
    {S : InvolutedHeckeTower H p} {M : HeckeEichlerMetric S}
    {J : NormalizedHeckeLift S M} {coefficient : ℕ → ℝ}
    (C : CenteredHorizonCutTraceMatch J coefficient) :
    CutTraceMatch J (Finset.Ico 1 p)
      (coherentHorizonCoefficient p
        (wardCenteredHorizonCoefficient S coefficient)) :=
  (show WardCutTraceMatch J (Finset.Ico 1 p)
      (coherentHorizonCoefficient p
        (wardCenteredHorizonCoefficient S coefficient)) from {
    cutTrace := C.cutTrace
    packetCount := C.packetCount
    packetContribution := C.packetContribution
    cutTrace_eq_packetSum := C.cutTrace_eq_packetSum
    adelicTrace_eq_wardSquare_add_cutTrace := by
      simpa [coherentHorizonWardMoment] using
        C.adelicTrace_eq_wardSquare_add_cutTrace
    ward_centered := by
      simpa [coherentHorizonWardMoment] using
        coherentHorizonWardMoment_centered S coefficient
  }).toCutTraceMatch

/-- A normalized simultaneous JL lift and a matched FLT cut trace construct
the previously abstract Brandt/cut-trace weld. -/
def CutTraceMatch.toBrandtCutTraceWeld
    {S : InvolutedHeckeTower H p} {M : HeckeEichlerMetric S}
    (J : NormalizedHeckeLift S M) (coefficient : ℕ → ℝ)
    (C : CutTraceMatch J (Finset.Ico 1 p)
      (coherentHorizonCoefficient p coefficient)) :
    BrandtCutTraceWeld S coefficient where
  cutTrace := C.cutTrace
  packetCount := C.packetCount
  packetContribution := C.packetContribution
  cutTrace_eq_packetSum := C.cutTrace_eq_packetSum
  brandtTrace_eq_cutTrace := by
    unfold coherentHorizonTraceSquare
    rw [← J.trace_completeAdelic_sq]
    rw [C.adelicTrace_eq_photon_add_cutTrace, C.photon_cancelled, zero_add]

/-- Adding the concrete packet-to-horizon equality completes the covariance
weld consumed by `AnthropicFLTTraceAdapter`. -/
def CutTraceMatch.toBrandtCovarianceWeld
    {S : InvolutedHeckeTower H p} {M : HeckeEichlerMetric S}
    (J : NormalizedHeckeLift S M) (coefficient : ℕ → ℝ)
    (R : ℝ) (P : ℕ) (rho f : ℝ → ℝ)
    (C : CutTraceMatch J (Finset.Ico 1 p)
      (coherentHorizonCoefficient p coefficient))
    (hcovariance : (∑ i, C.packetContribution i) =
      compactHorizonPairCovariance R P rho f) :
    BrandtCovarianceWeld S coefficient R P rho f where
  toBrandtCutTraceWeld := C.toBrandtCutTraceWeld J coefficient
  packetSum_eq_covariance := hcovariance

/-- The centered horizon match directly supplies the finite Brandt/cut-trace
weld for the centered base coefficient. -/
def CenteredHorizonCutTraceMatch.toBrandtCutTraceWeld
    {S : InvolutedHeckeTower H p} {M : HeckeEichlerMetric S}
    (J : NormalizedHeckeLift S M) (coefficient : ℕ → ℝ)
    (C : CenteredHorizonCutTraceMatch J coefficient) :
    BrandtCutTraceWeld S (wardCenteredHorizonCoefficient S coefficient) :=
  (C.toCutTraceMatch).toBrandtCutTraceWeld J
    (wardCenteredHorizonCoefficient S coefficient)

/-- After the remaining packet/covariance identification, the same centered
object feeds the existing compact-covariance consumer. -/
def CenteredHorizonCutTraceMatch.toBrandtCovarianceWeld
    {S : InvolutedHeckeTower H p} {M : HeckeEichlerMetric S}
    (J : NormalizedHeckeLift S M) (coefficient : ℕ → ℝ)
    (R : ℝ) (P : ℕ) (rho f : ℝ → ℝ)
    (C : CenteredHorizonCutTraceMatch J coefficient)
    (hcovariance : (∑ i, C.packetContribution i) =
      compactHorizonPairCovariance R P rho f) :
    BrandtCovarianceWeld S (wardCenteredHorizonCoefficient S coefficient)
      R P rho f :=
  (C.toCutTraceMatch).toBrandtCovarianceWeld J
    (wardCenteredHorizonCoefficient S coefficient) R P rho f hcovariance

/-- The canonical finite JL equality directly supplies the Brandt/cut-trace
weld; no independently chosen lift or photon-cancellation field remains. -/
def CanonicalCenteredCutTraceMatch.toBrandtCutTraceWeld
    {S : InvolutedHeckeTower H p} {M : HeckeEichlerMetric S}
    (coefficient : ℕ → ℝ)
    (C : CanonicalCenteredCutTraceMatch S M coefficient) :
    BrandtCutTraceWeld S (wardCenteredHorizonCoefficient S coefficient) :=
  C.toCenteredHorizonCutTraceMatch.toBrandtCutTraceWeld
    (canonicalNormalizedHeckeLift S M) coefficient

/-- Adding the packet/covariance equality gives the exact finite weld consumed
by the continuum adapter. -/
def CanonicalCenteredCutTraceMatch.toBrandtCovarianceWeld
    {S : InvolutedHeckeTower H p} {M : HeckeEichlerMetric S}
    (coefficient : ℕ → ℝ) (R : ℝ) (P : ℕ) (rho f : ℝ → ℝ)
    (C : CanonicalCenteredCutTraceMatch S M coefficient)
    (hcovariance : (∑ i, C.packetContribution i) =
      compactHorizonPairCovariance R P rho f) :
    BrandtCovarianceWeld S (wardCenteredHorizonCoefficient S coefficient)
      R P rho f :=
  C.toCenteredHorizonCutTraceMatch.toBrandtCovarianceWeld
    (canonicalNormalizedHeckeLift S M) coefficient R P rho f hcovariance

#print axioms NormalizedHeckeLift.adelicHecke_eq_conj
#print axioms eichlerNormalization_mul_denormalization
#print axioms eichlerDenormalization_mul_normalization
#print axioms canonicalNormalizedHeckeLift
#print axioms canonicalNormalizedHeckeLift_adjoint
#print axioms realHeckeMatrix_commute
#print axioms canonicalNormalizedHeckeLift_commute
#print axioms canonicalHeckeEnd
#print axioms canonicalHeckeEnd_isSymmetric
#print axioms canonicalHeckeEnd_pairwise_commute
#print axioms canonicalHeckeEnd_jointEigenspaces_span
#print axioms mem_canonicalHeckeEnd_jointEigenspace_iff
#print axioms canonicalHeckeEnd_jointEigenspaces_directSum
#print axioms NormalizedHeckeLift.complete_intertwines
#print axioms NormalizedHeckeLift.completeAdelic_eq_conj
#print axioms NormalizedHeckeLift.trace_completeAdelic_sq
#print axioms NormalizedHeckeLift.complete_wave_intertwines
#print axioms NormalizedHeckeLift.complete_wave_petersson_eq_eichler
#print axioms CutTraceMatch.toBrandtCutTraceWeld
#print axioms CutTraceMatch.toBrandtCovarianceWeld
#print axioms WardCutTraceMatch.toCutTraceMatch
#print axioms CenteredHorizonCutTraceMatch.toCutTraceMatch
#print axioms CenteredHorizonCutTraceMatch.toBrandtCutTraceWeld
#print axioms CenteredHorizonCutTraceMatch.toBrandtCovarianceWeld
#print axioms CanonicalCenteredCutTraceMatch.toCenteredHorizonCutTraceMatch
#print axioms CanonicalCenteredCutTraceMatch.toBrandtCutTraceWeld
#print axioms CanonicalCenteredCutTraceMatch.toBrandtCovarianceWeld

end

end RHClose.JacquetLanglandsAdelicLift
