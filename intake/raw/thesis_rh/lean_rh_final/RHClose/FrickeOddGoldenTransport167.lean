import RHClose.FaceBrandtMetric167
import RHClose.JacquetLanglandsAdelicLift
import ClassicalRH.Confluence.GoldenCycleWitness

/-!
# FrickeOddGoldenTransport167 -- the endpoint involution transports every tooth

At level 167 the Fricke permutation fixes eleven Brandt coordinates and swaps
exactly the pairs `{4,6}` and `{7,8}`.  Its full odd subspace is therefore the
two-dimensional space spanned by the concrete golden columns

`delta_4 - delta_6`, `delta_7 - delta_8`.

Every member of an `InvolutedHeckeTower` commutes with its endpoint operator.
Consequently, once that endpoint is identified with the concrete Fricke
permutation, every Hecke operator preserves the same golden plane.  This turns
the existing `T_2` level-167 embedding into an all-index statement without
checking the prime and prime-power teeth separately.

This is a finite level-167 transport theorem.  It does not construct the
all-index tower or the cofinal family of golden levels.
-/

namespace RHClose.FrickeOddGoldenTransport167

open Matrix
open RHClose.InvoluteQToP
open RHClose.InvolutedBornWave
open RHClose.JacquetLanglandsAdelicLift
open RHClose.MetricCovariantGolden
open RHClose.SignedMetricCovariantGolden
open RHClose.GoldenMetricTraceTransport
open RHClose.FaceBrandtMetric167

noncomputable section

/-- The level-167 Fricke permutation in real coordinates. -/
def fricke167R : Matrix (Fin 15) (Fin 15) ℝ :=
  ClassicalRH.Confluence.GoldenCycleWitness.W.map (Int.cast : ℤ → ℝ)

/-- The two row functionals dual to the concrete golden columns. -/
def brandtGoldenLeftInverse167 : Matrix (Fin 2) (Fin 15) ℝ :=
  (1 / 2 : ℝ) • brandtGoldenBasis167.transpose

/-- Read the two independent coordinates of a Fricke-odd two-column matrix. -/
def oddCoordinateMatrix (X : Matrix (Fin 15) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  brandtGoldenLeftInverse167 * X

/-- The two concrete golden columns are Fricke odd. -/
theorem fricke167R_mul_brandtGoldenBasis167 :
    fricke167R * brandtGoldenBasis167 = -brandtGoldenBasis167 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [fricke167R, ClassicalRH.Confluence.GoldenCycleWitness.W,
      brandtGoldenBasis167, Matrix.mul_apply, Fin.sum_univ_succ]

/-- The selected rows are a left inverse to the concrete golden inclusion. -/
theorem brandtGoldenLeftInverse167_mul_basis :
    brandtGoldenLeftInverse167 * brandtGoldenBasis167 =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [brandtGoldenLeftInverse167, brandtGoldenBasis167,
      Matrix.mul_apply, Fin.sum_univ_succ]

/-- Reading the two supported rows recovers the intrinsic coordinates. -/
theorem oddCoordinateMatrix_mul_brandtGoldenBasis167
    (A : Matrix (Fin 2) (Fin 2) ℝ) :
    oddCoordinateMatrix (brandtGoldenBasis167 * A) = A := by
  rw [oddCoordinateMatrix, ← Matrix.mul_assoc,
    brandtGoldenLeftInverse167_mul_basis, Matrix.one_mul]

set_option maxHeartbeats 800000 in
/-- The concrete inclusion followed by its left inverse is exactly the
orthogonal algebraic projector `(I-W)/2` onto the Fricke-odd space. -/
theorem brandtGoldenBasis167_mul_leftInverse :
    brandtGoldenBasis167 * brandtGoldenLeftInverse167 =
      (1 / 2 : ℝ) • (1 - fricke167R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [brandtGoldenBasis167, brandtGoldenLeftInverse167, fricke167R,
      ClassicalRH.Confluence.GoldenCycleWitness.W, Matrix.mul_apply,
      Fin.sum_univ_succ]

/-- The two golden columns span the entire Fricke-odd subspace. -/
theorem reconstruct_frickeOdd_matrix
    (X : Matrix (Fin 15) (Fin 2) ℝ)
    (hX : fricke167R * X = -X) :
    brandtGoldenBasis167 * oddCoordinateMatrix X = X := by
  rw [oddCoordinateMatrix, ← Matrix.mul_assoc,
    brandtGoldenBasis167_mul_leftInverse, Matrix.smul_mul,
    Matrix.sub_mul, Matrix.one_mul, hX]
  ext i j
  simp [sub_neg_eq_add]
  ring

/-- The operator induced on the full Fricke-odd/golden plane. -/
def frickeOddRestriction (A : Matrix (Fin 15) (Fin 15) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  oddCoordinateMatrix (A * brandtGoldenBasis167)

/-- Every operator commuting with Fricke preserves the complete golden plane. -/
theorem mul_brandtGoldenBasis167_eq_restriction
    (A : Matrix (Fin 15) (Fin 15) ℝ)
    (hcomm : fricke167R * A = A * fricke167R) :
    A * brandtGoldenBasis167 =
      brandtGoldenBasis167 * frickeOddRestriction A := by
  symm
  apply reconstruct_frickeOdd_matrix
  calc
    fricke167R * (A * brandtGoldenBasis167) =
        (fricke167R * A) * brandtGoldenBasis167 := by
          rw [Matrix.mul_assoc]
    _ = (A * fricke167R) * brandtGoldenBasis167 := by rw [hcomm]
    _ = A * (fricke167R * brandtGoldenBasis167) := by
          rw [Matrix.mul_assoc]
    _ = A * (-brandtGoldenBasis167) := by
          rw [fricke167R_mul_brandtGoldenBasis167]
    _ = -(A * brandtGoldenBasis167) := by simp

/-- Identifying the tower endpoint with Fricke makes every Hecke tooth
preserve the same two-dimensional golden space. -/
theorem realHeckeMatrix_mul_brandtGoldenBasis167
    (S : InvolutedHeckeTower 15 167)
    (hlevel : realHeckeMatrix S 167 = fricke167R) (n : ℕ) :
    realHeckeMatrix S n * brandtGoldenBasis167 =
      brandtGoldenBasis167 * frickeOddRestriction (realHeckeMatrix S n) := by
  apply mul_brandtGoldenBasis167_eq_restriction
  rw [← hlevel]
  have hcast := congrArg (Int.castRingHom ℝ).mapMatrix
    (S.toHeckeTower.commute 167 n)
  simp only [RingHom.mapMatrix_apply] at hcast
  rw [Matrix.map_mul, Matrix.map_mul] at hcast
  simpa [realHeckeMatrix] using hcast

/-- The induced action of the concrete `T_2=B_2(167)` is the golden
companion operator already used by the metric transport. -/
theorem frickeOddRestriction_B167_eq_goldenOperator :
    frickeOddRestriction
        ClassicalRH.Confluence.EichlerMetric.B167R = goldenOperator := by
  unfold frickeOddRestriction
  rw [brandtGoldenBasis167_intertwines,
    oddCoordinateMatrix_mul_brandtGoldenBasis167]

/-! ## Every restricted Hecke tooth is affine in the golden generator -/

/-- The commutant of the two-dimensional golden companion matrix consists of
affine polynomials in that matrix. -/
theorem eq_goldenShell_of_commutes_goldenOperator
    (C : Matrix (Fin 2) (Fin 2) ℝ)
    (hcomm : C * goldenOperator = goldenOperator * C) :
    C = goldenShell (C 0 0) (-C 0 1) := by
  have h00 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ => X 0 0) hcomm
  have h01 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ => X 0 1) hcomm
  have h10 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ => X 1 0) hcomm
  have h11 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ => X 1 1) hcomm
  simp [goldenOperator, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [goldenShell, goldenOperator] <;> linarith

/-- If an ambient operator preserves the Fricke-odd plane and commutes with
`B_2(167)`, then its induced two-dimensional action commutes with the golden
generator. -/
theorem frickeOddRestriction_commutes_goldenOperator
    (A : Matrix (Fin 15) (Fin 15) ℝ)
    (hfricke : fricke167R * A = A * fricke167R)
    (hhecke : A * ClassicalRH.Confluence.EichlerMetric.B167R =
      ClassicalRH.Confluence.EichlerMetric.B167R * A) :
    frickeOddRestriction A * goldenOperator =
      goldenOperator * frickeOddRestriction A := by
  let S := brandtGoldenBasis167
  let L := brandtGoldenLeftInverse167
  let R := frickeOddRestriction A
  let B := ClassicalRH.Confluence.EichlerMetric.B167R
  have hLS : L * S = (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    brandtGoldenLeftInverse167_mul_basis
  have hAS : A * S = S * R :=
    mul_brandtGoldenBasis167_eq_restriction A hfricke
  have hBS : B * S = S * goldenOperator :=
    brandtGoldenBasis167_intertwines
  have hSR : S * (R * goldenOperator) =
      S * (goldenOperator * R) := by
    calc
      S * (R * goldenOperator) = (S * R) * goldenOperator := by
        rw [Matrix.mul_assoc]
      _ = (A * S) * goldenOperator := by rw [hAS]
      _ = A * (S * goldenOperator) := by rw [Matrix.mul_assoc]
      _ = A * (B * S) := by rw [hBS]
      _ = (A * B) * S := by rw [Matrix.mul_assoc]
      _ = (B * A) * S := by rw [hhecke]
      _ = B * (A * S) := by rw [Matrix.mul_assoc]
      _ = B * (S * R) := by rw [hAS]
      _ = (B * S) * R := by rw [Matrix.mul_assoc]
      _ = (S * goldenOperator) * R := by rw [hBS]
      _ = S * (goldenOperator * R) := by rw [Matrix.mul_assoc]
  have hcancel := congrArg (fun X => L * X) hSR
  simp only [← Matrix.mul_assoc, hLS, Matrix.one_mul] at hcancel
  simpa [R] using hcancel

/-- Real casting preserves the tower's all-index commutation law.  This local
copy keeps the finite bridge independent of the heavier JL compiled artifact. -/
theorem realHeckeMatrix_commutes_local
    (S : InvolutedHeckeTower 15 167) (m n : ℕ) :
    realHeckeMatrix S m * realHeckeMatrix S n =
      realHeckeMatrix S n * realHeckeMatrix S m := by
  have hcast := congrArg (Int.castRingHom ℝ).mapMatrix
    (S.toHeckeTower.commute m n)
  simp only [RingHom.mapMatrix_apply] at hcast
  rw [Matrix.map_mul, Matrix.map_mul] at hcast
  simpa [realHeckeMatrix] using hcast

/-- Once `T_2` and the endpoint are identified with the concrete level-167
matrices, every Hecke tooth restricts to an affine golden shell. -/
theorem realHeckeMatrix_restriction_eq_goldenShell
    (S : InvolutedHeckeTower 15 167)
    (hlevel : realHeckeMatrix S 167 = fricke167R)
    (htwo : realHeckeMatrix S 2 =
      ClassicalRH.Confluence.EichlerMetric.B167R) (n : ℕ) :
    frickeOddRestriction (realHeckeMatrix S n) =
      goldenShell
        (frickeOddRestriction (realHeckeMatrix S n) 0 0)
        (-frickeOddRestriction (realHeckeMatrix S n) 0 1) := by
  apply eq_goldenShell_of_commutes_goldenOperator
  apply frickeOddRestriction_commutes_goldenOperator
  · rw [← hlevel]
    exact realHeckeMatrix_commutes_local S 167 n
  · rw [← htwo]
    exact realHeckeMatrix_commutes_local S n 2

/-! ## A constructed metric packet from any compatible level-167 tower -/

/-- The affine shell coefficients extracted from the actual restriction of
each Hecke operator to the concrete Fricke-odd plane. -/
def heckeRestrictionShellFamily167
    (S : InvolutedHeckeTower 15 167) : SignedGoldenShellFamily Unit where
  traceSign := fun _ => -1
  traceSign_sq := by intro P; norm_num
  coeffI := fun _ n => frickeOddRestriction (realHeckeMatrix S n) 0 0
  coeffGolden := fun _ n => -frickeOddRestriction (realHeckeMatrix S n) 0 1

/-- The target action of the extracted shell family is the literal restriction
of the ambient Hecke operator. -/
theorem heckeRestrictionShellFamily167_targetAction
    (S : InvolutedHeckeTower 15 167)
    (hlevel : realHeckeMatrix S 167 = fricke167R)
    (htwo : realHeckeMatrix S 2 =
      ClassicalRH.Confluence.EichlerMetric.B167R) (n : ℕ) :
    (heckeRestrictionShellFamily167 S).targetAction () n =
      frickeOddRestriction (realHeckeMatrix S n) := by
  rw [realHeckeMatrix_restriction_eq_goldenShell S hlevel htwo n]
  simp [SignedGoldenShellFamily.targetAction,
    heckeRestrictionShellFamily167, signedGoldenShell, signedGoldenOperator,
    goldenShell]

/-- The metric-corrected face map intertwines every tooth of a compatible
level-167 tower with the constructed intrinsic shell family. -/
theorem metricFaceToBrandt167_intertwines_all
    (S : InvolutedHeckeTower 15 167)
    (hlevel : realHeckeMatrix S 167 = fricke167R)
    (htwo : realHeckeMatrix S 2 =
      ClassicalRH.Confluence.EichlerMetric.B167R) (n : ℕ) :
    realHeckeMatrix S n * metricFaceToBrandt167 =
      metricFaceToBrandt167 *
        (heckeRestrictionShellFamily167 S).sourceAction () n := by
  unfold metricFaceToBrandt167
  calc
    realHeckeMatrix S n * (brandtGoldenBasis167 * octantToGolden) =
        (realHeckeMatrix S n * brandtGoldenBasis167) * octantToGolden := by
          rw [Matrix.mul_assoc]
    _ = (brandtGoldenBasis167 *
          frickeOddRestriction (realHeckeMatrix S n)) * octantToGolden := by
          rw [realHeckeMatrix_mul_brandtGoldenBasis167 S hlevel n]
    _ = brandtGoldenBasis167 *
          (frickeOddRestriction (realHeckeMatrix S n) * octantToGolden) := by
          rw [Matrix.mul_assoc]
    _ = brandtGoldenBasis167 *
          ((heckeRestrictionShellFamily167 S).targetAction () n *
            octantToGolden) := by
          rw [heckeRestrictionShellFamily167_targetAction S hlevel htwo n]
    _ = brandtGoldenBasis167 *
          (octantToGolden *
            (heckeRestrictionShellFamily167 S).sourceAction () n) := by
          rw [← SignedGoldenShellFamily.frame_intertwines]
    _ = (brandtGoldenBasis167 * octantToGolden) *
          (heckeRestrictionShellFamily167 S).sourceAction () n := by
          rw [Matrix.mul_assoc]

/-- A compatible all-index tower and its actual reciprocal-Eichler metric
therefore construct the existing metric-packet object at level 167. -/
def heckeRestrictionMetricEmbedding167
    (S : InvolutedHeckeTower 15 167) (M : HeckeEichlerMetric S)
    (hmetric : RHClose.HeckeEnergyGram.normGram M = reciprocalEichlerGram167)
    (hlevel : realHeckeMatrix S 167 = fricke167R)
    (htwo : realHeckeMatrix S 2 =
      ClassicalRH.Confluence.EichlerMetric.B167R) :
    GoldenHeckeMetricEmbedding S M (heckeRestrictionShellFamily167 S) () where
  embed := metricFaceToBrandt167
  isometry := by
    rw [hmetric]
    exact metricFaceToBrandt167_isometry
  intertwines := metricFaceToBrandt167_intertwines_all S hlevel htwo

#print axioms fricke167R_mul_brandtGoldenBasis167
#print axioms brandtGoldenLeftInverse167_mul_basis
#print axioms oddCoordinateMatrix_mul_brandtGoldenBasis167
#print axioms brandtGoldenBasis167_mul_leftInverse
#print axioms reconstruct_frickeOdd_matrix
#print axioms mul_brandtGoldenBasis167_eq_restriction
#print axioms realHeckeMatrix_mul_brandtGoldenBasis167
#print axioms frickeOddRestriction_B167_eq_goldenOperator
#print axioms eq_goldenShell_of_commutes_goldenOperator
#print axioms frickeOddRestriction_commutes_goldenOperator
#print axioms realHeckeMatrix_commutes_local
#print axioms realHeckeMatrix_restriction_eq_goldenShell
#print axioms heckeRestrictionShellFamily167_targetAction
#print axioms metricFaceToBrandt167_intertwines_all
#print axioms heckeRestrictionMetricEmbedding167

end

end RHClose.FrickeOddGoldenTransport167
