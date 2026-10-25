import RHClose.PressureBesselSupplier
import RiemannHypothesis.SpectralCalculus

/-!
# Canonical pressure lift from independent source coordinates

This module composes the actual weighted Hecke tooth Gram matrix with the
Moore--Penrose inverse-square-root pressure solve.  Source coefficients are
inputs; the tooth vector is defined from them.  Consequently no surjectivity
or pointwise equality `C_n u_n = y_n` is assumed.
-/

namespace RHClose.CanonicalPressureLift

noncomputable section

open Matrix MeasureTheory
open scoped BigOperators InnerProductSpace MatrixOrder
open RHClose.InvoluteQToP
open RHClose.GoldenDiagonalPencil
open RHClose.GoldenPrimeToothWeight
open RHClose.ToothResolvedCarrier
open RHClose.HeckeEnergyGram
open RHClose.PressurePseudoinverse
open RHClose.PressureBesselSupplier
open RiemannHypothesis.SpectralBridge

variable {H p : ℕ}
variable {EC : Type*} [NormedAddCommGroup EC] [InnerProductSpace ℂ EC]

/-- Least strictly positive value of a finite real family, totalized to zero
when the family has no positive value. -/
def finitePositiveFloor {ι : Type*} [Fintype ι] (lambda : ι → ℝ) : ℝ :=
  if hs : (Finset.univ.filter fun i => 0 < lambda i).Nonempty then
    ((Finset.univ.filter fun i => 0 < lambda i).image lambda).min'
      (hs.image lambda)
  else 0

theorem finitePositiveFloor_nonneg {ι : Type*} [Fintype ι]
    (lambda : ι → ℝ) : 0 ≤ finitePositiveFloor lambda := by
  classical
  unfold finitePositiveFloor
  split
  next hs =>
    have hm := Finset.min'_mem
      ((Finset.univ.filter fun i => 0 < lambda i).image lambda)
      (hs.image lambda)
    rcases Finset.mem_image.mp hm with ⟨i, hi, hval⟩
    rw [← hval]
    exact le_of_lt (Finset.mem_filter.mp hi).2
  next hs => exact le_rfl

theorem finitePositiveFloor_le_of_pos {ι : Type*} [Fintype ι]
    (lambda : ι → ℝ) (i : ι) (hi : 0 < lambda i) :
    finitePositiveFloor lambda ≤ lambda i := by
  classical
  unfold finitePositiveFloor
  split
  next hs =>
    exact Finset.min'_le
      ((Finset.univ.filter fun i => 0 < lambda i).image lambda)
      (lambda i) (Finset.mem_image.mpr ⟨i, by simp [hi], rfl⟩)
  next hs =>
    exact False.elim (hs ⟨i, by simp [hi]⟩)

/-- Diagonal change of variables from Euclidean coordinates to the
reciprocal-Eichler metric. -/
def sqrtWeightDiag {S : InvolutedHeckeTower H p}
    (M : HeckeEichlerMetric S) : Matrix (Fin H) (Fin H) ℝ :=
  Matrix.diagonal (fun i => Real.sqrt (M.weight i))

/-- The actual weighted tooth Gram in Euclidean-normalized Eichler
coordinates. -/
def normalizedWeightedToothGram (S : InvolutedHeckeTower H p)
    (M : HeckeEichlerMetric S) (n : ℕ) : Matrix (Fin H) (Fin H) ℝ :=
  (sqrtWeightDiag M)ᴴ * weightedToothGram S M n * sqrtWeightDiag M

theorem normalizedWeightedToothGram_posSemidef
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    {n : ℕ} (hn : 0 < n) (hnp : n ≤ p) :
    (normalizedWeightedToothGram S M n).PosSemidef := by
  exact (weightedToothGram_posSemidef S M hn hnp).conjTranspose_mul_mul_same
    (sqrtWeightDiag M)

/-- Symmetry of the normalized tooth operator. -/
theorem normalizedWeightedToothGram_isHermitian
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    {n : ℕ} (hn : 0 < n) (hnp : n ≤ p) :
    (normalizedWeightedToothGram S M n).IsHermitian :=
  (normalizedWeightedToothGram_posSemidef S M hn hnp).isHermitian

/-- The normalized Moore--Penrose pressure potential in Euclidean
coordinates. -/
def normalizedPressureSolve
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (n : ℕ) (hn : 0 < n) (hnp : n ≤ p) :
    Vec H →ₗ[ℝ] Vec H :=
  pressureSpectralSolve
    (Matrix.isHermitian_iff_isSymmetric.mp
      (normalizedWeightedToothGram_isHermitian S M hn hnp))
    finrank_euclideanSpace_fin

/-- Return the pressure potential to the original Eichler coordinates. -/
def canonicalPressureToothLift
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (n : ℕ) (hn : 0 < n) (hnp : n ≤ p) (y : Vec H) : Fin H → ℝ :=
  sqrtWeightDiag M *ᵥ
    WithLp.ofLp (normalizedPressureSolve S M n hn hnp y)

/-- The Eichler norm of the lifted potential is exactly the Euclidean norm of
the normalized pressure solve. -/
theorem eichlerNormSq_canonicalPressureToothLift
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (n : ℕ) (hn : 0 < n) (hnp : n ≤ p) (y : Vec H) :
    eichlerNormSq M (canonicalPressureToothLift S M n hn hnp y) =
      ‖normalizedPressureSolve S M n hn hnp y‖ ^ 2 := by
  unfold eichlerNormSq canonicalPressureToothLift sqrtWeightDiag
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Matrix.mulVec_diagonal, Real.norm_eq_abs, sq_abs]
  apply Finset.sum_congr rfl
  intro i hi
  have hw : 0 < M.weight i := M.weight_pos i
  rw [div_eq_iff hw.ne']
  rw [mul_pow, Real.sq_sqrt hw.le]
  ring

/-- The actual weighted Hecke energy of the lifted potential is the quadratic
energy of the normalized pressure solve. -/
theorem weightedEnergy_canonicalPressureToothLift_eq_inner
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (n : ℕ) (hn : 0 < n) (hnp : n ≤ p) (y : Vec H) :
    vonMangoldtSqrtCoefficient n *
        waveLaplacianQuadratic S M
          (canonicalPressureToothLift S M n hn hnp y) n =
      ⟪normalizedPressureSolve S M n hn hnp y,
        (normalizedWeightedToothGram S M n).toEuclideanLin
          (normalizedPressureSolve S M n hn hnp y)⟫_ℝ := by
  let z := normalizedPressureSolve S M n hn hnp y
  let D := sqrtWeightDiag M
  let K := weightedToothGram S M n
  calc
    vonMangoldtSqrtCoefficient n *
          waveLaplacianQuadratic S M
            (canonicalPressureToothLift S M n hn hnp y) n =
        (D *ᵥ WithLp.ofLp z) ⬝ᵥ K *ᵥ (D *ᵥ WithLp.ofLp z) := by
          symm
          exact weightedToothGram_quadratic S M
            (canonicalPressureToothLift S M n hn hnp y) n
    _ = WithLp.ofLp z ⬝ᵥ (D.transpose * K * D) *ᵥ WithLp.ofLp z :=
      RHClose.GoldenEnergyAdapter.quadratic_pullback K D (WithLp.ofLp z)
    _ = ⟪z, (normalizedWeightedToothGram S M n).toEuclideanLin z⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [Matrix.ofLp_toEuclideanLin_apply, star_trivial]
      rw [dotProduct_comm]
      unfold normalizedWeightedToothGram D K sqrtWeightDiag
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]

/-- The actual weighted Hecke energy of the canonical pressure lift contracts
the independently supplied Euclidean source norm. -/
theorem weightedEnergy_canonicalPressureToothLift_le_normSq
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (n : ℕ) (hn : 0 < n) (hnp : n ≤ p) (y : Vec H) :
    vonMangoldtSqrtCoefficient n *
        waveLaplacianQuadratic S M
          (canonicalPressureToothLift S M n hn hnp y) n ≤ ‖y‖ ^ 2 := by
  rw [weightedEnergy_canonicalPressureToothLift_eq_inner]
  exact inner_pressureSpectralSolve_le_sourceNormSq
    (Matrix.isHermitian_iff_isSymmetric.mp
      (normalizedWeightedToothGram_isHermitian S M hn hnp))
    finrank_euclideanSpace_fin y

/-- The complete local one-eighth pressure estimate on the actual normalized
Hecke tooth.  Kernel support is automatic because the spectral solve is zero
there; only a lower bound on its positive eigenvalues is required. -/
theorem canonicalPressureTooth_form_le_nine_normSq
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (n : ℕ) (hn : 0 < n) (hnp : n ≤ p) (y : Vec H) (kappa : ℝ)
    (hkappa : 0 ≤ kappa)
    (hfloor : ∀ i,
      0 < (Matrix.isHermitian_iff_isSymmetric.mp
          (normalizedWeightedToothGram_isHermitian S M hn hnp)).eigenvalues
            finrank_euclideanSpace_fin i →
        kappa ≤ (Matrix.isHermitian_iff_isSymmetric.mp
          (normalizedWeightedToothGram_isHermitian S M hn hnp)).eigenvalues
            finrank_euclideanSpace_fin i) :
    (16 * kappa / (toothBasePrime n : ℝ)) *
          eichlerNormSq M (canonicalPressureToothLift S M n hn hnp y) +
        vonMangoldtSqrtCoefficient n *
          waveLaplacianQuadratic S M
            (canonicalPressureToothLift S M n hn hnp y) n ≤
      9 * ‖y‖ ^ 2 := by
  rw [eichlerNormSq_canonicalPressureToothLift,
    weightedEnergy_canonicalPressureToothLift_eq_inner]
  exact pressureSpectralForm_le_nine_sourceNormSq
    (Matrix.isHermitian_iff_isSymmetric.mp
      (normalizedWeightedToothGram_isHermitian S M hn hnp))
    finrank_euclideanSpace_fin y kappa (toothBasePrime n : ℝ) hkappa
    (by exact_mod_cast toothBasePrime_two_le n) hfloor

/-- Apply the canonical pressure lift at every arithmetic tooth through the
level, and return zero outside that finite range. -/
def canonicalPressureFamilyLift
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (y : ℕ → Vec H) : ℕ → Fin H → ℝ :=
  fun n => if hn : n ∈ Finset.Icc 1 p then
    canonicalPressureToothLift S M n (Finset.mem_Icc.mp hn).1
      (Finset.mem_Icc.mp hn).2 (y n)
  else 0

theorem canonicalPressureFamilyLift_apply_of_mem
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (y : ℕ → Vec H) {n : ℕ} (hn : n ∈ Finset.Icc 1 p) :
    canonicalPressureFamilyLift S M y n =
      canonicalPressureToothLift S M n (Finset.mem_Icc.mp hn).1
        (Finset.mem_Icc.mp hn).2 (y n) := by
  simp only [canonicalPressureFamilyLift, hn, dite_true]

/-- The actual tooth-resolved golden form of the canonical pressure family is
bounded by nine times the sum of the independent source norms.  The source is
arbitrary; no equation `C_n u_n = y_n` is assumed. -/
theorem canonicalPressureFamily_form_le_nine_sum_normSq
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (floors : PrimeToothSpectralFloors S M) (y : ℕ → Vec H)
    (hsupport : ∀ n ∈ Finset.Icc 1 p,
      floors.support n (canonicalPressureFamilyLift S M y n)) :
    toothResolvedWeightedNormSq M (primeToothNormWeight floors)
          (canonicalPressureFamilyLift S M y) +
        toothResolvedPrimeEnergy S M (canonicalPressureFamilyLift S M y) ≤
      9 * ∑ n ∈ Finset.Icc 1 p, ‖y n‖ ^ 2 := by
  apply RHClose.PressureToothEstimate.toothResolved_norm_add_energy_le_nine_mul_sourceSum
    floors (canonicalPressureFamilyLift S M y) hsupport (fun n => ‖y n‖ ^ 2)
  intro n hn
  rw [canonicalPressureFamilyLift_apply_of_mem S M y hn]
  exact weightedEnergy_canonicalPressureToothLift_le_normSq S M n
    (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2 (y n)

/-- Direct tooth norm weight from a positive-eigenvalue floor of the
normalized actual Hecke Gram. -/
def normalizedPressureNormWeight (kappa : ℕ → ℝ) (n : ℕ) : ℝ :=
  16 * kappa n / (toothBasePrime n : ℝ)

/-- Canonical finite floor: the least strictly positive eigenvalue of the
normalized actual weighted tooth, and zero outside the cutoff or when the
tooth has no positive eigenvalue. -/
def canonicalPressureKappa
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S) (n : ℕ) : ℝ :=
  if hn : n ∈ Finset.Icc 1 p then
    finitePositiveFloor
      ((Matrix.isHermitian_iff_isSymmetric.mp
        (normalizedWeightedToothGram_isHermitian S M
          (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2)).eigenvalues
            finrank_euclideanSpace_fin)
  else 0

theorem canonicalPressureKappa_nonneg
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    {n : ℕ} (hn : n ∈ Finset.Icc 1 p) :
    0 ≤ canonicalPressureKappa S M n := by
  rw [canonicalPressureKappa, dif_pos hn]
  exact finitePositiveFloor_nonneg _

theorem canonicalPressureKappa_le_positive_eigenvalue
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    {n : ℕ} (hn : n ∈ Finset.Icc 1 p) (i : Fin H)
    (hi : 0 < (Matrix.isHermitian_iff_isSymmetric.mp
        (normalizedWeightedToothGram_isHermitian S M
          (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2)).eigenvalues
            finrank_euclideanSpace_fin i) :
    canonicalPressureKappa S M n ≤
      (Matrix.isHermitian_iff_isSymmetric.mp
        (normalizedWeightedToothGram_isHermitian S M
          (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2)).eigenvalues
            finrank_euclideanSpace_fin i := by
  rw [canonicalPressureKappa, dif_pos hn]
  exact finitePositiveFloor_le_of_pos _ i hi

/-- All-tooth version with automatic kernel removal.  Unlike the older
support-bearing formulation, this theorem needs no separate support predicate
for the vectors produced by the pressure solve. -/
theorem canonicalPressureFamily_form_le_nine_sum_normSq_of_eigenvalueFloor
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (y : ℕ → Vec H) (kappa : ℕ → ℝ)
    (hkappa : ∀ n ∈ Finset.Icc 1 p, 0 ≤ kappa n)
    (hfloor : ∀ n (hn : n ∈ Finset.Icc 1 p) i,
      0 < (Matrix.isHermitian_iff_isSymmetric.mp
          (normalizedWeightedToothGram_isHermitian S M
            (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2)).eigenvalues
            finrank_euclideanSpace_fin i →
        kappa n ≤ (Matrix.isHermitian_iff_isSymmetric.mp
          (normalizedWeightedToothGram_isHermitian S M
            (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2)).eigenvalues
            finrank_euclideanSpace_fin i) :
    toothResolvedWeightedNormSq M (normalizedPressureNormWeight kappa)
          (canonicalPressureFamilyLift S M y) +
        toothResolvedPrimeEnergy S M (canonicalPressureFamilyLift S M y) ≤
      9 * ∑ n ∈ Finset.Icc 1 p, ‖y n‖ ^ 2 := by
  unfold toothResolvedWeightedNormSq toothResolvedPrimeEnergy
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  rw [canonicalPressureFamilyLift_apply_of_mem S M y hn]
  exact canonicalPressureTooth_form_le_nine_normSq S M n
    (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2 (y n) (kappa n)
    (hkappa n hn) (hfloor n hn)

/-- Fully constructed finite pressure estimate using the canonical least
positive eigenvalue at every tooth. -/
theorem canonicalPressureFamily_form_le_nine_sum_normSq_canonical
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (y : ℕ → Vec H) :
    toothResolvedWeightedNormSq M
          (normalizedPressureNormWeight (canonicalPressureKappa S M))
          (canonicalPressureFamilyLift S M y) +
        toothResolvedPrimeEnergy S M (canonicalPressureFamilyLift S M y) ≤
      9 * ∑ n ∈ Finset.Icc 1 p, ‖y n‖ ^ 2 := by
  apply canonicalPressureFamily_form_le_nine_sum_normSq_of_eigenvalueFloor
    S M y (canonicalPressureKappa S M)
  · intro n hn
    exact canonicalPressureKappa_nonneg S M hn
  · intro n hn i hi
    exact canonicalPressureKappa_le_positive_eigenvalue S M hn i hi

/-- Real source vector extracted from the first-slot complex matrix
coefficients at one tooth.  It is zero outside the finite cutoff. -/
def realCoefficientSource (p H : ℕ)
    (analysisVector : cutoffToothCoordinate p H → EC) (h : EC) :
    ℕ → Vec H :=
  fun n => if hn : n ∈ Finset.Icc 1 p then
    WithLp.toLp 2 (fun i =>
      RCLike.re ⟪h, analysisVector (⟨n, hn⟩, i)⟫_ℂ)
  else 0

theorem realCoefficientSource_normSq_of_mem
    (analysisVector : cutoffToothCoordinate p H → EC) (h : EC)
    {n : ℕ} (hn : n ∈ Finset.Icc 1 p) :
    ‖realCoefficientSource p H analysisVector h n‖ ^ 2 =
      ∑ i : Fin H,
        (RCLike.re ⟪h, analysisVector (⟨n, hn⟩, i)⟫_ℂ) ^ 2 := by
  simp only [realCoefficientSource, hn, dite_true, EuclideanSpace.norm_sq_eq,
    Real.norm_eq_abs, sq_abs]

/-- Discarding the imaginary parts of the complex coefficients is a
contraction after summing over the complete finite tooth/mode index. -/
theorem sum_normSq_realCoefficientSource_le_sum_normSq_inner
    (analysisVector : cutoffToothCoordinate p H → EC) (h : EC) :
    (∑ n ∈ Finset.Icc 1 p,
        ‖realCoefficientSource p H analysisVector h n‖ ^ 2) ≤
      ∑ a : cutoffToothCoordinate p H,
        ‖⟪h, analysisVector a⟫_ℂ‖ ^ 2 := by
  calc
    (∑ n ∈ Finset.Icc 1 p,
        ‖realCoefficientSource p H analysisVector h n‖ ^ 2) =
        ∑ n : {n : ℕ // n ∈ Finset.Icc 1 p}, ∑ i : Fin H,
          (RCLike.re ⟪h, analysisVector (n, i)⟫_ℂ) ^ 2 := by
            rw [Finset.sum_subtype (Finset.Icc 1 p) (fun _ => Iff.rfl)]
            apply Finset.sum_congr rfl
            intro n hn
            exact realCoefficientSource_normSq_of_mem analysisVector h n.2
    _ ≤ ∑ n : {n : ℕ // n ∈ Finset.Icc 1 p}, ∑ i : Fin H,
          ‖⟪h, analysisVector (n, i)⟫_ℂ‖ ^ 2 := by
            apply Finset.sum_le_sum
            intro n hn
            apply Finset.sum_le_sum
            intro i hi
            simpa [pow_two, Complex.normSq_eq_norm_sq] using
              Complex.re_sq_le_normSq ⟪h, analysisVector (n, i)⟫_ℂ
    _ = ∑ a : cutoffToothCoordinate p H,
          ‖⟪h, analysisVector a⟫_ℂ‖ ^ 2 := by
            rw [Fintype.sum_prod_type]

/-- Preferred finite FLT composition with no pointwise-surjectivity premise.
The matrix coefficients define the independent source; the canonical
Moore--Penrose lift then defines the actual vector at every prime-power tooth.
Only support of the resulting lift and the FLT output norm bound remain as
finite hypotheses. -/
theorem canonicalPressureFamily_form_le_of_complexOutputBound
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (floors : PrimeToothSpectralFloors S M)
    (analysisVector : cutoffToothCoordinate p H → EC) (h : EC)
    (hsupport : ∀ n ∈ Finset.Icc 1 p,
      floors.support n
        (canonicalPressureFamilyLift S M
          (realCoefficientSource p H analysisVector h) n))
    (A : ℝ)
    (houtput :
      (∑ a : cutoffToothCoordinate p H, ‖analysisVector a‖ ^ 2) ≤ A) :
    toothResolvedWeightedNormSq M (primeToothNormWeight floors)
          (canonicalPressureFamilyLift S M
            (realCoefficientSource p H analysisVector h)) +
        toothResolvedPrimeEnergy S M
          (canonicalPressureFamilyLift S M
            (realCoefficientSource p H analysisVector h)) ≤
      9 * (‖h‖ ^ 2 * A) := by
  have hsource :
      (∑ n ∈ Finset.Icc 1 p,
        ‖realCoefficientSource p H analysisVector h n‖ ^ 2) ≤
        ‖h‖ ^ 2 * A := by
    calc
      (∑ n ∈ Finset.Icc 1 p,
          ‖realCoefficientSource p H analysisVector h n‖ ^ 2) ≤
          ∑ a : cutoffToothCoordinate p H,
            ‖⟪h, analysisVector a⟫_ℂ‖ ^ 2 :=
        sum_normSq_realCoefficientSource_le_sum_normSq_inner analysisVector h
      _ ≤ ‖h‖ ^ 2 *
          ∑ a : cutoffToothCoordinate p H, ‖analysisVector a‖ ^ 2 := by
        simpa using sum_normSq_inner_le_normSq_mul_sum_normSq_complex
          (Finset.univ : Finset (cutoffToothCoordinate p H)) analysisVector h
      _ ≤ ‖h‖ ^ 2 * A :=
        mul_le_mul_of_nonneg_left houtput (sq_nonneg ‖h‖)
  have hform := canonicalPressureFamily_form_le_nine_sum_normSq
    S M floors (realCoefficientSource p H analysisVector h) hsupport
  linarith

/-- Raw restricted-`L²` version of the canonical pressure composition.  With
`analysisFn a = R_g e_a` and `μ` the restricted Haar measure, `houtput` is the
literal conclusion of the retained FLT theorem.  The lift is defined from
the resulting matrix coefficients; no separate pointwise realization
hypothesis occurs. -/
theorem canonicalPressureFamily_form_le_of_complexIntegralOutputBound
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (floors : PrimeToothSpectralFloors S M)
    (analysisFn : cutoffToothCoordinate p H → X → ℂ)
    (hmem : ∀ a, MemLp (analysisFn a) 2 μ)
    (sourceFn : X → ℂ) (hsource : MemLp sourceFn 2 μ)
    (hsupport : ∀ n ∈ Finset.Icc 1 p,
      floors.support n
        (canonicalPressureFamilyLift S M
          (realCoefficientSource p H
            (fun a => (hmem a).toLp (analysisFn a))
            (hsource.toLp sourceFn)) n))
    (A : ℝ)
    (houtput :
      (∑ a : cutoffToothCoordinate p H,
        ∫ x, ‖analysisFn a x‖ ^ 2 ∂μ) ≤ A) :
    toothResolvedWeightedNormSq M (primeToothNormWeight floors)
          (canonicalPressureFamilyLift S M
            (realCoefficientSource p H
              (fun a => (hmem a).toLp (analysisFn a))
              (hsource.toLp sourceFn))) +
        toothResolvedPrimeEnergy S M
          (canonicalPressureFamilyLift S M
            (realCoefficientSource p H
              (fun a => (hmem a).toLp (analysisFn a))
              (hsource.toLp sourceFn))) ≤
      9 * ((∫ x, ‖sourceFn x‖ ^ 2 ∂μ) * A) := by
  have hform := canonicalPressureFamily_form_le_of_complexOutputBound
    S M floors (fun a => (hmem a).toLp (analysisFn a))
      (hsource.toLp sourceFn) hsupport A
      (by
        rw [sum_normSq_toLp_eq_sum_integral_normSq μ analysisFn hmem]
        exact houtput)
  rw [memLp_two_normSq_toLp_eq_integral_normSq μ sourceFn hsource] at hform
  exact hform

/-- Preferred FLT composition with automatic zero-mode removal.  The
convolved output vectors define the sources and hence the actual tooth lift;
the only arithmetic finite input is a lower bound on each positive eigenvalue
of the normalized Hecke tooth. -/
theorem canonicalPressureFamily_form_le_of_complexOutputBound_eigenvalueFloor
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (analysisVector : cutoffToothCoordinate p H → EC) (h : EC)
    (kappa : ℕ → ℝ)
    (hkappa : ∀ n ∈ Finset.Icc 1 p, 0 ≤ kappa n)
    (hfloor : ∀ n (hn : n ∈ Finset.Icc 1 p) i,
      0 < (Matrix.isHermitian_iff_isSymmetric.mp
          (normalizedWeightedToothGram_isHermitian S M
            (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2)).eigenvalues
            finrank_euclideanSpace_fin i →
        kappa n ≤ (Matrix.isHermitian_iff_isSymmetric.mp
          (normalizedWeightedToothGram_isHermitian S M
            (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2)).eigenvalues
            finrank_euclideanSpace_fin i)
    (A : ℝ)
    (houtput :
      (∑ a : cutoffToothCoordinate p H, ‖analysisVector a‖ ^ 2) ≤ A) :
    toothResolvedWeightedNormSq M (normalizedPressureNormWeight kappa)
          (canonicalPressureFamilyLift S M
            (realCoefficientSource p H analysisVector h)) +
        toothResolvedPrimeEnergy S M
          (canonicalPressureFamilyLift S M
            (realCoefficientSource p H analysisVector h)) ≤
      9 * (‖h‖ ^ 2 * A) := by
  have hsource :
      (∑ n ∈ Finset.Icc 1 p,
        ‖realCoefficientSource p H analysisVector h n‖ ^ 2) ≤
        ‖h‖ ^ 2 * A := by
    calc
      (∑ n ∈ Finset.Icc 1 p,
          ‖realCoefficientSource p H analysisVector h n‖ ^ 2) ≤
          ∑ a : cutoffToothCoordinate p H,
            ‖⟪h, analysisVector a⟫_ℂ‖ ^ 2 :=
        sum_normSq_realCoefficientSource_le_sum_normSq_inner analysisVector h
      _ ≤ ‖h‖ ^ 2 *
          ∑ a : cutoffToothCoordinate p H, ‖analysisVector a‖ ^ 2 := by
        simpa using sum_normSq_inner_le_normSq_mul_sum_normSq_complex
          (Finset.univ : Finset (cutoffToothCoordinate p H)) analysisVector h
      _ ≤ ‖h‖ ^ 2 * A :=
        mul_le_mul_of_nonneg_left houtput (sq_nonneg ‖h‖)
  have hform :=
    canonicalPressureFamily_form_le_nine_sum_normSq_of_eigenvalueFloor
      S M (realCoefficientSource p H analysisVector h) kappa hkappa hfloor
  linarith

/-- Final raw-integral FLT interface for the automatic pressure lift.  For a
fixed kernel and eligible cusp family, the retained FLT theorem supplies
`houtput`; the matrix coefficients are used directly to define every
prime-power tooth vector. -/
theorem canonicalPressureFamily_form_le_of_complexIntegralOutputBound_eigenvalueFloor
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (analysisFn : cutoffToothCoordinate p H → X → ℂ)
    (hmem : ∀ a, MemLp (analysisFn a) 2 μ)
    (sourceFn : X → ℂ) (hsource : MemLp sourceFn 2 μ)
    (kappa : ℕ → ℝ)
    (hkappa : ∀ n ∈ Finset.Icc 1 p, 0 ≤ kappa n)
    (hfloor : ∀ n (hn : n ∈ Finset.Icc 1 p) i,
      0 < (Matrix.isHermitian_iff_isSymmetric.mp
          (normalizedWeightedToothGram_isHermitian S M
            (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2)).eigenvalues
            finrank_euclideanSpace_fin i →
        kappa n ≤ (Matrix.isHermitian_iff_isSymmetric.mp
          (normalizedWeightedToothGram_isHermitian S M
            (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2)).eigenvalues
            finrank_euclideanSpace_fin i)
    (A : ℝ)
    (houtput :
      (∑ a : cutoffToothCoordinate p H,
        ∫ x, ‖analysisFn a x‖ ^ 2 ∂μ) ≤ A) :
    toothResolvedWeightedNormSq M (normalizedPressureNormWeight kappa)
          (canonicalPressureFamilyLift S M
            (realCoefficientSource p H
              (fun a => (hmem a).toLp (analysisFn a))
              (hsource.toLp sourceFn))) +
        toothResolvedPrimeEnergy S M
          (canonicalPressureFamilyLift S M
            (realCoefficientSource p H
              (fun a => (hmem a).toLp (analysisFn a))
              (hsource.toLp sourceFn))) ≤
      9 * ((∫ x, ‖sourceFn x‖ ^ 2 ∂μ) * A) := by
  have hform :=
    canonicalPressureFamily_form_le_of_complexOutputBound_eigenvalueFloor
      S M (fun a => (hmem a).toLp (analysisFn a))
        (hsource.toLp sourceFn) kappa hkappa hfloor A
        (by
          rw [sum_normSq_toLp_eq_sum_integral_normSq μ analysisFn hmem]
          exact houtput)
  rw [memLp_two_normSq_toLp_eq_integral_normSq μ sourceFn hsource] at hform
  exact hform

/-- Preferred fully constructed finite FLT interface.  The pressure lift,
zero-mode removal, positive spectral floors, and tooth norm weights are all
defined from the actual Hecke/Eichler matrices.  The only analytic inputs are
the raw restricted-`L²` source and output bounds. -/
theorem canonicalPressureFamily_form_le_of_complexIntegralOutputBound_canonical
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (analysisFn : cutoffToothCoordinate p H → X → ℂ)
    (hmem : ∀ a, MemLp (analysisFn a) 2 μ)
    (sourceFn : X → ℂ) (hsource : MemLp sourceFn 2 μ)
    (A : ℝ)
    (houtput :
      (∑ a : cutoffToothCoordinate p H,
        ∫ x, ‖analysisFn a x‖ ^ 2 ∂μ) ≤ A) :
    toothResolvedWeightedNormSq M
          (normalizedPressureNormWeight (canonicalPressureKappa S M))
          (canonicalPressureFamilyLift S M
            (realCoefficientSource p H
              (fun a => (hmem a).toLp (analysisFn a))
              (hsource.toLp sourceFn))) +
        toothResolvedPrimeEnergy S M
          (canonicalPressureFamilyLift S M
            (realCoefficientSource p H
              (fun a => (hmem a).toLp (analysisFn a))
              (hsource.toLp sourceFn))) ≤
      9 * ((∫ x, ‖sourceFn x‖ ^ 2 ∂μ) * A) := by
  have hsourceBound :
      (∑ n ∈ Finset.Icc 1 p,
        ‖realCoefficientSource p H
          (fun a => (hmem a).toLp (analysisFn a))
          (hsource.toLp sourceFn) n‖ ^ 2) ≤
        (∫ x, ‖sourceFn x‖ ^ 2 ∂μ) * A := by
    calc
      (∑ n ∈ Finset.Icc 1 p,
          ‖realCoefficientSource p H
            (fun a => (hmem a).toLp (analysisFn a))
            (hsource.toLp sourceFn) n‖ ^ 2) ≤
          ‖hsource.toLp sourceFn‖ ^ 2 * A := by
            have := sum_normSq_realCoefficientSource_le_sum_normSq_inner
              (fun a => (hmem a).toLp (analysisFn a))
              (hsource.toLp sourceFn)
            calc
              _ ≤ ∑ a : cutoffToothCoordinate p H,
                    ‖⟪hsource.toLp sourceFn,
                      (hmem a).toLp (analysisFn a)⟫_ℂ‖ ^ 2 := this
              _ ≤ ‖hsource.toLp sourceFn‖ ^ 2 *
                    ∑ a : cutoffToothCoordinate p H,
                      ‖(hmem a).toLp (analysisFn a)‖ ^ 2 := by
                  simpa using sum_normSq_inner_le_normSq_mul_sum_normSq_complex
                    (Finset.univ : Finset (cutoffToothCoordinate p H))
                    (fun a => (hmem a).toLp (analysisFn a))
                    (hsource.toLp sourceFn)
              _ ≤ ‖hsource.toLp sourceFn‖ ^ 2 * A := by
                  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
                  rw [sum_normSq_toLp_eq_sum_integral_normSq μ analysisFn hmem]
                  exact houtput
      _ = (∫ x, ‖sourceFn x‖ ^ 2 ∂μ) * A := by
        rw [memLp_two_normSq_toLp_eq_integral_normSq μ sourceFn hsource]
  have hform := canonicalPressureFamily_form_le_nine_sum_normSq_canonical
    S M (realCoefficientSource p H
      (fun a => (hmem a).toLp (analysisFn a))
      (hsource.toLp sourceFn))
  linarith

#print axioms normalizedWeightedToothGram_posSemidef
#print axioms eichlerNormSq_canonicalPressureToothLift
#print axioms weightedEnergy_canonicalPressureToothLift_eq_inner
#print axioms weightedEnergy_canonicalPressureToothLift_le_normSq
#print axioms canonicalPressureTooth_form_le_nine_normSq
#print axioms canonicalPressureFamilyLift_apply_of_mem
#print axioms canonicalPressureFamily_form_le_nine_sum_normSq
#print axioms canonicalPressureFamily_form_le_nine_sum_normSq_of_eigenvalueFloor
#print axioms canonicalPressureKappa_nonneg
#print axioms canonicalPressureKappa_le_positive_eigenvalue
#print axioms canonicalPressureFamily_form_le_nine_sum_normSq_canonical
#print axioms realCoefficientSource_normSq_of_mem
#print axioms sum_normSq_realCoefficientSource_le_sum_normSq_inner
#print axioms canonicalPressureFamily_form_le_of_complexOutputBound
#print axioms canonicalPressureFamily_form_le_of_complexIntegralOutputBound
#print axioms canonicalPressureFamily_form_le_of_complexOutputBound_eigenvalueFloor
#print axioms canonicalPressureFamily_form_le_of_complexIntegralOutputBound_eigenvalueFloor
#print axioms canonicalPressureFamily_form_le_of_complexIntegralOutputBound_canonical

end

end RHClose.CanonicalPressureLift
