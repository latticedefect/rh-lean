import RHClose.PressurePseudoinverse
import RHClose.HeckeEnergyGram
import Mathlib.MeasureTheory.Function.L2Space

/-!
# A Hilbert/automorphic Bessel supplier for the pressure source

The selected FLT automorphic source provides two useful level-free shapes.
The first is

`sum_j ||R_g e_j||^2 <= A_g`,

where the constant is chosen after the fixed kernel and ambient automorphic
data but before the finite orthogonal cuspidal family.  If the pressure-source
coordinates are matrix coefficients

`y_j(h) = inner (R_g e_j) h`,

ordinary Cauchy--Schwarz gives

`sum_j y_j(h)^2 <= ||h||^2 * A_g`.

The second is an operator bound `||R_g h|| <= ||g||_1 ||h||`.  If the golden
vectors form one orthonormal family, direct Bessel gives
`sum_j |inner e_j (R_g h)|^2 <= ||R_g h||^2` without the first square-sum
theorem.

This module proves both finite Hilbert-space routes for the dependent
tooth/mode index and composes them with `PressurePseudoinverse`'s all-tooth
estimate.  It supplies two exact finite source factorizations: the existing
odd-degeneracy edge source, and the canonical square root of every actual
prime-power Hecke Laplacian.  The latter avoids assuming prime-power
degeneracy data.  It does not construct the pointwise automorphic realization,
its uniform operator bound, or the two graph-to-Pólya limits.
-/

namespace RHClose.PressureBesselSupplier

noncomputable section

open scoped BigOperators InnerProductSpace
open MeasureTheory
open RHClose.PressurePseudoinverse
open RHClose.InvoluteQToP
open RHClose.GoldenDiagonalPencil
open RHClose.ToothResolvedCarrier
open RHClose.GoldenPrimeToothWeight
open RHClose.ThetaDegeneracyTooth
open RHClose.PressureToothEstimate
open RHClose.HeckeEnergyGram

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The finite dependent index of every spectral source coordinate through
the arithmetic level `p`. -/
def toothCoordinateFinset (p : ℕ) (dim : ℕ → ℕ) :
    Finset (Σ n : ℕ, Fin (dim n)) :=
  (Finset.Icc 1 p).sigma fun _ => Finset.univ

/-- Source coordinates obtained by testing one ambient Hilbert vector against
the fixed-kernel outputs indexed by tooth and spectral mode. -/
def hilbertSourceCoordinates (dim : ℕ → ℕ)
    (analysisVector : (Σ n : ℕ, Fin (dim n)) → E) (h : E) :
    (n : ℕ) → Fin (dim n) → ℝ :=
  fun n i => ⟪analysisVector ⟨n, i⟩, h⟫_ℝ

/-- Finite Cauchy--Schwarz: the sum of squared analysis coefficients is
bounded by the source norm squared times the sum of analysis-vector norms. -/
theorem sum_sq_inner_le_normSq_mul_sum_normSq
    {ι : Type*} (s : Finset ι) (analysisVector : ι → E) (h : E) :
    (∑ i ∈ s, (⟪analysisVector i, h⟫_ℝ : ℝ) ^ 2) ≤
      ‖h‖ ^ 2 * ∑ i ∈ s, ‖analysisVector i‖ ^ 2 := by
  calc
    (∑ i ∈ s, (⟪analysisVector i, h⟫_ℝ : ℝ) ^ 2) ≤
        ∑ i ∈ s, ‖analysisVector i‖ ^ 2 * ‖h‖ ^ 2 := by
          apply Finset.sum_le_sum
          intro i hi
          have hcs : ‖(⟪analysisVector i, h⟫_ℝ : ℝ)‖ ≤
              ‖analysisVector i‖ * ‖h‖ :=
            norm_inner_le_norm (𝕜 := ℝ) (analysisVector i) h
          have hsq := pow_le_pow_left₀ (norm_nonneg _ ) hcs 2
          simpa only [Real.norm_eq_abs, sq_abs, mul_pow] using hsq
    _ = ‖h‖ ^ 2 * ∑ i ∈ s, ‖analysisVector i‖ ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring

/-- The dependent tooth-family source norm is exactly the finite sum of the
ambient Hilbert matrix coefficients. -/
theorem pressureFamilySourceNormSq_hilbertSourceCoordinates
    (p : ℕ) (dim : ℕ → ℕ)
    (analysisVector : (Σ n : ℕ, Fin (dim n)) → E) (h : E) :
    pressureFamilySourceNormSq p dim
        (hilbertSourceCoordinates dim analysisVector h) =
      ∑ a ∈ toothCoordinateFinset p dim,
        (⟪analysisVector a, h⟫_ℝ : ℝ) ^ 2 := by
  unfold pressureFamilySourceNormSq sourceNormSq
    hilbertSourceCoordinates toothCoordinateFinset
  rw [Finset.sum_sigma]

/-- A square-sum bound on the fixed-kernel outputs supplies the independent
pressure-source Bessel estimate.  No orthogonality of those outputs is needed
at this stage; all orthogonality assumptions belong upstream in the theorem
that proves `houtput`.-/
theorem pressureFamilySourceNormSq_le_of_outputBound
    (p : ℕ) (dim : ℕ → ℕ)
    (analysisVector : (Σ n : ℕ, Fin (dim n)) → E) (h : E)
    (A : ℝ)
    (houtput :
      (∑ a ∈ toothCoordinateFinset p dim, ‖analysisVector a‖ ^ 2) ≤ A) :
    pressureFamilySourceNormSq p dim
        (hilbertSourceCoordinates dim analysisVector h) ≤
      ‖h‖ ^ 2 * A := by
  rw [pressureFamilySourceNormSq_hilbertSourceCoordinates]
  calc
    (∑ a ∈ toothCoordinateFinset p dim,
        (⟪analysisVector a, h⟫_ℝ : ℝ) ^ 2) ≤
      ‖h‖ ^ 2 *
        ∑ a ∈ toothCoordinateFinset p dim, ‖analysisVector a‖ ^ 2 :=
          sum_sq_inner_le_normSq_mul_sum_normSq
            (toothCoordinateFinset p dim) analysisVector h
    _ ≤ ‖h‖ ^ 2 * A :=
      mul_le_mul_of_nonneg_left houtput (sq_nonneg _)

/-! ## Direct Bessel route for `inner e_j (R_g h)` -/

/-- Ordinary finite Bessel for a real orthonormal family.  Unlike the preceding
Cauchy--Schwarz estimate, this does not require a square-sum bound on the
analysis vectors. -/
theorem sum_sq_inner_le_normSq_of_orthonormal
    {ι : Type*} {analysisVector : ι → E}
    (horth : Orthonormal ℝ analysisVector) (s : Finset ι) (z : E) :
    (∑ i ∈ s, (⟪analysisVector i, z⟫_ℝ : ℝ) ^ 2) ≤ ‖z‖ ^ 2 := by
  have h := horth.sum_inner_products_le (x := z) (s := s)
  simpa only [Real.norm_eq_abs, sq_abs] using h

/-- Direct Bessel bound for all dependent tooth coordinates through one
cutoff. -/
theorem pressureFamilySourceNormSq_le_normSq_of_orthonormal
    (p : ℕ) (dim : ℕ → ℕ)
    (analysisVector : (Σ n : ℕ, Fin (dim n)) → E)
    (horth : Orthonormal ℝ analysisVector) (z : E) :
    pressureFamilySourceNormSq p dim
        (hilbertSourceCoordinates dim analysisVector z) ≤ ‖z‖ ^ 2 := by
  rw [pressureFamilySourceNormSq_hilbertSourceCoordinates]
  exact sum_sq_inner_le_normSq_of_orthonormal
    horth (toothCoordinateFinset p dim) z

/-- The direct Bessel route composed with the pressure pseudoinverse.  The
same orthonormal family works for every cutoff automatically. -/
theorem pressureFamilyForm_le_nine_normSq_of_orthonormal
    (p : ℕ) (dim : ℕ → ℕ)
    (lambda : (n : ℕ) → Fin (dim n) → ℝ) (kappa : ℕ → ℝ)
    (analysisVector : (Σ n : ℕ, Fin (dim n)) → E)
    (horth : Orthonormal ℝ analysisVector) (z : E)
    (hkappa : ∀ n ∈ Finset.Icc 1 p, 0 ≤ kappa n)
    (hfloor : ∀ n ∈ Finset.Icc 1 p, ∀ i,
      0 < lambda n i → kappa n ≤ lambda n i) :
    pressureFamilyWeightedNormSq p dim lambda
          (hilbertSourceCoordinates dim analysisVector z) kappa +
        pressureFamilyEnergySq p dim lambda
          (hilbertSourceCoordinates dim analysisVector z) ≤
      9 * ‖z‖ ^ 2 := by
  apply pressureFamilyForm_le_of_sourceBesselBound
    p dim lambda (hilbertSourceCoordinates dim analysisVector z)
      kappa hkappa hfloor (‖z‖ ^ 2)
  exact pressureFamilySourceNormSq_le_normSq_of_orthonormal
    p dim analysisVector horth z

/-- Add a level-free operator bound, such as the selected FLT estimate
`||R_g h|| <= ||g||_1 ||h||`, to the direct Bessel route. -/
theorem pressureFamilyForm_le_of_orthonormal_operatorBound
    (p : ℕ) (dim : ℕ → ℕ)
    (lambda : (n : ℕ) → Fin (dim n) → ℝ) (kappa : ℕ → ℝ)
    (analysisVector : (Σ n : ℕ, Fin (dim n)) → E)
    (horth : Orthonormal ℝ analysisVector) (z h : E) (C : ℝ)
    (hkappa : ∀ n ∈ Finset.Icc 1 p, 0 ≤ kappa n)
    (hfloor : ∀ n ∈ Finset.Icc 1 p, ∀ i,
      0 < lambda n i → kappa n ≤ lambda n i)
    (hop : ‖z‖ ≤ C * ‖h‖) :
    pressureFamilyWeightedNormSq p dim lambda
          (hilbertSourceCoordinates dim analysisVector z) kappa +
        pressureFamilyEnergySq p dim lambda
          (hilbertSourceCoordinates dim analysisVector z) ≤
      9 * (C ^ 2 * ‖h‖ ^ 2) := by
  have hform := pressureFamilyForm_le_nine_normSq_of_orthonormal
    p dim lambda kappa analysisVector horth z hkappa hfloor
  have hzsq : ‖z‖ ^ 2 ≤ C ^ 2 * ‖h‖ ^ 2 := by
    calc
      ‖z‖ ^ 2 ≤ (C * ‖h‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg z) hop 2
      _ = C ^ 2 * ‖h‖ ^ 2 := by ring
  linarith

/-- Composition of the level-free Hilbert/automorphic output bound with the
all-tooth pressure pseudoinverse.  This is the uniform finite form estimate
required by the dense-core extension once the arithmetic matrix-coefficient
identification is supplied. -/
theorem pressureFamilyForm_le_nine_mul_normSq_mul_outputBound
    (p : ℕ) (dim : ℕ → ℕ)
    (lambda : (n : ℕ) → Fin (dim n) → ℝ) (kappa : ℕ → ℝ)
    (analysisVector : (Σ n : ℕ, Fin (dim n)) → E) (h : E)
    (hkappa : ∀ n ∈ Finset.Icc 1 p, 0 ≤ kappa n)
    (hfloor : ∀ n ∈ Finset.Icc 1 p, ∀ i,
      0 < lambda n i → kappa n ≤ lambda n i)
    (A : ℝ)
    (houtput :
      (∑ a ∈ toothCoordinateFinset p dim, ‖analysisVector a‖ ^ 2) ≤ A) :
    pressureFamilyWeightedNormSq p dim lambda
          (hilbertSourceCoordinates dim analysisVector h) kappa +
        pressureFamilyEnergySq p dim lambda
          (hilbertSourceCoordinates dim analysisVector h) ≤
      9 * (‖h‖ ^ 2 * A) := by
  apply pressureFamilyForm_le_of_sourceBesselBound
    p dim lambda (hilbertSourceCoordinates dim analysisVector h)
      kappa hkappa hfloor (‖h‖ ^ 2 * A)
  exact pressureFamilySourceNormSq_le_of_outputBound
    p dim analysisVector h A houtput

/-- One fixed output constant gives the same pressure-form bound at every
finite cutoff.  This is the quantifier order furnished by the level-free FLT
theorem once all cutoff families have been embedded into one ambient space. -/
theorem pressureFamilyForm_uniform_of_outputBound
    (dim : ℕ → ℕ)
    (lambda : (n : ℕ) → Fin (dim n) → ℝ) (kappa : ℕ → ℝ)
    (analysisVector : (Σ n : ℕ, Fin (dim n)) → E)
    (hkappa : ∀ n, 0 ≤ kappa n)
    (hfloor : ∀ n i, 0 < lambda n i → kappa n ≤ lambda n i)
    (A : ℝ)
    (houtput : ∀ p,
      (∑ a ∈ toothCoordinateFinset p dim, ‖analysisVector a‖ ^ 2) ≤ A) :
    ∀ p (h : E),
      pressureFamilyWeightedNormSq p dim lambda
            (hilbertSourceCoordinates dim analysisVector h) kappa +
          pressureFamilyEnergySq p dim lambda
            (hilbertSourceCoordinates dim analysisVector h) ≤
        9 * (‖h‖ ^ 2 * A) := by
  intro p h
  exact pressureFamilyForm_le_nine_mul_normSq_mul_outputBound
    p dim lambda kappa analysisVector h
      (fun n hn => hkappa n)
      (fun n hn i hi => hfloor n i hi) A (houtput p)

/-- Correct tower quantifiers: dimensions, spectra, weights, and the eligible
finite family may all change with the top golden level `p`, while the output
constant remains fixed.  This is the form needed to apply the selected
level-free theorem separately to each finite `p`-family. -/
theorem pressureFamilyForm_uniform_varying_of_outputBound
    (dim : ℕ → ℕ → ℕ)
    (lambda : (p n : ℕ) → Fin (dim p n) → ℝ)
    (kappa : ℕ → ℕ → ℝ)
    (analysisVector : (p : ℕ) → (Σ n : ℕ, Fin (dim p n)) → E)
    (hkappa : ∀ p n, 0 ≤ kappa p n)
    (hfloor : ∀ p n i,
      0 < lambda p n i → kappa p n ≤ lambda p n i)
    (A : ℝ)
    (houtput : ∀ p,
      (∑ a ∈ toothCoordinateFinset p (dim p),
        ‖analysisVector p a‖ ^ 2) ≤ A) :
    ∀ p (h : E),
      pressureFamilyWeightedNormSq p (dim p) (lambda p)
            (hilbertSourceCoordinates (dim p) (analysisVector p) h)
            (kappa p) +
          pressureFamilyEnergySq p (dim p) (lambda p)
            (hilbertSourceCoordinates (dim p) (analysisVector p) h) ≤
        9 * (‖h‖ ^ 2 * A) := by
  intro p h
  exact pressureFamilyForm_le_nine_mul_normSq_mul_outputBound
    p (dim p) (lambda p) (kappa p) (analysisVector p) h
      (fun n hn => hkappa p n)
      (fun n hn i hi => hfloor p n i hi) A (houtput p)

/-- Direct-Bessel tower version.  Each cutoff may have its own finite
orthonormal family and tooth spectra.  There is no cross-cutoff orthogonality
premise; the shared constant comes from the one operator bound. -/
theorem pressureFamilyForm_uniform_varying_of_orthonormalOperatorBound
    (dim : ℕ → ℕ → ℕ)
    (lambda : (p n : ℕ) → Fin (dim p n) → ℝ)
    (kappa : ℕ → ℕ → ℝ)
    (analysisVector : (p : ℕ) → (Σ n : ℕ, Fin (dim p n)) → E)
    (horth : ∀ p, Orthonormal ℝ (analysisVector p))
    (z h : E) (C : ℝ)
    (hkappa : ∀ p n, 0 ≤ kappa p n)
    (hfloor : ∀ p n i,
      0 < lambda p n i → kappa p n ≤ lambda p n i)
    (hop : ‖z‖ ≤ C * ‖h‖) :
    ∀ p,
      pressureFamilyWeightedNormSq p (dim p) (lambda p)
            (hilbertSourceCoordinates (dim p) (analysisVector p) z)
            (kappa p) +
          pressureFamilyEnergySq p (dim p) (lambda p)
            (hilbertSourceCoordinates (dim p) (analysisVector p) z) ≤
        9 * (C ^ 2 * ‖h‖ ^ 2) := by
  intro p
  exact pressureFamilyForm_le_of_orthonormal_operatorBound
    p (dim p) (lambda p) (kappa p) (analysisVector p) (horth p)
      z h C (fun n hn => hkappa p n)
      (fun n hn i hi => hfloor p n i hi) hop

/-- Exact conditional weld to the existing theta/odd-degeneracy carrier.  The
new premise `hmatch` is the arithmetic statement still to prove: at every
tooth, the concrete weighted odd-degeneracy source square must equal the sum
of squares of fixed-kernel ambient matrix coefficients.  Once that identity,
degree zero, the cuspidal floor, and the FLT output bound are supplied, the
complete golden form bound follows. -/
theorem thetaCoefficientCarrier_form_le_of_hilbertOutputBound
    {H p : ℕ} {S : InvolutedHeckeTower H p} {M : HeckeEichlerMetric S}
    {W : Type*} [AddCommMonoid W] [Module ℝ W]
    (kappa : ℕ → ℝ)
    (hkappa : ∀ n ∈ Finset.Icc 1 p, 0 ≤ kappa n)
    (hlower : ∀ n ∈ Finset.Icc 1 p, ∀ v : Fin H → ℝ,
      eichlerCuspidalSupport M v →
        kappa n * eichlerNormSq M v ≤
          vonMangoldtSqrtCoefficient n *
            waveLaplacianQuadratic S M v n)
    (coeff : ℕ → W →ₗ[ℝ] (Fin H → ℝ))
    (data : ∀ n, ThetaDegeneracyToothData S M n) (f : W)
    (hdegree : ∀ n ∈ Finset.Icc 1 p, widthDegree (coeff n f) = 0)
    (dim : ℕ → ℕ)
    (analysisVector : (Σ n : ℕ, Fin (dim n)) → E) (h : E)
    (hmatch : ∀ n ∈ Finset.Icc 1 p,
      thetaOddSourceSq coeff data f n =
        sourceNormSq (hilbertSourceCoordinates dim analysisVector h n))
    (A : ℝ)
    (houtput :
      (∑ a ∈ toothCoordinateFinset p dim, ‖analysisVector a‖ ^ 2) ≤ A) :
    toothResolvedWeightedNormSq M
          (primeToothNormWeight
            (eichlerCuspidalSpectralFloors S M kappa hkappa hlower))
          (thetaCoefficientCarrier M coeff f) +
        toothResolvedPrimeEnergy S M (thetaCoefficientCarrier M coeff f) ≤
      9 * (‖h‖ ^ 2 * A) := by
  apply thetaCoefficientCarrier_form_le_of_degreeZero_besselBound
    kappa hkappa hlower coeff data f hdegree (‖h‖ ^ 2 * A)
  calc
    (∑ n ∈ Finset.Icc 1 p, thetaOddSourceSq coeff data f n) =
        pressureFamilySourceNormSq p dim
          (hilbertSourceCoordinates dim analysisVector h) := by
            unfold pressureFamilySourceNormSq
            apply Finset.sum_congr rfl
            intro n hn
            exact hmatch n hn
    _ ≤ ‖h‖ ^ 2 * A :=
      pressureFamilySourceNormSq_le_of_outputBound
        p dim analysisVector h A houtput

/-- Direct-Bessel version of the theta weld.  Here `z` is intended to be
`R_g h(f)`, and `analysisVector` the one orthonormal family containing every
tooth/mode at this cutoff.  The remaining arithmetic premise is the toothwise
source-square identity in `hmatch`. -/
theorem thetaCoefficientCarrier_form_le_of_orthonormalSource
    {H p : ℕ} {S : InvolutedHeckeTower H p} {M : HeckeEichlerMetric S}
    {W : Type*} [AddCommMonoid W] [Module ℝ W]
    (kappa : ℕ → ℝ)
    (hkappa : ∀ n ∈ Finset.Icc 1 p, 0 ≤ kappa n)
    (hlower : ∀ n ∈ Finset.Icc 1 p, ∀ v : Fin H → ℝ,
      eichlerCuspidalSupport M v →
        kappa n * eichlerNormSq M v ≤
          vonMangoldtSqrtCoefficient n *
            waveLaplacianQuadratic S M v n)
    (coeff : ℕ → W →ₗ[ℝ] (Fin H → ℝ))
    (data : ∀ n, ThetaDegeneracyToothData S M n) (f : W)
    (hdegree : ∀ n ∈ Finset.Icc 1 p, widthDegree (coeff n f) = 0)
    (dim : ℕ → ℕ)
    (analysisVector : (Σ n : ℕ, Fin (dim n)) → E)
    (horth : Orthonormal ℝ analysisVector) (z : E)
    (hmatch : ∀ n ∈ Finset.Icc 1 p,
      thetaOddSourceSq coeff data f n =
        sourceNormSq (hilbertSourceCoordinates dim analysisVector z n)) :
    toothResolvedWeightedNormSq M
          (primeToothNormWeight
            (eichlerCuspidalSpectralFloors S M kappa hkappa hlower))
          (thetaCoefficientCarrier M coeff f) +
        toothResolvedPrimeEnergy S M (thetaCoefficientCarrier M coeff f) ≤
      9 * ‖z‖ ^ 2 := by
  apply thetaCoefficientCarrier_form_le_of_degreeZero_besselBound
    kappa hkappa hlower coeff data f hdegree (‖z‖ ^ 2)
  calc
    (∑ n ∈ Finset.Icc 1 p, thetaOddSourceSq coeff data f n) =
        pressureFamilySourceNormSq p dim
          (hilbertSourceCoordinates dim analysisVector z) := by
            unfold pressureFamilySourceNormSq
            apply Finset.sum_congr rfl
            intro n hn
            exact hmatch n hn
    _ ≤ ‖z‖ ^ 2 :=
      pressureFamilySourceNormSq_le_normSq_of_orthonormal
        p dim analysisVector horth z

/-- Direct-Bessel theta weld plus an operator norm bound.  With
`z = R_g h`, this has exactly the conclusion supplied by the second selected
FLT route after the arithmetic source identity is proved. -/
theorem thetaCoefficientCarrier_form_le_of_orthonormalOperatorBound
    {H p : ℕ} {S : InvolutedHeckeTower H p} {M : HeckeEichlerMetric S}
    {W : Type*} [AddCommMonoid W] [Module ℝ W]
    (kappa : ℕ → ℝ)
    (hkappa : ∀ n ∈ Finset.Icc 1 p, 0 ≤ kappa n)
    (hlower : ∀ n ∈ Finset.Icc 1 p, ∀ v : Fin H → ℝ,
      eichlerCuspidalSupport M v →
        kappa n * eichlerNormSq M v ≤
          vonMangoldtSqrtCoefficient n *
            waveLaplacianQuadratic S M v n)
    (coeff : ℕ → W →ₗ[ℝ] (Fin H → ℝ))
    (data : ∀ n, ThetaDegeneracyToothData S M n) (f : W)
    (hdegree : ∀ n ∈ Finset.Icc 1 p, widthDegree (coeff n f) = 0)
    (dim : ℕ → ℕ)
    (analysisVector : (Σ n : ℕ, Fin (dim n)) → E)
    (horth : Orthonormal ℝ analysisVector) (z h : E) (C : ℝ)
    (hmatch : ∀ n ∈ Finset.Icc 1 p,
      thetaOddSourceSq coeff data f n =
        sourceNormSq (hilbertSourceCoordinates dim analysisVector z n))
    (hop : ‖z‖ ≤ C * ‖h‖) :
    toothResolvedWeightedNormSq M
          (primeToothNormWeight
            (eichlerCuspidalSpectralFloors S M kappa hkappa hlower))
          (thetaCoefficientCarrier M coeff f) +
        toothResolvedPrimeEnergy S M (thetaCoefficientCarrier M coeff f) ≤
      9 * (C ^ 2 * ‖h‖ ^ 2) := by
  have hform := thetaCoefficientCarrier_form_le_of_orthonormalSource
    kappa hkappa hlower coeff data f hdegree dim analysisVector horth z hmatch
  have hzsq : ‖z‖ ^ 2 ≤ C ^ 2 * ‖h‖ ^ 2 := by
    calc
      ‖z‖ ^ 2 ≤ (C * ‖h‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg z) hop 2
      _ = C ^ 2 * ‖h‖ ^ 2 := by ring
  linarith

/-! ## Complex automorphic source without an informal realification -/

variable {EC : Type*} [NormedAddCommGroup EC] [InnerProductSpace ℂ EC]

/-- Exact normalization bridge from a raw square-integrable complex function
to its Hilbert-space representative.  This is the convention needed to turn
the set-integral output estimate in the selected FLT theorem into the norm
estimate consumed by the finite Bessel supplier. -/
theorem memLp_two_normSq_toLp_eq_integral_normSq
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℂ) (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [@norm_sq_eq_re_inner ℂ]
  rw [L2.inner_def]
  have hint : Integrable
      (fun x : X => ⟪(hf.toLp f) x, (hf.toLp f) x⟫_ℂ) μ :=
    L2.integrable_inner _ _
  rw [← integral_re hint]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, inner_self_eq_norm_sq_to_K]
  exact RCLike.re_ofReal_pow (K := ℂ) ‖f x‖ 2

/-- Finite-family form of the exact `L²` normalization bridge. -/
theorem sum_normSq_toLp_eq_sum_integral_normSq
    {ι X : Type*} [Fintype ι] [MeasurableSpace X] (μ : Measure X)
    (f : ι → X → ℂ) (hf : ∀ i, MemLp (f i) 2 μ) :
    (∑ i : ι, ‖(hf i).toLp (f i)‖ ^ 2) =
      ∑ i : ι, ∫ x, ‖f i x‖ ^ 2 ∂μ := by
  apply Finset.sum_congr rfl
  intro i hi
  exact memLp_two_normSq_toLp_eq_integral_normSq μ (f i) (hf i)

/-- Exact first-slot convention for complex `L²`: the Lean inner product with
the source in its first slot is the integral of analysis times conjugate
source.  At Petersson weight zero this is the defining Petersson integrand. -/
theorem inner_toLp_eq_integral_mul_conj
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (analysis source : X → ℂ)
    (hanalysis : MemLp analysis 2 μ) (hsource : MemLp source 2 μ) :
    ⟪hsource.toLp source, hanalysis.toLp analysis⟫_ℂ =
      ∫ x, analysis x * (starRingEnd ℂ) (source x) ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hanalysis.coeFn_toLp, hsource.coeFn_toLp] with x ha hs
  rw [ha, hs, RCLike.inner_apply]

/-- Complex finite Cauchy--Schwarz in the orientation delivered by the
Petersson right-convolution identity.  No orthogonality of the convolved
output vectors is required. -/
theorem sum_normSq_inner_le_normSq_mul_sum_normSq_complex
    {ι : Type*} (s : Finset ι) (analysisVector : ι → EC) (h : EC) :
    (∑ i ∈ s, ‖⟪h, analysisVector i⟫_ℂ‖ ^ 2) ≤
      ‖h‖ ^ 2 * ∑ i ∈ s, ‖analysisVector i‖ ^ 2 := by
  calc
    (∑ i ∈ s, ‖⟪h, analysisVector i⟫_ℂ‖ ^ 2) ≤
        ∑ i ∈ s, ‖h‖ ^ 2 * ‖analysisVector i‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      have hcs : ‖⟪h, analysisVector i⟫_ℂ‖ ≤
          ‖h‖ * ‖analysisVector i‖ :=
        norm_inner_le_norm (𝕜 := ℂ) h (analysisVector i)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hcs 2
      simpa only [mul_pow] using hsq
    _ = ‖h‖ ^ 2 * ∑ i ∈ s, ‖analysisVector i‖ ^ 2 := by
      rw [Finset.mul_sum]

/-- The real source square obtained from complex automorphic matrix
coefficients at one tooth. -/
def complexHilbertSourceSq (dim : ℕ → ℕ)
    (analysisVector : (Σ n : ℕ, Fin (dim n)) → EC) (z : EC)
    (n : ℕ) : ℝ :=
  ∑ i, ‖⟪analysisVector ⟨n, i⟩, z⟫_ℂ‖ ^ 2

/-- The squared-modulus source is unchanged when the Petersson coefficient is
presented in the first slot.  This is the exact convention bridge needed for
the right-convolution identity: Lean's inner product is linear in the second
slot, whereas that identity naturally exposes `P(R_g φ, Y)`. -/
theorem complexHilbertSourceSq_eq_firstSlot
    (dim : ℕ → ℕ)
    (analysisVector : (Σ n : ℕ, Fin (dim n)) → EC) (z : EC)
    (n : ℕ) :
    complexHilbertSourceSq dim analysisVector z n =
      ∑ i, ‖⟪z, analysisVector ⟨n, i⟩⟫_ℂ‖ ^ 2 := by
  unfold complexHilbertSourceSq
  apply Finset.sum_congr rfl
  intro i hi
  rw [norm_inner_symm]

/-- The canonical complex coordinate of the weighted odd-degeneracy source at
one edge.  The square-root normalization includes the complete
von-Mangoldt, `1/2`, and edge-width factors from `thetaOddSourceSq`. -/
def thetaOddEdgeCoordinate
    {H p : ℕ} {S : InvolutedHeckeTower H p} {M : HeckeEichlerMetric S}
    {W : Type*} [AddCommMonoid W] [Module ℝ W]
    (coeff : ℕ → W →ₗ[ℝ] (Fin H → ℝ))
    (data : ∀ n, ThetaDegeneracyToothData S M n) (f : W)
    (n : ℕ) (e : Fin (data n).edgeDim) : ℂ :=
  ((Real.sqrt
      (vonMangoldtSqrtCoefficient n * (1 / 2 : ℝ) *
        (data n).edgeWeight e) *
      oddDegeneracyLift (data n) (coeff n f) e : ℝ) : ℂ)

/-- Exact finite Parseval identity for the odd-degeneracy edge coordinates.
This removes the von-Mangoldt/width normalization from the automorphic
matching obligation: it follows only from positivity of the arithmetic and
edge weights and the definition of the weighted edge pairing. -/
theorem thetaOddSourceSq_eq_sum_norm_thetaOddEdgeCoordinate
    {H p : ℕ} {S : InvolutedHeckeTower H p} {M : HeckeEichlerMetric S}
    {W : Type*} [AddCommMonoid W] [Module ℝ W]
    (coeff : ℕ → W →ₗ[ℝ] (Fin H → ℝ))
    (data : ∀ n, ThetaDegeneracyToothData S M n) (f : W) (n : ℕ) :
    thetaOddSourceSq coeff data f n =
      ∑ e, ‖thetaOddEdgeCoordinate coeff data f n e‖ ^ 2 := by
  let y := oddDegeneracyLift (data n) (coeff n f)
  let a := vonMangoldtSqrtCoefficient n
  have ha : 0 ≤ a := vonMangoldtSqrtCoefficient_nonneg n
  unfold thetaOddSourceSq widthPair
  change a * ((1 / 2 : ℝ) * ∑ e, (data n).edgeWeight e * y e * y e) = _
  calc
    a * ((1 / 2 : ℝ) * ∑ e, (data n).edgeWeight e * y e * y e) =
        ∑ e, (a * (1 / 2 : ℝ) * (data n).edgeWeight e) * (y e) ^ 2 := by
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro e he
          ring
    _ = ∑ e, ‖thetaOddEdgeCoordinate coeff data f n e‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro e he
      have hc : 0 ≤ a * (1 / 2 : ℝ) * (data n).edgeWeight e := by
        exact mul_nonneg (mul_nonneg ha (by norm_num))
          (le_of_lt ((data n).edgeWeight_pos e))
      unfold thetaOddEdgeCoordinate
      change (a * (1 / 2 : ℝ) * (data n).edgeWeight e) * (y e) ^ 2 =
        ‖((Real.sqrt
          (a * (1 / 2 : ℝ) * (data n).edgeWeight e) * y e : ℝ) : ℂ)‖ ^ 2
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
        Real.sq_sqrt hc]

/-! ## Canonical source for every prime-power Hecke tooth -/

/-- Complexification of the canonical square-root source coordinate of the
actual weighted Hecke Laplacian. -/
def complexCanonicalToothSourceCoordinate
    {H p : ℕ} (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (u : ℕ → Fin H → ℝ) (n : ℕ) (i : Fin H) : ℂ :=
  ((canonicalToothSource S M n (u n) i : ℝ) : ℂ)

/-- The exact finite tooth/vertex index through one top level.  Using this
type avoids requiring an orthonormal extension at teeth outside the current
cutoff. -/
abbrev cutoffToothCoordinate (p H : ℕ) :=
  {n : ℕ // n ∈ Finset.Icc 1 p} × Fin H

/-- Exact squared-modulus factorization of every through-level
prime-power tooth.  Unlike the odd-degeneracy presentation, this statement
requires no separate degeneracy correspondence for composite `n`. -/
theorem weighted_energy_eq_sum_norm_complexCanonicalToothSource
    {H p : ℕ} (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (u : ℕ → Fin H → ℝ) {n : ℕ} (hn : n ∈ Finset.Icc 1 p) :
    vonMangoldtSqrtCoefficient n *
        waveLaplacianQuadratic S M (u n) n =
      ∑ i, ‖complexCanonicalToothSourceCoordinate S M u n i‖ ^ 2 := by
  have hsource := sum_sq_canonicalToothSource_eq_weighted_energy
    S M (u n) (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2
  calc
    vonMangoldtSqrtCoefficient n *
          waveLaplacianQuadratic S M (u n) n =
        ∑ i, (canonicalToothSource S M n (u n) i) ^ 2 := hsource.symm
    _ = ∑ i, ‖complexCanonicalToothSourceCoordinate S M u n i‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro i hi
      unfold complexCanonicalToothSourceCoordinate
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Complex Bessel summed over the dependent tooth/mode index.  Its conclusion
is real-valued and therefore matches the scalar type of `thetaOddSourceSq`. -/
theorem sum_complexHilbertSourceSq_le_normSq_of_orthonormal
    (p : ℕ) (dim : ℕ → ℕ)
    (analysisVector : (Σ n : ℕ, Fin (dim n)) → EC)
    (horth : Orthonormal ℂ analysisVector) (z : EC) :
    (∑ n ∈ Finset.Icc 1 p,
      complexHilbertSourceSq dim analysisVector z n) ≤ ‖z‖ ^ 2 := by
  calc
    (∑ n ∈ Finset.Icc 1 p,
        complexHilbertSourceSq dim analysisVector z n) =
      ∑ a ∈ toothCoordinateFinset p dim,
        ‖⟪analysisVector a, z⟫_ℂ‖ ^ 2 := by
          unfold complexHilbertSourceSq toothCoordinateFinset
          rw [Finset.sum_sigma]
    _ ≤ ‖z‖ ^ 2 := by
      exact horth.sum_inner_products_le
        (x := z) (s := toothCoordinateFinset p dim)

/-- Direct all-prime-power weld using the canonical square root of each actual
Hecke Laplacian.  The only source-realization premise is pointwise: each
canonical coordinate must be the corresponding first-slot ambient matrix
coefficient.  Prime-power degeneracy maps and a separate aggregate `hmatch`
are not hypotheses. -/
theorem toothResolved_form_le_of_complexOrthonormalCanonicalSource
    {H p : ℕ} {S : InvolutedHeckeTower H p} {M : HeckeEichlerMetric S}
    (floors : PrimeToothSpectralFloors S M)
    (u : ℕ → Fin H → ℝ)
    (hsupport : ∀ n ∈ Finset.Icc 1 p, floors.support n (u n))
    (analysisVector : (Σ _n : ℕ, Fin H) → EC)
    (horth : Orthonormal ℂ analysisVector) (z h : EC) (C : ℝ)
    (hcoeff : ∀ n ∈ Finset.Icc 1 p, ∀ i,
      ⟪z, analysisVector ⟨n, i⟩⟫_ℂ =
        complexCanonicalToothSourceCoordinate S M u n i)
    (hop : ‖z‖ ≤ C * ‖h‖) :
    toothResolvedWeightedNormSq M (primeToothNormWeight floors) u +
        toothResolvedPrimeEnergy S M u ≤
      9 * (C ^ 2 * ‖h‖ ^ 2) := by
  apply toothResolved_norm_add_energy_le_of_besselBound
    floors u hsupport
      (fun n => complexHilbertSourceSq (fun _ => H) analysisVector z n)
      (C ^ 2 * ‖h‖ ^ 2)
  · intro n hn
    apply le_of_eq
    calc
      vonMangoldtSqrtCoefficient n *
            waveLaplacianQuadratic S M (u n) n =
          ∑ i, ‖complexCanonicalToothSourceCoordinate S M u n i‖ ^ 2 :=
        weighted_energy_eq_sum_norm_complexCanonicalToothSource S M u hn
      _ = ∑ i, ‖⟪z, analysisVector ⟨n, i⟩⟫_ℂ‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hcoeff n hn i]
      _ = complexHilbertSourceSq (fun _ => H) analysisVector z n :=
        (complexHilbertSourceSq_eq_firstSlot
          (fun _ => H) analysisVector z n).symm
  · calc
      (∑ n ∈ Finset.Icc 1 p,
          complexHilbertSourceSq (fun _ => H) analysisVector z n) ≤
          ‖z‖ ^ 2 :=
        sum_complexHilbertSourceSq_le_normSq_of_orthonormal
          p (fun _ => H) analysisVector horth z
      _ ≤ C ^ 2 * ‖h‖ ^ 2 := by
        calc
          ‖z‖ ^ 2 ≤ (C * ‖h‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg z) hop 2
          _ = C ^ 2 * ‖h‖ ^ 2 := by ring

/-- Preferred finite-cutoff form of the canonical-source weld.  Its
orthonormal family is indexed only by the actual teeth `1 ≤ n ≤ p` and
their `H` vertex coordinates, exactly matching the quantifier shape of the
finite FLT Bessel theorem. -/
theorem toothResolved_form_le_of_cutoffComplexOrthonormalCanonicalSource
    {H p : ℕ} {S : InvolutedHeckeTower H p} {M : HeckeEichlerMetric S}
    (floors : PrimeToothSpectralFloors S M)
    (u : ℕ → Fin H → ℝ)
    (hsupport : ∀ n ∈ Finset.Icc 1 p, floors.support n (u n))
    (analysisVector : cutoffToothCoordinate p H → EC)
    (horth : Orthonormal ℂ analysisVector) (z h : EC) (C : ℝ)
    (hcoeff : ∀ a : cutoffToothCoordinate p H,
      ⟪z, analysisVector a⟫_ℂ =
        complexCanonicalToothSourceCoordinate S M u a.1.1 a.2)
    (hop : ‖z‖ ≤ C * ‖h‖) :
    toothResolvedWeightedNormSq M (primeToothNormWeight floors) u +
        toothResolvedPrimeEnergy S M u ≤
      9 * (C ^ 2 * ‖h‖ ^ 2) := by
  apply toothResolved_norm_add_energy_le_of_besselBound
    floors u hsupport
      (fun n => ∑ i,
        ‖complexCanonicalToothSourceCoordinate S M u n i‖ ^ 2)
      (C ^ 2 * ‖h‖ ^ 2)
  · intro n hn
    exact le_of_eq
      (weighted_energy_eq_sum_norm_complexCanonicalToothSource S M u hn)
  · calc
      (∑ n ∈ Finset.Icc 1 p, ∑ i,
          ‖complexCanonicalToothSourceCoordinate S M u n i‖ ^ 2) =
          ∑ n : {n : ℕ // n ∈ Finset.Icc 1 p}, ∑ i,
            ‖complexCanonicalToothSourceCoordinate S M u n.1 i‖ ^ 2 := by
        exact Finset.sum_subtype (Finset.Icc 1 p) (fun _ => Iff.rfl) _
      _ = ∑ a : cutoffToothCoordinate p H,
          ‖complexCanonicalToothSourceCoordinate S M u a.1.1 a.2‖ ^ 2 := by
        rw [Fintype.sum_prod_type]
      _ = ∑ a : cutoffToothCoordinate p H,
          ‖⟪analysisVector a, z⟫_ℂ‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [← hcoeff a, norm_inner_symm]
      _ ≤ ‖z‖ ^ 2 := by
        simpa using horth.sum_inner_products_le
          (x := z) (s := (Finset.univ : Finset (cutoffToothCoordinate p H)))
      _ ≤ C ^ 2 * ‖h‖ ^ 2 := by
        calc
          ‖z‖ ^ 2 ≤ (C * ‖h‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg z) hop 2
          _ = C ^ 2 * ‖h‖ ^ 2 := by ring

/-- Preferred FLT-output version of the canonical all-prime-power weld.
Here `analysisVector a` is intended to be the convolved cusp vector
`R_g e_a`.  The selected FLT theorem supplies the uniform `houtput` bound on
the sum of their norms; they need not themselves be orthogonal. -/
theorem toothResolved_form_le_of_cutoffComplexOutputBoundCanonicalSource
    {H p : ℕ} {S : InvolutedHeckeTower H p} {M : HeckeEichlerMetric S}
    (floors : PrimeToothSpectralFloors S M)
    (u : ℕ → Fin H → ℝ)
    (hsupport : ∀ n ∈ Finset.Icc 1 p, floors.support n (u n))
    (analysisVector : cutoffToothCoordinate p H → EC) (h : EC)
    (hcoeff : ∀ a : cutoffToothCoordinate p H,
      ⟪h, analysisVector a⟫_ℂ =
        complexCanonicalToothSourceCoordinate S M u a.1.1 a.2)
    (A : ℝ)
    (houtput :
      (∑ a : cutoffToothCoordinate p H, ‖analysisVector a‖ ^ 2) ≤ A) :
    toothResolvedWeightedNormSq M (primeToothNormWeight floors) u +
        toothResolvedPrimeEnergy S M u ≤
      9 * (‖h‖ ^ 2 * A) := by
  apply toothResolved_norm_add_energy_le_of_besselBound
    floors u hsupport
      (fun n => ∑ i,
        ‖complexCanonicalToothSourceCoordinate S M u n i‖ ^ 2)
      (‖h‖ ^ 2 * A)
  · intro n hn
    exact le_of_eq
      (weighted_energy_eq_sum_norm_complexCanonicalToothSource S M u hn)
  · calc
      (∑ n ∈ Finset.Icc 1 p, ∑ i,
          ‖complexCanonicalToothSourceCoordinate S M u n i‖ ^ 2) =
          ∑ n : {n : ℕ // n ∈ Finset.Icc 1 p}, ∑ i,
            ‖complexCanonicalToothSourceCoordinate S M u n.1 i‖ ^ 2 := by
        exact Finset.sum_subtype (Finset.Icc 1 p) (fun _ => Iff.rfl) _
      _ = ∑ a : cutoffToothCoordinate p H,
          ‖complexCanonicalToothSourceCoordinate S M u a.1.1 a.2‖ ^ 2 := by
        rw [Fintype.sum_prod_type]
      _ = ∑ a : cutoffToothCoordinate p H,
          ‖⟪h, analysisVector a⟫_ℂ‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [hcoeff a]
      _ ≤ ‖h‖ ^ 2 *
          ∑ a : cutoffToothCoordinate p H, ‖analysisVector a‖ ^ 2 := by
        simpa using sum_normSq_inner_le_normSq_mul_sum_normSq_complex
          (Finset.univ : Finset (cutoffToothCoordinate p H)) analysisVector h
      _ ≤ ‖h‖ ^ 2 * A :=
        mul_le_mul_of_nonneg_left houtput (sq_nonneg ‖h‖)

/-- Restricted-`L²` version of the preferred all-prime-power weld.  Taking
`μ` to be Haar measure restricted to a fundamental domain makes `houtput`
the literal finite sum of integrals delivered by the selected FLT theorem. -/
theorem toothResolved_form_le_of_cutoffComplexIntegralOutputBoundCanonicalSource
    {H p : ℕ} {S : InvolutedHeckeTower H p} {M : HeckeEichlerMetric S}
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (floors : PrimeToothSpectralFloors S M)
    (u : ℕ → Fin H → ℝ)
    (hsupport : ∀ n ∈ Finset.Icc 1 p, floors.support n (u n))
    (analysisFn : cutoffToothCoordinate p H → X → ℂ)
    (hmem : ∀ a, MemLp (analysisFn a) 2 μ)
    (h : X →₂[μ] ℂ)
    (hcoeff : ∀ a : cutoffToothCoordinate p H,
      ⟪h, (hmem a).toLp (analysisFn a)⟫_ℂ =
        complexCanonicalToothSourceCoordinate S M u a.1.1 a.2)
    (A : ℝ)
    (houtput :
      (∑ a : cutoffToothCoordinate p H,
        ∫ x, ‖analysisFn a x‖ ^ 2 ∂μ) ≤ A) :
    toothResolvedWeightedNormSq M (primeToothNormWeight floors) u +
        toothResolvedPrimeEnergy S M u ≤
      9 * (‖h‖ ^ 2 * A) := by
  apply toothResolved_form_le_of_cutoffComplexOutputBoundCanonicalSource
    floors u hsupport (fun a => (hmem a).toLp (analysisFn a)) h hcoeff A
  rw [sum_normSq_toLp_eq_sum_integral_normSq μ analysisFn hmem]
  exact houtput

/-- Fully integral presentation of the finite canonical-source weld.  The
coefficient hypothesis is now exactly an integral of the weight-zero
Petersson shape, while `houtput` is the finite family of output integrals.
Thus no informal identification between raw functions and `L²` vectors
remains in this finite reduction. -/
theorem toothResolved_form_le_of_cutoffComplexIntegralRealizationCanonicalSource
    {H p : ℕ} {S : InvolutedHeckeTower H p} {M : HeckeEichlerMetric S}
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (floors : PrimeToothSpectralFloors S M)
    (u : ℕ → Fin H → ℝ)
    (hsupport : ∀ n ∈ Finset.Icc 1 p, floors.support n (u n))
    (analysisFn : cutoffToothCoordinate p H → X → ℂ)
    (hmem : ∀ a, MemLp (analysisFn a) 2 μ)
    (sourceFn : X → ℂ) (hsource : MemLp sourceFn 2 μ)
    (hcoeff : ∀ a : cutoffToothCoordinate p H,
      (∫ x, analysisFn a x * (starRingEnd ℂ) (sourceFn x) ∂μ) =
        complexCanonicalToothSourceCoordinate S M u a.1.1 a.2)
    (A : ℝ)
    (houtput :
      (∑ a : cutoffToothCoordinate p H,
        ∫ x, ‖analysisFn a x‖ ^ 2 ∂μ) ≤ A) :
    toothResolvedWeightedNormSq M (primeToothNormWeight floors) u +
        toothResolvedPrimeEnergy S M u ≤
      9 * (‖hsource.toLp sourceFn‖ ^ 2 * A) := by
  apply toothResolved_form_le_of_cutoffComplexIntegralOutputBoundCanonicalSource
    μ floors u hsupport analysisFn hmem (hsource.toLp sourceFn)
  · intro a
    rw [inner_toLp_eq_integral_mul_conj μ
      (analysisFn a) sourceFn (hmem a) hsource]
    exact hcoeff a
  · exact houtput

/-- Direct complex-automorphic weld to the real theta carrier.  With
`z = R_g h`, the operator estimate supplies `hop`; the only new arithmetic
statement is the equality `hmatch` between the real odd-degeneracy source
square and the squared moduli of the complex matrix coefficients. -/
theorem thetaCoefficientCarrier_form_le_of_complexOrthonormalOperatorBound
    {H p : ℕ} {S : InvolutedHeckeTower H p} {M : HeckeEichlerMetric S}
    {W : Type*} [AddCommMonoid W] [Module ℝ W]
    (kappa : ℕ → ℝ)
    (hkappa : ∀ n ∈ Finset.Icc 1 p, 0 ≤ kappa n)
    (hlower : ∀ n ∈ Finset.Icc 1 p, ∀ v : Fin H → ℝ,
      eichlerCuspidalSupport M v →
        kappa n * eichlerNormSq M v ≤
          vonMangoldtSqrtCoefficient n *
            waveLaplacianQuadratic S M v n)
    (coeff : ℕ → W →ₗ[ℝ] (Fin H → ℝ))
    (data : ∀ n, ThetaDegeneracyToothData S M n) (f : W)
    (hdegree : ∀ n ∈ Finset.Icc 1 p, widthDegree (coeff n f) = 0)
    (dim : ℕ → ℕ)
    (analysisVector : (Σ n : ℕ, Fin (dim n)) → EC)
    (horth : Orthonormal ℂ analysisVector) (z h : EC) (C : ℝ)
    (hmatch : ∀ n ∈ Finset.Icc 1 p,
      thetaOddSourceSq coeff data f n =
        complexHilbertSourceSq dim analysisVector z n)
    (hop : ‖z‖ ≤ C * ‖h‖) :
    toothResolvedWeightedNormSq M
          (primeToothNormWeight
            (eichlerCuspidalSpectralFloors S M kappa hkappa hlower))
          (thetaCoefficientCarrier M coeff f) +
        toothResolvedPrimeEnergy S M (thetaCoefficientCarrier M coeff f) ≤
      9 * (C ^ 2 * ‖h‖ ^ 2) := by
  apply thetaCoefficientCarrier_form_le_of_degreeZero_besselBound
    kappa hkappa hlower coeff data f hdegree (C ^ 2 * ‖h‖ ^ 2)
  calc
    (∑ n ∈ Finset.Icc 1 p, thetaOddSourceSq coeff data f n) =
        ∑ n ∈ Finset.Icc 1 p,
          complexHilbertSourceSq dim analysisVector z n := by
            apply Finset.sum_congr rfl
            intro n hn
            exact hmatch n hn
    _ ≤ ‖z‖ ^ 2 :=
      sum_complexHilbertSourceSq_le_normSq_of_orthonormal
        p dim analysisVector horth z
    _ ≤ C ^ 2 * ‖h‖ ^ 2 := by
      calc
        ‖z‖ ^ 2 ≤ (C * ‖h‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg z) hop 2
        _ = C ^ 2 * ‖h‖ ^ 2 := by ring

/-- First-slot Petersson version of the complex automorphic weld.  It has the
same conclusion as
`thetaCoefficientCarrier_form_le_of_complexOrthonormalOperatorBound`, but its
matching hypothesis is written in the orientation delivered by the exact
right-convolution/Fubini theorem.  No conjugation convention is left for the
arithmetic application to discharge. -/
theorem thetaCoefficientCarrier_form_le_of_complexOrthonormalOperatorBound_firstSlot
    {H p : ℕ} {S : InvolutedHeckeTower H p} {M : HeckeEichlerMetric S}
    {W : Type*} [AddCommMonoid W] [Module ℝ W]
    (kappa : ℕ → ℝ)
    (hkappa : ∀ n ∈ Finset.Icc 1 p, 0 ≤ kappa n)
    (hlower : ∀ n ∈ Finset.Icc 1 p, ∀ v : Fin H → ℝ,
      eichlerCuspidalSupport M v →
        kappa n * eichlerNormSq M v ≤
          vonMangoldtSqrtCoefficient n *
            waveLaplacianQuadratic S M v n)
    (coeff : ℕ → W →ₗ[ℝ] (Fin H → ℝ))
    (data : ∀ n, ThetaDegeneracyToothData S M n) (f : W)
    (hdegree : ∀ n ∈ Finset.Icc 1 p, widthDegree (coeff n f) = 0)
    (dim : ℕ → ℕ)
    (analysisVector : (Σ n : ℕ, Fin (dim n)) → EC)
    (horth : Orthonormal ℂ analysisVector) (z h : EC) (C : ℝ)
    (hmatch : ∀ n ∈ Finset.Icc 1 p,
      thetaOddSourceSq coeff data f n =
        ∑ i, ‖⟪z, analysisVector ⟨n, i⟩⟫_ℂ‖ ^ 2)
    (hop : ‖z‖ ≤ C * ‖h‖) :
    toothResolvedWeightedNormSq M
          (primeToothNormWeight
            (eichlerCuspidalSpectralFloors S M kappa hkappa hlower))
          (thetaCoefficientCarrier M coeff f) +
        toothResolvedPrimeEnergy S M (thetaCoefficientCarrier M coeff f) ≤
      9 * (C ^ 2 * ‖h‖ ^ 2) := by
  apply thetaCoefficientCarrier_form_le_of_complexOrthonormalOperatorBound
    kappa hkappa hlower coeff data f hdegree dim analysisVector horth z h C
  · intro n hn
    calc
      thetaOddSourceSq coeff data f n =
          ∑ i, ‖⟪z, analysisVector ⟨n, i⟩⟫_ℂ‖ ^ 2 := hmatch n hn
      _ = complexHilbertSourceSq dim analysisVector z n :=
        (complexHilbertSourceSq_eq_firstSlot dim analysisVector z n).symm
  · exact hop

/-- Coordinate-level arithmetic-to-automorphic weld.  The finite source
normalization is now proved internally by
`thetaOddSourceSq_eq_sum_norm_thetaOddEdgeCoordinate`; the application only
has to realize each explicit normalized odd edge as the corresponding
first-slot Petersson/Hilbert coefficient. -/
theorem thetaCoefficientCarrier_form_le_of_complexOrthonormalEdgeRealization
    {H p : ℕ} {S : InvolutedHeckeTower H p} {M : HeckeEichlerMetric S}
    {W : Type*} [AddCommMonoid W] [Module ℝ W]
    (kappa : ℕ → ℝ)
    (hkappa : ∀ n ∈ Finset.Icc 1 p, 0 ≤ kappa n)
    (hlower : ∀ n ∈ Finset.Icc 1 p, ∀ v : Fin H → ℝ,
      eichlerCuspidalSupport M v →
        kappa n * eichlerNormSq M v ≤
          vonMangoldtSqrtCoefficient n *
            waveLaplacianQuadratic S M v n)
    (coeff : ℕ → W →ₗ[ℝ] (Fin H → ℝ))
    (data : ∀ n, ThetaDegeneracyToothData S M n) (f : W)
    (hdegree : ∀ n ∈ Finset.Icc 1 p, widthDegree (coeff n f) = 0)
    (analysisVector :
      (Σ n : ℕ, Fin (data n).edgeDim) → EC)
    (horth : Orthonormal ℂ analysisVector) (z h : EC) (C : ℝ)
    (hcoeff : ∀ n ∈ Finset.Icc 1 p, ∀ e,
      ⟪z, analysisVector ⟨n, e⟩⟫_ℂ =
        thetaOddEdgeCoordinate coeff data f n e)
    (hop : ‖z‖ ≤ C * ‖h‖) :
    toothResolvedWeightedNormSq M
          (primeToothNormWeight
            (eichlerCuspidalSpectralFloors S M kappa hkappa hlower))
          (thetaCoefficientCarrier M coeff f) +
        toothResolvedPrimeEnergy S M (thetaCoefficientCarrier M coeff f) ≤
      9 * (C ^ 2 * ‖h‖ ^ 2) := by
  apply thetaCoefficientCarrier_form_le_of_complexOrthonormalOperatorBound_firstSlot
    kappa hkappa hlower coeff data f hdegree
      (fun n => (data n).edgeDim) analysisVector horth z h C
  · intro n hn
    calc
      thetaOddSourceSq coeff data f n =
          ∑ e, ‖thetaOddEdgeCoordinate coeff data f n e‖ ^ 2 :=
        thetaOddSourceSq_eq_sum_norm_thetaOddEdgeCoordinate coeff data f n
      _ = ∑ e, ‖⟪z, analysisVector ⟨n, e⟩⟫_ℂ‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro e he
        rw [hcoeff n hn e]
  · exact hop

#print axioms sum_sq_inner_le_normSq_mul_sum_normSq
#print axioms pressureFamilySourceNormSq_hilbertSourceCoordinates
#print axioms pressureFamilySourceNormSq_le_of_outputBound
#print axioms sum_sq_inner_le_normSq_of_orthonormal
#print axioms pressureFamilySourceNormSq_le_normSq_of_orthonormal
#print axioms pressureFamilyForm_le_nine_normSq_of_orthonormal
#print axioms pressureFamilyForm_le_of_orthonormal_operatorBound
#print axioms pressureFamilyForm_le_nine_mul_normSq_mul_outputBound
#print axioms pressureFamilyForm_uniform_of_outputBound
#print axioms pressureFamilyForm_uniform_varying_of_outputBound
#print axioms pressureFamilyForm_uniform_varying_of_orthonormalOperatorBound
#print axioms thetaCoefficientCarrier_form_le_of_hilbertOutputBound
#print axioms thetaCoefficientCarrier_form_le_of_orthonormalSource
#print axioms thetaCoefficientCarrier_form_le_of_orthonormalOperatorBound
#print axioms memLp_two_normSq_toLp_eq_integral_normSq
#print axioms sum_normSq_toLp_eq_sum_integral_normSq
#print axioms inner_toLp_eq_integral_mul_conj
#print axioms sum_normSq_inner_le_normSq_mul_sum_normSq_complex
#print axioms complexHilbertSourceSq_eq_firstSlot
#print axioms thetaOddSourceSq_eq_sum_norm_thetaOddEdgeCoordinate
#print axioms weighted_energy_eq_sum_norm_complexCanonicalToothSource
#print axioms sum_complexHilbertSourceSq_le_normSq_of_orthonormal
#print axioms toothResolved_form_le_of_complexOrthonormalCanonicalSource
#print axioms toothResolved_form_le_of_cutoffComplexOrthonormalCanonicalSource
#print axioms toothResolved_form_le_of_cutoffComplexOutputBoundCanonicalSource
#print axioms toothResolved_form_le_of_cutoffComplexIntegralOutputBoundCanonicalSource
#print axioms toothResolved_form_le_of_cutoffComplexIntegralRealizationCanonicalSource
#print axioms thetaCoefficientCarrier_form_le_of_complexOrthonormalOperatorBound
#print axioms thetaCoefficientCarrier_form_le_of_complexOrthonormalOperatorBound_firstSlot
#print axioms thetaCoefficientCarrier_form_le_of_complexOrthonormalEdgeRealization

end

end RHClose.PressureBesselSupplier
