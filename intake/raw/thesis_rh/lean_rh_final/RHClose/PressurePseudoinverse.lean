import RHClose.PressureToothEstimate
import RiemannHypothesis.SpectralCalculus

/-!
# The finite diagonal pressure pseudoinverse

This module constructs the finite pressure solve in spectral coordinates.  For
nonnegative tooth eigenvalues `lambda i` and source coordinates `y i`, set

`v_i = y_i / sqrt (lambda_i)` when `lambda_i > 0`, and `v_i = 0` on the
kernel.  This is the coordinate form of the Moore--Penrose inverse square root
appearing after the polar decomposition of `D`, where `K = D^* D`.

The construction is linear in the source.  Its energy is exactly the squared
norm of the retained positive-mode projection, hence at most the full source
square.  If `kappa` is any lower bound on the positive eigenvalues, the golden
weight `16*kappa/q`, with `q >= 2`, gives the complete estimate

`weightedNorm + energy <= 9 * sourceNormSq`.

No uniform positive lower bound on `kappa` is used.  This file is the finite
spectral-coordinate construction; identifying an arithmetic edge source with
these coordinates and proving its all-level Bessel estimate and two limiting
identities remain separate.
-/

namespace RHClose.PressurePseudoinverse

noncomputable section

open scoped BigOperators
open RHClose.GoldenPrimeToothWeight
open RiemannHypothesis.SpectralBridge
open RiemannHypothesis.SpectralCalculus
open scoped InnerProductSpace

variable {d : ℕ}

/-- Moore--Penrose inverse-square-root coefficient: invert a positive mode and
annihilate every nonpositive mode.  In the intended application the spectrum
is nonnegative, so the second branch is precisely the kernel. -/
def pressureCoordinate (lambda y : Fin d → ℝ) (i : Fin d) : ℝ :=
  if 0 < lambda i then y i / Real.sqrt (lambda i) else 0

/-- The diagonal pressure solve is linear in its independently supplied source
coordinates. -/
def pressureSolve (lambda : Fin d → ℝ) :
    (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun y i := pressureCoordinate lambda y i
  map_add' y z := by
    funext i
    by_cases hi : 0 < lambda i
    · simp only [pressureCoordinate, hi, ↓reduceIte, Pi.add_apply]
      ring
    · simp [pressureCoordinate, hi]
  map_smul' c y := by
    funext i
    by_cases hi : 0 < lambda i
    · simp only [pressureCoordinate, hi, ↓reduceIte, Pi.smul_apply,
        RingHom.id_apply, smul_eq_mul]
      ring
    · simp [pressureCoordinate, hi]

@[simp]
theorem pressureSolve_apply (lambda y : Fin d → ℝ) (i : Fin d) :
    pressureSolve lambda y i = pressureCoordinate lambda y i :=
  rfl

/-- The squared norm of the pressure potential in spectral coordinates. -/
def pressureNormSq (lambda y : Fin d → ℝ) : ℝ :=
  ∑ i, (pressureSolve lambda y i) ^ 2

/-- The tooth energy of the pressure potential. -/
def pressureEnergySq (lambda y : Fin d → ℝ) : ℝ :=
  ∑ i, lambda i * (pressureSolve lambda y i) ^ 2

/-- Squared norm of the retained positive spectral projection of the source. -/
def retainedSourceSq (lambda y : Fin d → ℝ) : ℝ :=
  ∑ i, if 0 < lambda i then (y i) ^ 2 else 0

/-- Full squared source norm. -/
def sourceNormSq (y : Fin d → ℝ) : ℝ :=
  ∑ i, (y i) ^ 2

theorem pressureNormSq_nonneg (lambda y : Fin d → ℝ) :
    0 ≤ pressureNormSq lambda y := by
  unfold pressureNormSq
  exact Finset.sum_nonneg fun i hi => sq_nonneg _

/-- The pressure solve has no coordinate in a nonpositive spectral mode. -/
theorem pressureSolve_apply_eq_zero_of_nonpos
    (lambda y : Fin d → ℝ) (i : Fin d) (hi : lambda i ≤ 0) :
    pressureSolve lambda y i = 0 := by
  simp [pressureSolve_apply, pressureCoordinate, not_lt.mpr hi]

/-- On a positive mode, multiplying the solved coordinate by its eigenvalue
recovers exactly the source square. -/
theorem pressure_energy_coordinate_eq_source
    (lambda y : Fin d → ℝ) (i : Fin d) (hi : 0 < lambda i) :
    lambda i * (pressureSolve lambda y i) ^ 2 = (y i) ^ 2 := by
  rw [pressureSolve_apply]
  simp only [pressureCoordinate, if_pos hi]
  have hsqrt : Real.sqrt (lambda i) ≠ 0 := (Real.sqrt_pos.2 hi).ne'
  field_simp
  nlinarith [Real.sq_sqrt hi.le]

/-- Exact projection identity: pressure energy is the squared norm of the
positive-mode part of the independently supplied source. -/
theorem pressureEnergySq_eq_retainedSourceSq
    (lambda y : Fin d → ℝ) :
    pressureEnergySq lambda y = retainedSourceSq lambda y := by
  unfold pressureEnergySq retainedSourceSq
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hpos : 0 < lambda i
  · rw [if_pos hpos, pressure_energy_coordinate_eq_source lambda y i hpos]
  · rw [if_neg hpos]
    have hnonpos : lambda i ≤ 0 := not_lt.mp hpos
    rw [pressureSolve_apply_eq_zero_of_nonpos lambda y i hnonpos]
    ring

/-- Orthogonal-projection contraction in diagonal coordinates. -/
theorem pressureEnergySq_le_sourceNormSq
    (lambda y : Fin d → ℝ) :
    pressureEnergySq lambda y ≤ sourceNormSq y := by
  rw [pressureEnergySq_eq_retainedSourceSq]
  unfold retainedSourceSq sourceNormSq
  apply Finset.sum_le_sum
  intro i hi
  by_cases hpos : 0 < lambda i
  · rw [if_pos hpos]
  · rw [if_neg hpos]
    exact sq_nonneg _

/-- Any lower bound on the positive eigenvalues controls the pressure norm.
The bound may depend arbitrarily on the level and tooth. -/
theorem kappa_mul_pressureNormSq_le_pressureEnergySq
    (lambda y : Fin d → ℝ) (kappa : ℝ)
    (hfloor : ∀ i, 0 < lambda i → kappa ≤ lambda i) :
    kappa * pressureNormSq lambda y ≤ pressureEnergySq lambda y := by
  unfold pressureNormSq pressureEnergySq
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  by_cases hpos : 0 < lambda i
  · exact mul_le_mul_of_nonneg_right (hfloor i hpos) (sq_nonneg _)
  · have hnonpos : lambda i ≤ 0 := not_lt.mp hpos
    rw [pressureSolve_apply_eq_zero_of_nonpos lambda y i hnonpos]
    norm_num

/-- The complete finite pressure bound.  The spectral floor cancels against
the inverse solve, so no lower bound uniform in the level is required. -/
theorem pressureForm_le_nine_sourceNormSq
    (lambda y : Fin d → ℝ) (kappa q : ℝ)
    (hkappa : 0 ≤ kappa) (hq : 2 ≤ q)
    (hfloor : ∀ i, 0 < lambda i → kappa ≤ lambda i) :
    (16 * kappa / q) * pressureNormSq lambda y +
        pressureEnergySq lambda y ≤
      9 * sourceNormSq y := by
  have hqpos : 0 < q := lt_of_lt_of_le (by norm_num) hq
  have hratio : (2 : ℝ) / q ≤ 1 := (div_le_one hqpos).2 hq
  have hknonneg : 0 ≤ kappa * pressureNormSq lambda y :=
    mul_nonneg hkappa (pressureNormSq_nonneg lambda y)
  have hgap :
      (1 / 8 : ℝ) * ((16 * kappa / q) * pressureNormSq lambda y) ≤
        pressureEnergySq lambda y := by
    calc
      (1 / 8 : ℝ) * ((16 * kappa / q) * pressureNormSq lambda y) =
          ((2 : ℝ) / q) * (kappa * pressureNormSq lambda y) := by ring
      _ ≤ 1 * (kappa * pressureNormSq lambda y) :=
        mul_le_mul_of_nonneg_right hratio hknonneg
      _ = kappa * pressureNormSq lambda y := one_mul _
      _ ≤ pressureEnergySq lambda y :=
        kappa_mul_pressureNormSq_le_pressureEnergySq lambda y kappa hfloor
  have hsource := pressureEnergySq_le_sourceNormSq lambda y
  linarith

/-- Arithmetic specialization using the totalized least-prime tooth base. -/
theorem pressureForm_le_nine_sourceNormSq_at_tooth
    (lambda y : Fin d → ℝ) (kappa : ℝ) (n : ℕ)
    (hkappa : 0 ≤ kappa)
    (hfloor : ∀ i, 0 < lambda i → kappa ≤ lambda i) :
    (16 * kappa / (toothBasePrime n : ℝ)) * pressureNormSq lambda y +
        pressureEnergySq lambda y ≤
      9 * sourceNormSq y := by
  apply pressureForm_le_nine_sourceNormSq lambda y kappa
    (toothBasePrime n : ℝ) hkappa
  · exact_mod_cast toothBasePrime_two_le n
  · exact hfloor

/-! ## A varying family of arithmetic teeth -/

/-- Apply the diagonal pressure solve independently at every tooth.  This is a
linear map even when the spectral-coordinate dimension varies with the tooth. -/
def pressureFamilySolve (dim : ℕ → ℕ)
    (lambda : (n : ℕ) → Fin (dim n) → ℝ) :
    ((n : ℕ) → Fin (dim n) → ℝ) →ₗ[ℝ]
      ((n : ℕ) → Fin (dim n) → ℝ) where
  toFun y n := pressureSolve (lambda n) (y n)
  map_add' y z := by
    funext n i
    exact congrFun (map_add (pressureSolve (lambda n)) (y n) (z n)) i
  map_smul' c y := by
    funext n i
    exact congrFun (map_smul (pressureSolve (lambda n)) c (y n)) i

@[simp]
theorem pressureFamilySolve_apply (dim : ℕ → ℕ)
    (lambda y : (n : ℕ) → Fin (dim n) → ℝ) (n : ℕ) :
    pressureFamilySolve dim lambda y n = pressureSolve (lambda n) (y n) :=
  rfl

/-- Golden-weighted pressure norm summed over every tooth through `p`. -/
def pressureFamilyWeightedNormSq (p : ℕ) (dim : ℕ → ℕ)
    (lambda y : (n : ℕ) → Fin (dim n) → ℝ) (kappa : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 p,
    (16 * kappa n / (toothBasePrime n : ℝ)) *
      pressureNormSq (lambda n) (y n)

/-- Pressure energy summed over every tooth through `p`. -/
def pressureFamilyEnergySq (p : ℕ) (dim : ℕ → ℕ)
    (lambda y : (n : ℕ) → Fin (dim n) → ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 p, pressureEnergySq (lambda n) (y n)

/-- Independently supplied source square summed over every tooth through `p`. -/
def pressureFamilySourceNormSq (p : ℕ) (dim : ℕ → ℕ)
    (y : (n : ℕ) → Fin (dim n) → ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 p, sourceNormSq (y n)

/-- The complete varying-tooth pressure estimate.  Kernel removal, source
contraction and inverse-floor cancellation are all consequences, not premises. -/
theorem pressureFamilyForm_le_nine_sourceNormSq
    (p : ℕ) (dim : ℕ → ℕ)
    (lambda y : (n : ℕ) → Fin (dim n) → ℝ) (kappa : ℕ → ℝ)
    (hkappa : ∀ n ∈ Finset.Icc 1 p, 0 ≤ kappa n)
    (hfloor : ∀ n ∈ Finset.Icc 1 p, ∀ i,
      0 < lambda n i → kappa n ≤ lambda n i) :
    pressureFamilyWeightedNormSq p dim lambda y kappa +
        pressureFamilyEnergySq p dim lambda y ≤
      9 * pressureFamilySourceNormSq p dim y := by
  unfold pressureFamilyWeightedNormSq pressureFamilyEnergySq
    pressureFamilySourceNormSq
  rw [← Finset.sum_add_distrib]
  calc
    ∑ n ∈ Finset.Icc 1 p,
        ((16 * kappa n / (toothBasePrime n : ℝ)) *
            pressureNormSq (lambda n) (y n) +
          pressureEnergySq (lambda n) (y n)) ≤
        ∑ n ∈ Finset.Icc 1 p, 9 * sourceNormSq (y n) := by
          exact Finset.sum_le_sum fun n hn =>
            pressureForm_le_nine_sourceNormSq_at_tooth
              (lambda n) (y n) (kappa n) n (hkappa n hn)
                (hfloor n hn)
    _ = 9 * ∑ n ∈ Finset.Icc 1 p, sourceNormSq (y n) := by
      rw [Finset.mul_sum]

/-- A genuine source-side Bessel estimate now supplies the uniform full-form
bound without assuming any carrier coefficient estimate. -/
theorem pressureFamilyForm_le_of_sourceBesselBound
    (p : ℕ) (dim : ℕ → ℕ)
    (lambda y : (n : ℕ) → Fin (dim n) → ℝ) (kappa : ℕ → ℝ)
    (hkappa : ∀ n ∈ Finset.Icc 1 p, 0 ≤ kappa n)
    (hfloor : ∀ n ∈ Finset.Icc 1 p, ∀ i,
      0 < lambda n i → kappa n ≤ lambda n i)
    (bound : ℝ)
    (hbessel : pressureFamilySourceNormSq p dim y ≤ bound) :
    pressureFamilyWeightedNormSq p dim lambda y kappa +
        pressureFamilyEnergySq p dim lambda y ≤ 9 * bound := by
  have hform := pressureFamilyForm_le_nine_sourceNormSq
    p dim lambda y kappa hkappa hfloor
  linarith

/-! ## The solve on an actual symmetric finite operator -/

/-- The coordinate construction transported through the canonical
orthonormal eigenbasis of a symmetric finite operator. -/
def pressureSpectralSolve {T : Vec d →ₗ[ℝ] Vec d}
    (hT : T.IsSymmetric) (hd : Module.finrank ℝ (Vec d) = d) :
    Vec d →ₗ[ℝ] Vec d :=
  specOp hT hd (fun t => if 0 < t then 1 / Real.sqrt t else 0)

/-- The spectral solve acts by the diagonal pressure coordinates in the
operator's actual orthonormal eigenbasis. -/
theorem repr_pressureSpectralSolve {T : Vec d →ₗ[ℝ] Vec d}
    (hT : T.IsSymmetric) (hd : Module.finrank ℝ (Vec d) = d)
    (y : Vec d) (i : Fin d) :
    (hT.eigenvectorBasis hd).repr (pressureSpectralSolve hT hd y) i =
      pressureCoordinate (hT.eigenvalues hd)
        ((hT.eigenvectorBasis hd).repr y) i := by
  have hdiag : ∀ j,
      pressureSpectralSolve hT hd (hT.eigenvectorBasis hd j) =
        (if 0 < hT.eigenvalues hd j then
            1 / Real.sqrt (hT.eigenvalues hd j) else 0) •
          hT.eigenvectorBasis hd j :=
    specOp_apply_eigenvectorBasis hT hd _
  rw [coordDiag (hT.eigenvectorBasis hd)
    (fun j => if 0 < hT.eigenvalues hd j then
      1 / Real.sqrt (hT.eigenvalues hd j) else 0) hdiag y i]
  unfold pressureCoordinate
  by_cases hpos : 0 < hT.eigenvalues hd i
  · simp only [hpos, ↓reduceIte]
    ring
  · simp [hpos]

/-- The operator quadratic form of the spectral solve is exactly the
coordinate pressure energy. -/
theorem inner_pressureSpectralSolve_eq_pressureEnergySq
    {T : Vec d →ₗ[ℝ] Vec d}
    (hT : T.IsSymmetric) (hd : Module.finrank ℝ (Vec d) = d)
    (y : Vec d) :
    ⟪pressureSpectralSolve hT hd y,
        T (pressureSpectralSolve hT hd y)⟫_ℝ =
      pressureEnergySq (hT.eigenvalues hd)
        ((hT.eigenvectorBasis hd).repr y) := by
  rw [inner_apply_eq_sum_sq (hT.eigenvectorBasis hd)
    (hT.eigenvalues hd) (hT.apply_eigenvectorBasis hd)]
  unfold pressureEnergySq
  apply Finset.sum_congr rfl
  intro i hi
  rw [repr_pressureSpectralSolve, pressureSolve_apply]

/-- The Hilbert norm of the spectral solve is exactly the coordinate pressure
norm. -/
theorem normSq_pressureSpectralSolve_eq_pressureNormSq
    {T : Vec d →ₗ[ℝ] Vec d}
    (hT : T.IsSymmetric) (hd : Module.finrank ℝ (Vec d) = d)
    (y : Vec d) :
    ‖pressureSpectralSolve hT hd y‖ ^ 2 =
      pressureNormSq (hT.eigenvalues hd)
        ((hT.eigenvectorBasis hd).repr y) := by
  rw [norm_sq_eq_sum_sq (hT.eigenvectorBasis hd)]
  unfold pressureNormSq
  apply Finset.sum_congr rfl
  intro i hi
  rw [repr_pressureSpectralSolve, pressureSolve_apply]

/-- The actual symmetric-operator pressure energy is contracted by the norm
of the independently supplied source vector. -/
theorem inner_pressureSpectralSolve_le_sourceNormSq
    {T : Vec d →ₗ[ℝ] Vec d}
    (hT : T.IsSymmetric) (hd : Module.finrank ℝ (Vec d) = d)
    (y : Vec d) :
    ⟪pressureSpectralSolve hT hd y,
        T (pressureSpectralSolve hT hd y)⟫_ℝ ≤ ‖y‖ ^ 2 := by
  rw [inner_pressureSpectralSolve_eq_pressureEnergySq]
  calc
    pressureEnergySq (hT.eigenvalues hd)
        ((hT.eigenvectorBasis hd).repr y) ≤
      sourceNormSq ((hT.eigenvectorBasis hd).repr y) :=
        pressureEnergySq_le_sourceNormSq _ _
    _ = ‖y‖ ^ 2 := by
      symm
      exact norm_sq_eq_sum_sq (hT.eigenvectorBasis hd) y

/-- Operator-level inverse-gap cancellation.  This is the finite pressure
estimate on the actual symmetric tooth operator. -/
theorem pressureSpectralForm_le_nine_sourceNormSq
    {T : Vec d →ₗ[ℝ] Vec d}
    (hT : T.IsSymmetric) (hd : Module.finrank ℝ (Vec d) = d)
    (y : Vec d) (kappa q : ℝ)
    (hkappa : 0 ≤ kappa) (hq : 2 ≤ q)
    (hfloor : ∀ i, 0 < hT.eigenvalues hd i →
      kappa ≤ hT.eigenvalues hd i) :
    (16 * kappa / q) * ‖pressureSpectralSolve hT hd y‖ ^ 2 +
        ⟪pressureSpectralSolve hT hd y,
          T (pressureSpectralSolve hT hd y)⟫_ℝ ≤
      9 * ‖y‖ ^ 2 := by
  rw [normSq_pressureSpectralSolve_eq_pressureNormSq,
    inner_pressureSpectralSolve_eq_pressureEnergySq,
    norm_sq_eq_sum_sq (hT.eigenvectorBasis hd)]
  exact pressureForm_le_nine_sourceNormSq
    (hT.eigenvalues hd) ((hT.eigenvectorBasis hd).repr y)
      kappa q hkappa hq hfloor

#print axioms pressureSolve_apply
#print axioms pressureSolve_apply_eq_zero_of_nonpos
#print axioms pressure_energy_coordinate_eq_source
#print axioms pressureEnergySq_eq_retainedSourceSq
#print axioms pressureEnergySq_le_sourceNormSq
#print axioms kappa_mul_pressureNormSq_le_pressureEnergySq
#print axioms pressureForm_le_nine_sourceNormSq
#print axioms pressureForm_le_nine_sourceNormSq_at_tooth
#print axioms pressureFamilySolve_apply
#print axioms pressureFamilyForm_le_nine_sourceNormSq
#print axioms pressureFamilyForm_le_of_sourceBesselBound
#print axioms repr_pressureSpectralSolve
#print axioms inner_pressureSpectralSolve_eq_pressureEnergySq
#print axioms normSq_pressureSpectralSolve_eq_pressureNormSq
#print axioms inner_pressureSpectralSolve_le_sourceNormSq
#print axioms pressureSpectralForm_le_nine_sourceNormSq

end

end RHClose.PressurePseudoinverse
