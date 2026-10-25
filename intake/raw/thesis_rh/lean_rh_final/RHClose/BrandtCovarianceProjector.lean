import RHClose.MovingBrandtVariance
import RHClose.ProfileEdgeVariance

/-!
# Brandt photon complement as an exact weighted covariance matrix

The normalized Brandt photon is a real vector on the class-set coordinates.
For any such vector `u`, put `rho i = u i ^ 2` and `m = u ⬝ᵥ u`.
The rank-one projector `m⁻¹ u uᵀ`, conjugated by `diag u`, is exactly the
covariance numerator already formalized in `ProfileEdgeVariance`:

`covarianceNumerator rho = m • (diag u * (I - m⁻¹ u uᵀ) * diag u)`.

This identifies the finite quadratic *type* of the moving-prime Brandt
limit.  It does not identify Brandt vertices with horizon shell indices,
construct the all-level Ramanujan bound, or prove the Pólya variance limit.
-/

namespace RHClose.BrandtCovarianceProjector

open Matrix RHClose.ProfileEdgeVariance RHClose.BrandtVPhoton
open RHClose.BrandtVPacketSynthesis RHClose.InvoluteQToP
open RHClose.MovingBrandtVariance

noncomputable section

variable {H : ℕ}

def photonComplementCongruence (u : Fin H → ℝ) :
    Matrix (Fin H) (Fin H) ℝ :=
  Matrix.diagonal u *
    (1 - (1 / (u ⬝ᵥ u)) • Matrix.vecMulVec u u) *
      Matrix.diagonal u

/-- The class-set covariance numerator is the photon-complement quadratic
form after the diagonal change from probability to Euclidean coordinates. -/
theorem covarianceNumerator_sq_eq_photonComplement
    (u : Fin H → ℝ) (hm : u ⬝ᵥ u ≠ 0) :
    covarianceNumerator (fun i => u i ^ 2) =
      (u ⬝ᵥ u) • photonComplementCongruence u := by
  have hsum : (∑ i, u i ^ 2) = u ⬝ᵥ u := by
    simp only [dotProduct, pow_two]
  ext i j
  simp only [covarianceNumerator, photonComplementCongruence,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply,
    Matrix.vecMulVec_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.one_apply, smul_eq_mul]
  rw [hsum]
  by_cases hij : i = j
  · subst j
    simp only [ite_true]
    field_simp [hm]
  · simp only [if_neg hij]
    field_simp [hm]
    ring

/-- The same identity on the actual Eichler-normalized Brandt photon.  The
weights `rho i = (packetPhoton M i)^2` are reciprocal Eichler weights. -/
theorem packetPhoton_sq_eq_invWeight
    {p : ℕ} {S : InvolutedHeckeTower H p}
    (M : HeckeEichlerMetric S) (i : Fin H) :
    packetPhoton M i ^ 2 = 1 / M.weight i := by
  have hcoord : packetPhoton M i = 1 / Real.sqrt (M.weight i) := by
    simp [packetPhoton, RHClose.JacquetLanglandsAdelicLift.eichlerNormalization,
      Matrix.mulVec_diagonal]
  rw [hcoord]
  rw [one_div, inv_pow, Real.sq_sqrt (M.weight_pos i).le]
  simp [one_div]

/-- The generic projector identity instantiated on the actual Brandt
photon.  Nonemptiness/positivity of its norm is kept explicit. -/
theorem brandt_covariance_eq_photonComplement
    {p : ℕ} {S : InvolutedHeckeTower H p}
    (M : HeckeEichlerMetric S)
    (hphoton : packetPhoton M ⬝ᵥ packetPhoton M ≠ 0) :
    covarianceNumerator (fun i => packetPhoton M i ^ 2) =
      (packetPhoton M ⬝ᵥ packetPhoton M) •
        photonComplementCongruence (packetPhoton M) :=
  covarianceNumerator_sq_eq_photonComplement (packetPhoton M) hphoton

/-- On a profile centered for the photon weights `u_i²`, the covariance
numerator is exactly the photon mass times the squared norm of the profile
placed in Euclidean Brandt coordinates. -/
theorem covarianceNumerator_quadratic_eq_mass_mul_cuspNorm
    (u f : Fin H → ℝ)
    (hmean : ∑ i, u i ^ 2 * f i = 0) :
    f ⬝ᵥ covarianceNumerator (fun i => u i ^ 2) *ᵥ f =
      (u ⬝ᵥ u) *
        (pointwiseMul u f ⬝ᵥ pointwiseMul u f) := by
  have hsum : (∑ i, u i ^ 2) = u ⬝ᵥ u := by
    simp only [dotProduct, pow_two]
  have hnorm : pointwiseMul u f ⬝ᵥ pointwiseMul u f =
      ∑ i, u i ^ 2 * f i ^ 2 := by
    simp only [dotProduct, pointwiseMul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [covarianceNumerator_quadratic, hsum, hmean, zero_pow (by norm_num : 2 ≠ 0),
    sub_zero, hnorm]

/-- The actual Brandt cusp Poincaré estimate, expressed on the weighted
class-set covariance quadratic of the **same** vertex profile.  The premise
is the all-level Ramanujan bound on the normalized packet; no Pólya window
or horizon shell map is smuggled into this statement. -/
theorem eighth_brandtCovariance_le_mass_mul_dirichlet
    {p : ℕ} (S : InvolutedHeckeTower H p)
    (M : HeckeEichlerMetric S) (q : ℕ) (hq : 3 ≤ q)
    (f : Fin H → ℝ)
    (hmean : ∑ i, packetPhoton M i ^ 2 * f i = 0)
    (hRamanujan : ∀ w : Fin H → ℝ,
      packetPhoton M ⬝ᵥ w = 0 →
      |w ⬝ᵥ (packetV S M q 1 *ᵥ w)| ≤
        2 * Real.sqrt (q : ℝ) * (w ⬝ᵥ w)) :
    (1 / 8 : ℝ) *
        (f ⬝ᵥ covarianceNumerator
          (fun i => packetPhoton M i ^ 2) *ᵥ f) ≤
      (packetPhoton M ⬝ᵥ packetPhoton M) *
        goodPrimeDirichlet S M q (pointwiseMul (packetPhoton M) f) := by
  let u := packetPhoton M
  let v := pointwiseMul u f
  have hmeanVec : u ⬝ᵥ v = 0 := by
    change (∑ i, u i * (u i * f i)) = 0
    convert hmean using 1
    apply Finset.sum_congr rfl
    intro i _
    dsimp [u]
    ring
  have hm0 : 0 ≤ u ⬝ᵥ u := by
    simp only [dotProduct]
    exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (u i))
  have hgap := eighth_cuspNormSq_le_goodPrimeDirichlet
    S M q hq v hmeanVec hRamanujan
  calc
    (1 / 8 : ℝ) *
        (f ⬝ᵥ covarianceNumerator (fun i => u i ^ 2) *ᵥ f) =
      (u ⬝ᵥ u) * ((1 / 8 : ℝ) * (v ⬝ᵥ v)) := by
        rw [covarianceNumerator_quadratic_eq_mass_mul_cuspNorm u f hmean]
        ring
    _ ≤ (u ⬝ᵥ u) * goodPrimeDirichlet S M q v :=
      mul_le_mul_of_nonneg_left hgap hm0

end

end RHClose.BrandtCovarianceProjector

#print axioms RHClose.BrandtCovarianceProjector.covarianceNumerator_sq_eq_photonComplement
#print axioms RHClose.BrandtCovarianceProjector.packetPhoton_sq_eq_invWeight
#print axioms RHClose.BrandtCovarianceProjector.brandt_covariance_eq_photonComplement
#print axioms RHClose.BrandtCovarianceProjector.covarianceNumerator_quadratic_eq_mass_mul_cuspNorm
#print axioms RHClose.BrandtCovarianceProjector.eighth_brandtCovariance_le_mass_mul_dirichlet
