import RHClose.BrandtCovarianceProjector
import RHClose.BrandtVPhotonSplit

/-!
# Cusp-matrix columns as centered Brandt vertex profiles

Given a real matrix `C` annihilating a nonzero-coordinate photon `u`, put
`Y_i(j) = C_{j i}/u_i`.  For each fixed `j`, the scalar profile on class
vertices `i` has zero mean under the weights `u_i²`; its covariance
quadratic is the photon mass times the squared Euclidean norm of row `j`.

The actual cusp V matrices satisfy the photon-annihilation premise.  This
is a finite class-set re-expression of their trace Gram.  It does not show
that these vertex profiles sample the Pólya horizon density or reproduce
its variance.  The point-sampling obstruction remains in force.
-/

namespace RHClose.BrandtCuspColumnProfile

open Matrix RHClose.ProfileEdgeVariance
open RHClose.BrandtCovarianceProjector
open RHClose.BrandtVPhotonSplit RHClose.BrandtVPhoton
open RHClose.InvoluteQToP RHClose.BrandtVPacketSynthesis

noncomputable section

variable {H : ℕ}

/-- The `j`-th component of the profile attached to class vertex `i`. -/
def columnProfile (C : Matrix (Fin H) (Fin H) ℝ)
    (u : Fin H → ℝ) (j i : Fin H) : ℝ :=
  C j i / u i

/-- Photon annihilation makes every row-component profile mean-zero for the
same stationary weights `u_i²`. -/
theorem columnProfile_weightedMean_zero
    (C : Matrix (Fin H) (Fin H) ℝ) (u : Fin H → ℝ)
    (hu : ∀ i, u i ≠ 0) (hCu : C *ᵥ u = 0) (j : Fin H) :
    ∑ i, u i ^ 2 * columnProfile C u j i = 0 := by
  calc
    (∑ i, u i ^ 2 * columnProfile C u j i) =
        ∑ i, C j i * u i := by
          apply Finset.sum_congr rfl
          intro i _
          unfold columnProfile
          field_simp [hu i]
    _ = (C *ᵥ u) j := by simp [Matrix.mulVec, dotProduct]
    _ = 0 := by rw [hCu]; rfl

/-- Multiplying by the photon recovers the original matrix row exactly. -/
theorem pointwiseMul_columnProfile
    (C : Matrix (Fin H) (Fin H) ℝ) (u : Fin H → ℝ)
    (hu : ∀ i, u i ≠ 0) (j : Fin H) :
    pointwiseMul u (columnProfile C u j) = fun i => C j i := by
  funext i
  simp only [pointwiseMul, columnProfile]
  field_simp [hu i]

/-- The weighted class covariance of a column profile equals the photon
mass times the squared norm of the corresponding cusp-matrix row. -/
theorem columnProfile_covariance_eq_rowNorm
    (C : Matrix (Fin H) (Fin H) ℝ) (u : Fin H → ℝ)
    (hu : ∀ i, u i ≠ 0) (hCu : C *ᵥ u = 0) (j : Fin H) :
    (columnProfile C u j) ⬝ᵥ
        covarianceNumerator (fun i => u i ^ 2) *ᵥ
          (columnProfile C u j) =
      (u ⬝ᵥ u) * ∑ i, (C j i) ^ 2 := by
  have hmean := columnProfile_weightedMean_zero C u hu hCu j
  rw [covarianceNumerator_quadratic_eq_mass_mul_cuspNorm u
    (columnProfile C u j) hmean,
    pointwiseMul_columnProfile C u hu j]
  simp only [dotProduct, pow_two]

/-- Every coordinate of the actual normalized Brandt photon is nonzero on
a nonempty class-set carrier. -/
theorem unitPacketPhoton_coord_ne_zero
    {p : ℕ} {S : InvolutedHeckeTower H p}
    (M : HeckeEichlerMetric S) (hH : 0 < H) (i : Fin H) :
    unitPacketPhoton M i ≠ 0 := by
  have hmpos : 0 < packetPhoton M ⬝ᵥ packetPhoton M := by
    have h := (Matrix.dotProduct_self_star_pos_iff (v := packetPhoton M)).mpr
      (packetPhoton_ne_zero M hH)
    simpa using h
  have hscale : (1 / Real.sqrt (packetPhoton M ⬝ᵥ packetPhoton M)) ≠ 0 := by
    exact (one_div_ne_zero (Real.sqrt_ne_zero'.mpr hmpos))
  have hcoord : packetPhoton M i ≠ 0 := by
    intro hz
    have hs := packetPhoton_sq_eq_invWeight M i
    rw [hz] at hs
    norm_num at hs
    exact (ne_of_gt (M.weight_pos i)) hs.symm
  change (1 / Real.sqrt (packetPhoton M ⬝ᵥ packetPhoton M)) *
      packetPhoton M i ≠ 0
  exact mul_ne_zero hscale hcoord

/-- The canonical column profile of each actual photon-free V tooth has
zero Brandt weighted mean and the exact class-set covariance quadratic.
This is still not a Pólya horizon covariance statement. -/
theorem cuspPacketV_columnProfile_covariance
    {p q a : ℕ} (S : InvolutedHeckeTower H p)
    (M : HeckeEichlerMetric S) (hH : 0 < H)
    (hq : q.Prime) (ha : 1 ≤ a) (hlevel : q ^ a < p)
    (j : Fin H) :
    (columnProfile (cuspPacketV M q a) (unitPacketPhoton M) j) ⬝ᵥ
        covarianceNumerator (fun i => unitPacketPhoton M i ^ 2) *ᵥ
          (columnProfile (cuspPacketV M q a) (unitPacketPhoton M) j) =
      (unitPacketPhoton M ⬝ᵥ unitPacketPhoton M) *
        ∑ i, (cuspPacketV M q a j i) ^ 2 := by
  exact columnProfile_covariance_eq_rowNorm _ _
    (unitPacketPhoton_coord_ne_zero M hH)
    (cuspPacketV_photon_zero S M hH hq ha hlevel) j

/-- Summing all class-profile components gives the Frobenius/trace square
of a symmetric photon-free matrix.  The covariance here is on Brandt
vertices; it is not the separate horizon-shell covariance. -/
theorem sum_columnProfile_covariance_eq_mass_mul_trace
    (C : Matrix (Fin H) (Fin H) ℝ) (u : Fin H → ℝ)
    (hu : ∀ i, u i ≠ 0) (hCu : C *ᵥ u = 0) (hC : Cᵀ = C) :
    (∑ j, (columnProfile C u j) ⬝ᵥ
        covarianceNumerator (fun i => u i ^ 2) *ᵥ
          (columnProfile C u j)) =
      (u ⬝ᵥ u) * Matrix.trace (C * C) := by
  have hrows : (∑ j, ∑ i, (C j i) ^ 2) =
      ∑ ij : Fin H × Fin H, C ij.1 ij.2 * C ij.1 ij.2 := by
    rw [← Finset.univ_product_univ, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    ring
  calc
    (∑ j, (columnProfile C u j) ⬝ᵥ
        covarianceNumerator (fun i => u i ^ 2) *ᵥ
          (columnProfile C u j)) =
        ∑ j, (u ⬝ᵥ u) * ∑ i, (C j i) ^ 2 := by
          apply Finset.sum_congr rfl
          intro j _
          exact columnProfile_covariance_eq_rowNorm C u hu hCu j
    _ = (u ⬝ᵥ u) * (∑ j, ∑ i, (C j i) ^ 2) := by
          rw [Finset.mul_sum]
    _ = (u ⬝ᵥ u) * Matrix.trace (C * C) := by
          rw [hrows, trace_mul_eq_entryGram C C hC]

/-- The same trace/covariance identity on one actual cusp V tooth. -/
theorem cuspPacketV_sum_columnProfile_covariance
    {p q a : ℕ} (S : InvolutedHeckeTower H p)
    (M : HeckeEichlerMetric S) (hH : 0 < H)
    (hq : q.Prime) (ha : 1 ≤ a) (hlevel : q ^ a < p) :
    (∑ j, (columnProfile (cuspPacketV M q a) (unitPacketPhoton M) j) ⬝ᵥ
        covarianceNumerator (fun i => unitPacketPhoton M i ^ 2) *ᵥ
          (columnProfile (cuspPacketV M q a) (unitPacketPhoton M) j)) =
      (unitPacketPhoton M ⬝ᵥ unitPacketPhoton M) *
        Matrix.trace (cuspPacketV M q a * cuspPacketV M q a) := by
  exact sum_columnProfile_covariance_eq_mass_mul_trace _ _
    (unitPacketPhoton_coord_ne_zero M hH)
    (cuspPacketV_photon_zero S M hH hq ha hlevel)
    (cuspPacketV_transpose M q a)

end

end RHClose.BrandtCuspColumnProfile

#print axioms RHClose.BrandtCuspColumnProfile.columnProfile_weightedMean_zero
#print axioms RHClose.BrandtCuspColumnProfile.pointwiseMul_columnProfile
#print axioms RHClose.BrandtCuspColumnProfile.columnProfile_covariance_eq_rowNorm
#print axioms RHClose.BrandtCuspColumnProfile.unitPacketPhoton_coord_ne_zero
#print axioms RHClose.BrandtCuspColumnProfile.cuspPacketV_columnProfile_covariance
#print axioms RHClose.BrandtCuspColumnProfile.sum_columnProfile_covariance_eq_mass_mul_trace
#print axioms RHClose.BrandtCuspColumnProfile.cuspPacketV_sum_columnProfile_covariance
