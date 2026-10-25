import SpherePacking.Dim8.E8.Basic

/-!
# The finite Elser--Sloane golden fold

This formalizes the explicit projection matrix checked in the saved
`27_elser_sloane_fold_sieve.sage` receipt.  It is a metric statement about
the E8 ambient space, not yet a theorem that the 240 roots form two shells or
that the fold intertwines the Brandt--Hecke tower.
-/

namespace RHClose.E8ElserSloaneFold

open Matrix

noncomputable section

/-- The real golden root and its Galois conjugate. -/
def phi : ℝ := (1 + Real.sqrt 5) / 2
def psi : ℝ := (1 - Real.sqrt 5) / 2

theorem phi_spec : phi ^ 2 = phi + 1 := by
  unfold phi
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

theorem psi_spec : psi ^ 2 = psi + 1 := by
  unfold psi
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

theorem phi_add_psi : phi + psi = 1 := by
  unfold phi psi
  ring

theorem phi_mul_psi : phi * psi = -1 := by
  unfold phi psi
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

/-- The receipt's `4×8` fold, written with `g-1 = 1/g` at a golden root. -/
def foldMatrix (g : ℝ) : Matrix (Fin 4) (Fin 8) ℝ :=
  !![1, g, 0, -1, g, 0, 0, 0;
     g, 0, 1, g, 0, -1, 0, 0;
     0, 1, g, 0, -1, g, 0, 0;
     0, 0, 0, 0, 0, 0, g ^ 2, g - 1]

theorem foldMatrix_conformal (g : ℝ) (hg : g ^ 2 = g + 1) :
    foldMatrix g * (foldMatrix g)ᵀ =
      (4 + 2 * g) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  have hg3 : g ^ 3 = 2 * g + 1 := by nlinarith [hg]
  have hg4 : g ^ 4 = 3 * g + 2 := by nlinarith [hg, hg3]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [foldMatrix, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.transpose_apply, smul_eq_mul] <;>
    nlinarith [hg, hg3, hg4]

/-- The two golden-conjugate four-planes are orthogonal. Stacking them is
the typed route to an eight-dimensional decomposition, rather than applying
a `4×8` map to itself (which is not type-correct). -/
theorem foldMatrix_mixed_zero (g h : ℝ)
    (hadd : g + h = 1) (hmul : g * h = -1) :
    foldMatrix g * (foldMatrix h)ᵀ =
      (0 : Matrix (Fin 4) (Fin 4) ℝ) := by
  have hmul2 : g ^ 2 * h ^ 2 = 1 := by
    calc
      g ^ 2 * h ^ 2 = (g * h) ^ 2 := by ring
      _ = 1 := by rw [hmul]; norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [foldMatrix, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.transpose_apply] <;>
    nlinarith [hadd, hmul, hmul2]

theorem phi_psi_mixed_zero :
    foldMatrix phi * (foldMatrix psi)ᵀ =
      (0 : Matrix (Fin 4) (Fin 4) ℝ) :=
  foldMatrix_mixed_zero phi psi phi_add_psi phi_mul_psi

/-- Projection onto the four-dimensional golden fold plane. -/
def foldProjection (g : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  (1 / (4 + 2 * g)) • ((foldMatrix g)ᵀ * foldMatrix g)

theorem foldProjection_idempotent (g : ℝ)
    (hg : g ^ 2 = g + 1) :
    foldProjection g * foldProjection g = foldProjection g := by
  let R := foldMatrix g
  let c : ℝ := 4 + 2 * g
  have hR : R * Rᵀ = c • (1 : Matrix (Fin 4) (Fin 4) ℝ) :=
    foldMatrix_conformal g hg
  have hcore : (Rᵀ * R) * (Rᵀ * R) = c • (Rᵀ * R) := by
    calc
      _ = Rᵀ * (R * Rᵀ) * R := by simp only [Matrix.mul_assoc]
      _ = Rᵀ * (c • (1 : Matrix (Fin 4) (Fin 4) ℝ)) * R := by rw [hR]
      _ = c • (Rᵀ * R) := by simp [Matrix.mul_smul, Matrix.smul_mul]
  change ((1 / c) • (Rᵀ * R)) * ((1 / c) • (Rᵀ * R)) =
    (1 / c) • (Rᵀ * R)
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hcore, smul_smul]
  congr 1
  field_simp

/-- The second fold as a reflection: +1 on the golden plane and -1 on its
orthogonal complement. Unlike the rectangular fold itself, this is a typed
endomorphism of the original eight-dimensional space. -/
def foldInvolution (g : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  2 • foldProjection g - 1

theorem foldInvolution_sq (g : ℝ)
    (hg : g ^ 2 = g + 1) :
    foldInvolution g * foldInvolution g = 1 := by
  let P := foldProjection g
  have hP : P * P = P := foldProjection_idempotent g hg
  change (2 • P - 1) * (2 • P - 1) = 1
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  rw [hP]
  module

theorem foldProjection_transpose (g : ℝ) :
    (foldProjection g)ᵀ = foldProjection g := by
  simp [foldProjection, Matrix.transpose_smul, Matrix.transpose_mul]

theorem foldInvolution_transpose (g : ℝ) :
    (foldInvolution g)ᵀ = foldInvolution g := by
  unfold foldInvolution
  rw [Matrix.transpose_sub, Matrix.transpose_smul,
    foldProjection_transpose]
  simp

theorem foldInvolution_orthogonal (g : ℝ)
    (hg : g ^ 2 = g + 1) :
    (foldInvolution g)ᵀ * foldInvolution g = 1 := by
  rw [foldInvolution_transpose, foldInvolution_sq g hg]

theorem phi_foldInvolution_sq : foldInvolution phi * foldInvolution phi = 1 := by
  exact foldInvolution_sq phi phi_spec

theorem foldMatrix_mul_foldProjection (g : ℝ)
    (hg : g ^ 2 = g + 1) (hc : 4 + 2 * g ≠ 0) :
    foldMatrix g * foldProjection g = foldMatrix g := by
  let R := foldMatrix g
  let c : ℝ := 4 + 2 * g
  have hR : R * Rᵀ = c • (1 : Matrix (Fin 4) (Fin 4) ℝ) :=
    foldMatrix_conformal g hg
  change R * ((1 / c) • (Rᵀ * R)) = R
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, hR,
    Matrix.smul_mul, Matrix.one_mul, smul_smul]
  have hscalar : (1 / c) * c = 1 := by
    have hc' : c ≠ 0 := hc
    simp [hc']
  rw [hscalar, one_smul]

theorem foldMatrix_mul_foldProjection_zero (g h : ℝ)
    (hadd : g + h = 1) (hmul : g * h = -1) :
    foldMatrix h * foldProjection g = 0 := by
  have hmix : foldMatrix h * (foldMatrix g)ᵀ = 0 := by
    have h := foldMatrix_mixed_zero g h hadd hmul
    have ht := congrArg Matrix.transpose h
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_zero] using ht
  unfold foldProjection
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, hmix, Matrix.zero_mul, smul_zero]

/-- The repeated golden fold is +1 on the first four-plane. -/
theorem phi_foldInvolution_plus :
    foldMatrix phi * foldInvolution phi = foldMatrix phi := by
  have hc : 4 + 2 * phi ≠ 0 := by
    have hs : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg _
    unfold phi
    nlinarith
  unfold foldInvolution
  rw [Matrix.mul_sub, Matrix.mul_smul,
    foldMatrix_mul_foldProjection phi phi_spec hc, Matrix.mul_one]
  module

/-- The same involution is -1 on the golden-conjugate four-plane. -/
theorem psi_foldInvolution_minus :
    foldMatrix psi * foldInvolution phi = -foldMatrix psi := by
  unfold foldInvolution
  rw [Matrix.mul_sub, Matrix.mul_smul,
    foldMatrix_mul_foldProjection_zero phi psi phi_add_psi phi_mul_psi,
    Matrix.mul_one, smul_zero]
  module

theorem phi_fold_conformal :
    foldMatrix phi * (foldMatrix phi)ᵀ =
      (5 + Real.sqrt 5) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  rw [foldMatrix_conformal phi phi_spec]
  congr 1
  unfold phi
  ring

theorem psi_fold_conformal :
    foldMatrix psi * (foldMatrix psi)ᵀ =
      (5 - Real.sqrt 5) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  rw [foldMatrix_conformal psi psi_spec]
  congr 1
  unfold psi
  ring

end

end RHClose.E8ElserSloaneFold

#print axioms RHClose.E8ElserSloaneFold.phi_fold_conformal
#print axioms RHClose.E8ElserSloaneFold.psi_fold_conformal
#print axioms RHClose.E8ElserSloaneFold.phi_psi_mixed_zero
#print axioms RHClose.E8ElserSloaneFold.phi_foldInvolution_sq
#print axioms RHClose.E8ElserSloaneFold.foldInvolution_orthogonal
#print axioms RHClose.E8ElserSloaneFold.phi_foldInvolution_plus
#print axioms RHClose.E8ElserSloaneFold.psi_foldInvolution_minus
