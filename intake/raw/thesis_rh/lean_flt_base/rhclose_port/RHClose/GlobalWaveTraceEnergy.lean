import RHClose.InvoluteQToP

/-!
# GlobalWaveTraceEnergy — the positive energy behind the complete Hecke trace wave

The receipt-336 trace decomposition and the receipt-343 positive Hecke
Laplacians previously lived side by side.  This file joins them without a
window-dependent inverse problem.

For the reciprocal Eichler metric, the vectors `sqrt(weight i) * e_i` are the
canonical orthonormal coordinate basis.  Summing one tooth's Laplacian energy
over that basis gives exactly

`H * wavePhotonEigenvalue p n - waveTrace S n`.

Consequently the full prime-power trace deficit is a sum of nonnegative
Dirichlet energies.  On the moving prime wave, the already-defined
photon/golden/complementary-cusp trace split rewrites that same positive
quantity sector by sector.  These are finite identities at every level; they
do not assert the cross-level Pólya transport limit.
-/

namespace RHClose.GlobalWaveTraceEnergy

noncomputable section

open Matrix
open scoped BigOperators
open RHClose.InvoluteQToP

variable {H p : ℕ}

/-- The coordinate basis normalized for `eichlerNormSq`, whose diagonal metric
entry is `1 / weight i`. -/
def eichlerCoordinate {S : InvolutedHeckeTower H p}
    (M : HeckeEichlerMetric S) (i : Fin H) : Fin H → ℝ :=
  fun j => if j = i then Real.sqrt (M.weight i) else 0

theorem eichlerCoordinate_sq_div_weight {S : InvolutedHeckeTower H p}
    (M : HeckeEichlerMetric S) (i : Fin H) :
    (eichlerCoordinate M i i) ^ 2 / M.weight i = 1 := by
  rw [eichlerCoordinate]
  simp only [ite_true]
  rw [Real.sq_sqrt (M.weight_pos i).le]
  exact div_self (M.weight_pos i).ne'

/-- One normalized coordinate sees the diagonal entry of the Hecke operator. -/
theorem waveLaplacianQuadratic_eichlerCoordinate
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (i : Fin H) (n : ℕ) :
    waveLaplacianQuadratic S M (eichlerCoordinate M i) n =
      wavePhotonEigenvalue p n -
        (((S.toHeckeTower.T n i i : ℤ) : ℝ)) := by
  classical
  unfold waveLaplacianQuadratic
  have hnorm :
      (∑ x, (eichlerCoordinate M i x) ^ 2 / M.weight x) = 1 := by
    rw [Finset.sum_eq_single i]
    · exact eichlerCoordinate_sq_div_weight M i
    · intro j _ hji
      simp [eichlerCoordinate, hji]
    · simp
  have hadj :
      (∑ x, ∑ y,
        (((S.toHeckeTower.T n x y : ℤ) : ℝ)) *
            (eichlerCoordinate M i x * eichlerCoordinate M i y) /
          M.weight x) = (((S.toHeckeTower.T n i i : ℤ) : ℝ)) := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]
      · simp [eichlerCoordinate, Real.mul_self_sqrt (M.weight_pos i).le,
          (M.weight_pos i).ne']
      · intro j _ hji
        simp [eichlerCoordinate, hji]
      · simp
    · intro j _ hji
      simp [eichlerCoordinate, hji]
    · simp
  rw [hnorm, hadj]
  ring

/-- The trace deficit is exactly the sum of one-tooth positive energies over
the reciprocal-Eichler orthonormal coordinate basis. -/
theorem sum_waveLaplacianQuadratic_eichlerCoordinate
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S) (n : ℕ) :
    (∑ i, waveLaplacianQuadratic S M (eichlerCoordinate M i) n) =
      (H : ℝ) * wavePhotonEigenvalue p n - waveTrace S n := by
  simp_rw [waveLaplacianQuadratic_eichlerCoordinate]
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold waveTrace Matrix.trace
  norm_num

/-- Every through-level trace deficit is nonnegative.  This is the trace-wave
form of the Ward/Eichler Dirac-square positivity and uses no Deligne bound. -/
theorem waveTrace_le_height_mul_photon
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    {n : ℕ} (hn : 0 < n) (hnp : n ≤ p) :
    waveTrace S n ≤ (H : ℝ) * wavePhotonEigenvalue p n := by
  rw [← sub_nonneg]
  rw [← sum_waveLaplacianQuadratic_eichlerCoordinate S M n]
  exact Finset.sum_nonneg fun i _ =>
    waveLaplacianQuadratic_nonneg_through_level S M
      (eichlerCoordinate M i) hn hnp

/-- The literal all-`Q^e ≤ P` carrier, summed over a reciprocal-Eichler
orthonormal basis, is the von-Mangoldt-weighted deficit of the complete Hecke
trace from its photon trace. -/
theorem sum_primePowerWaveEnergy_eichlerCoordinate
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S) :
    (∑ i, primePowerWaveEnergy S M (eichlerCoordinate M i)) =
      ∑ n ∈ Finset.Icc 1 p, vonMangoldtSqrtCoefficient n *
        ((H : ℝ) * wavePhotonEigenvalue p n - waveTrace S n) := by
  unfold primePowerWaveEnergy waveLaplacianEnergy
  calc
    (∑ i, ∑ n ∈ Finset.Icc 1 p,
        vonMangoldtSqrtCoefficient n *
          waveLaplacianQuadratic S M (eichlerCoordinate M i) n) =
        ∑ n ∈ Finset.Icc 1 p, ∑ i,
          vonMangoldtSqrtCoefficient n *
            waveLaplacianQuadratic S M (eichlerCoordinate M i) n := by
          rw [Finset.sum_comm]
    _ = ∑ n ∈ Finset.Icc 1 p, vonMangoldtSqrtCoefficient n *
          (∑ i, waveLaplacianQuadratic S M (eichlerCoordinate M i) n) := by
          apply Finset.sum_congr rfl
          intro n _
          rw [Finset.mul_sum]
    _ = ∑ n ∈ Finset.Icc 1 p, vonMangoldtSqrtCoefficient n *
          ((H : ℝ) * wavePhotonEigenvalue p n - waveTrace S n) := by
          apply Finset.sum_congr rfl
          intro n _
          rw [sum_waveLaplacianQuadratic_eichlerCoordinate]

/-- The full prime-power trace deficit is nonnegative.  Unlike the
prime-supported golden split below, this theorem includes every
von-Mangoldt tooth `Q^e ≤ P`. -/
theorem fullPrimePowerTraceDeficit_nonneg
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S) :
    0 ≤ ∑ n ∈ Finset.Icc 1 p, vonMangoldtSqrtCoefficient n *
      ((H : ℝ) * wavePhotonEigenvalue p n - waveTrace S n) := by
  rw [← sum_primePowerWaveEnergy_eichlerCoordinate S M]
  exact Finset.sum_nonneg fun i _ => primePowerWaveEnergy_nonneg S M _

/-- At every arithmetic index, including prime powers, the trace deficit is
the photon multiplicity left after deleting the one-dimensional photon line,
minus the total cuspidal trace. -/
theorem traceDeficit_eq_photon_minus_cusp
    (S : InvolutedHeckeTower H p) (n : ℕ) :
    (H : ℝ) * wavePhotonEigenvalue p n - waveTrace S n =
      ((H : ℝ) - 1) * wavePhotonEigenvalue p n - cuspWaveTrace S n := by
  rw [waveTrace_eq_photon_add_cusp]
  ring

/-- At every base prime in the moving wave, the positive trace deficit is the
photon multiplicity left after removing the single photon line, minus all
golden copies and the complementary cuspidal trace. -/
theorem traceDeficit_eq_photon_minus_golden_minus_complement
    {Level : Type*} {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (P : Level) {Q : ℕ}
    (hQ : Q ∈ primeWaveSupport (G.levelPrime P)) :
    (G.height P : ℝ) * wavePhotonEigenvalue (G.levelPrime P) Q -
        waveTrace (G.tower P) Q =
      ((G.height P : ℝ) - 1) * wavePhotonEigenvalue (G.levelPrime P) Q -
        goldenWaveTrace G P Q - G.complementTrace P Q := by
  rw [waveTrace_eq_photon_add_golden_add_complement G P hQ]
  ring

/-- The complete prime wave's sector decomposition, now on the positive
Dirichlet-energy side rather than only on the raw trace side. -/
theorem finite_positive_prime_wave_decomposition
    {Level : Type*} {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (P : Level)
    (M : HeckeEichlerMetric (G.tower P)) (c : ℕ → ℝ) :
    ∑ Q ∈ primeWaveSupport (G.levelPrime P), c Q *
        (∑ i, waveLaplacianQuadratic (G.tower P) M
          (eichlerCoordinate M i) Q) =
      ∑ Q ∈ primeWaveSupport (G.levelPrime P), c Q *
        ((((G.height P : ℝ) - 1) *
            wavePhotonEigenvalue (G.levelPrime P) Q) -
          goldenWaveTrace G P Q - G.complementTrace P Q) := by
  apply Finset.sum_congr rfl
  intro Q hQ
  rw [sum_waveLaplacianQuadratic_eichlerCoordinate,
    traceDeficit_eq_photon_minus_golden_minus_complement G P hQ]

/-- With nonnegative coefficients, the sector expression for the whole moving
prime wave is nonnegative because it is exactly a sum of positive Dirac
energies. -/
theorem finite_positive_prime_wave_sector_nonneg
    {Level : Type*} {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (P : Level)
    (M : HeckeEichlerMetric (G.tower P)) (c : ℕ → ℝ)
    (hc : ∀ Q ∈ primeWaveSupport (G.levelPrime P), 0 ≤ c Q) :
    0 ≤ ∑ Q ∈ primeWaveSupport (G.levelPrime P), c Q *
      ((((G.height P : ℝ) - 1) *
          wavePhotonEigenvalue (G.levelPrime P) Q) -
        goldenWaveTrace G P Q - G.complementTrace P Q) := by
  rw [← finite_positive_prime_wave_decomposition G P M c]
  apply Finset.sum_nonneg
  intro Q hQ
  apply mul_nonneg (hc Q hQ)
  apply Finset.sum_nonneg
  intro i _
  have hprime := (mem_primeWaveSupport.mp hQ).1
  have hle := (mem_primeWaveSupport.mp hQ).2
  exact waveLaplacianQuadratic_nonneg_through_level (G.tower P) M
    (eichlerCoordinate M i) hprime.pos hle

#print axioms eichlerCoordinate_sq_div_weight
#print axioms waveLaplacianQuadratic_eichlerCoordinate
#print axioms sum_waveLaplacianQuadratic_eichlerCoordinate
#print axioms waveTrace_le_height_mul_photon
#print axioms sum_primePowerWaveEnergy_eichlerCoordinate
#print axioms fullPrimePowerTraceDeficit_nonneg
#print axioms traceDeficit_eq_photon_minus_cusp
#print axioms traceDeficit_eq_photon_minus_golden_minus_complement
#print axioms finite_positive_prime_wave_decomposition
#print axioms finite_positive_prime_wave_sector_nonneg

end

end RHClose.GlobalWaveTraceEnergy
