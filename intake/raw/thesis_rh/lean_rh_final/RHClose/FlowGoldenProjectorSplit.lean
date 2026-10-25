import RHClose.FrickeOddGoldenTransport167

/-!
# Flow and golden reflections on the Brandt carrier

The metric-corrected photon flow and the strict-golden spectral factor give
different reflections.  Their commuting projectors resolve photon, golden,
and remaining cusp modes.  The fourth joint sign sector is zero, so these
two reflections are not themselves the two balanced color swaps required by
`ThreeColorHalfClose`.  The concrete golden reflection is the level-167
Fricke operator.  None of this supplies a cofinal tower or Pólya limit.
-/

namespace RHClose.FlowGoldenProjectorSplit

open Matrix RHClose.FrickeOddGoldenTransport167 RHClose.FaceBrandtMetric167
open RHClose.InvoluteQToP
open RHClose.InvolutedBornWave

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def flowReflection (P : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (2 : ℝ) • P - 1

def goldenReflection (G : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  1 - (2 : ℝ) • G

omit [Fintype ι] in
theorem flowPlus_eq_photon (P : Matrix ι ι ℝ) :
    (1 / 2 : ℝ) • (1 + flowReflection P) = P := by
  have h : (1 : Matrix ι ι ℝ) + flowReflection P = (2 : ℝ) • P := by
    unfold flowReflection
    abel
  rw [h, smul_smul]
  norm_num

omit [Fintype ι] in
theorem goldenMinus_eq_golden (G : Matrix ι ι ℝ) :
    (1 / 2 : ℝ) • (1 - goldenReflection G) = G := by
  have h : (1 : Matrix ι ι ℝ) - goldenReflection G = (2 : ℝ) • G := by
    unfold goldenReflection
    abel
  rw [h, smul_smul]
  norm_num

/-- The `(+flow,-gold)` joint sector is empty when the photon and golden
projectors are orthogonal.  Commutation therefore does not make two
independent binary half-averages. -/
theorem missing_joint_sector (P G : Matrix ι ι ℝ)
    (hPG : P * G = 0) :
    ((1 / 2 : ℝ) • (1 + flowReflection P)) *
      ((1 / 2 : ℝ) • (1 - goldenReflection G)) = 0 := by
  rw [flowPlus_eq_photon, goldenMinus_eq_golden, hPG]

/-- With the `(+flow,-gold)` quadrant absent, vanishing of all three
nontrivial character traces forces the untwisted trace to vanish as well.
Thus these exact reflections cannot supply two Krein color halves for a
nonzero squared Hecke wave on the original carrier. -/
theorem triple_character_cancellation_forces_zero
    (P G B : Matrix ι ι ℝ) (hPG : P * G = 0)
    (hflow : Matrix.trace (flowReflection P * B) = 0)
    (hgold : Matrix.trace (goldenReflection G * B) = 0)
    (hboth : Matrix.trace ((flowReflection P * goldenReflection G) * B) = 0) :
    Matrix.trace B = 0 := by
  have hproduct : flowReflection P * goldenReflection G =
      (2 : ℝ) • P + (2 : ℝ) • G - 1 := by
    unfold flowReflection goldenReflection
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hPG,
      smul_zero]
    module
  have hf : (2 : ℝ) * Matrix.trace (P * B) - Matrix.trace B = 0 := by
    simpa [flowReflection, Matrix.sub_mul, Matrix.trace_sub,
      Matrix.trace_smul] using hflow
  have hg : Matrix.trace B - (2 : ℝ) * Matrix.trace (G * B) = 0 := by
    simpa [goldenReflection, Matrix.sub_mul, Matrix.trace_sub,
      Matrix.trace_smul] using hgold
  have hb : (2 : ℝ) * Matrix.trace (P * B) +
      (2 : ℝ) * Matrix.trace (G * B) - Matrix.trace B = 0 := by
    rw [hproduct] at hboth
    simpa [Matrix.add_mul, Matrix.sub_mul, Matrix.trace_add,
      Matrix.trace_sub, Matrix.trace_smul] using hboth
  linarith

/-! ## The exact level-167 witness -/

/-- Reciprocal-Eichler projector onto the all-ones photon.  The mass is
`sum_i 1/w_i = 83/6`, so each row is `(6/83)/w_j`. -/
def photonProjector167 : Matrix (Fin 15) (Fin 15) ℝ :=
  fun _ j => (6 / 83 : ℝ) /
    ClassicalRH.Confluence.EichlerMetric.eichlerWeightsR j

theorem photonProjector167_mass :
    (∑ j : Fin 15, (6 / 83 : ℝ) /
      ClassicalRH.Confluence.EichlerMetric.eichlerWeightsR j) = 1 := by
  norm_num [ClassicalRH.Confluence.EichlerMetric.eichlerWeightsR,
    ClassicalRH.BrandtData.eichlerWeights, Fin.sum_univ_succ]

theorem photonProjector167_sq :
    photonProjector167 * photonProjector167 = photonProjector167 := by
  ext i j
  simp only [Matrix.mul_apply, photonProjector167]
  rw [show (∑ k : Fin 15,
      (6 / 83 : ℝ) /
        ClassicalRH.Confluence.EichlerMetric.eichlerWeightsR k *
      ((6 / 83 : ℝ) /
        ClassicalRH.Confluence.EichlerMetric.eichlerWeightsR j)) =
      (∑ k : Fin 15,
        (6 / 83 : ℝ) /
          ClassicalRH.Confluence.EichlerMetric.eichlerWeightsR k) *
      ((6 / 83 : ℝ) /
        ClassicalRH.Confluence.EichlerMetric.eichlerWeightsR j) by
        rw [Finset.sum_mul]]
  rw [photonProjector167_mass, one_mul]

theorem photonProjector167_mul_goldenBasis_zero :
    photonProjector167 * brandtGoldenBasis167 = 0 := by
  ext i j
  fin_cases j <;>
    norm_num [photonProjector167, brandtGoldenBasis167,
      ClassicalRH.Confluence.EichlerMetric.eichlerWeightsR,
      ClassicalRH.BrandtData.eichlerWeights,
      Matrix.mul_apply, Fin.sum_univ_succ]

theorem goldenLeftInverse_mul_photonProjector167_zero :
    brandtGoldenLeftInverse167 * photonProjector167 = 0 := by
  ext i j
  fin_cases i <;>
    norm_num [photonProjector167, brandtGoldenLeftInverse167,
      brandtGoldenBasis167, Matrix.mul_apply, Fin.sum_univ_succ]

/-- The concrete golden projector already proved to be `(I-W)/2`. -/
def goldenProjector167 : Matrix (Fin 15) (Fin 15) ℝ :=
  brandtGoldenBasis167 * brandtGoldenLeftInverse167

theorem photonProjector167_mul_goldenProjector167_zero :
    photonProjector167 * goldenProjector167 = 0 := by
  unfold goldenProjector167
  rw [← Matrix.mul_assoc, photonProjector167_mul_goldenBasis_zero]
  simp

theorem goldenProjector167_mul_photonProjector167_zero :
    goldenProjector167 * photonProjector167 = 0 := by
  unfold goldenProjector167
  rw [Matrix.mul_assoc, goldenLeftInverse_mul_photonProjector167_zero]
  simp

theorem goldenProjector167_sq :
    goldenProjector167 * goldenProjector167 = goldenProjector167 := by
  unfold goldenProjector167
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc brandtGoldenLeftInverse167,
    brandtGoldenLeftInverse167_mul_basis]
  simp

/-- The level-167 endpoint is exactly the golden reflection, on the full
15-dimensional Brandt carrier rather than only on the golden plane. -/
theorem fricke167R_eq_goldenReflection :
    fricke167R = goldenReflection goldenProjector167 := by
  rw [goldenProjector167, brandtGoldenBasis167_mul_leftInverse]
  unfold goldenReflection
  rw [smul_smul]
  norm_num

/-- The Sage-certified identification of the actual ramified Brandt matrix
with the literal Fricke matrix is an explicit hypothesis until an all-index
level-167 tower is constructed in Lean.  Under that identification, the
endpoint is the golden reflection on the complete module. -/
theorem level_endpoint_eq_goldenReflection
    (S : InvolutedHeckeTower 15 167)
    (hlevel : realHeckeMatrix S 167 = fricke167R) :
    realHeckeMatrix S 167 = goldenReflection goldenProjector167 :=
  hlevel.trans fricke167R_eq_goldenReflection

/-- The concrete golden spectral projector commutes with every Hecke tooth
of a compatible all-index tower, including prime powers. -/
theorem goldenProjector167_commutes_HeckeTooth
    (S : InvolutedHeckeTower 15 167)
    (hlevel : realHeckeMatrix S 167 = fricke167R) (n : ℕ) :
    goldenProjector167 * realHeckeMatrix S n =
      realHeckeMatrix S n * goldenProjector167 := by
  have hcomm : fricke167R * realHeckeMatrix S n =
      realHeckeMatrix S n * fricke167R := by
    rw [← hlevel]
    exact realHeckeMatrix_commutes_local S 167 n
  have hproj : goldenProjector167 =
      (1 / 2 : ℝ) • (1 - fricke167R) :=
    brandtGoldenBasis167_mul_leftInverse
  rw [hproj]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hcomm]

theorem missing_joint_sector167 :
    ((1 / 2 : ℝ) • (1 + flowReflection photonProjector167)) *
      ((1 / 2 : ℝ) • (1 - goldenReflection goldenProjector167)) = 0 :=
  missing_joint_sector photonProjector167 goldenProjector167
    photonProjector167_mul_goldenProjector167_zero

theorem trace_photonProjector167 : Matrix.trace photonProjector167 = 1 := by
  simpa [Matrix.trace, Matrix.diag, photonProjector167] using
    photonProjector167_mass

theorem trace_goldenProjector167 : Matrix.trace goldenProjector167 = 2 := by
  unfold goldenProjector167
  rw [Matrix.trace_mul_comm,
    brandtGoldenLeftInverse167_mul_basis]
  simp

/-- Neither reflection is traceless on the full carrier.  In particular,
the two exact projectors are not balanced color-half projectors there. -/
theorem trace_flowReflection167 :
    Matrix.trace (flowReflection photonProjector167) = -13 := by
  unfold flowReflection
  rw [Matrix.trace_sub, Matrix.trace_smul, trace_photonProjector167]
  norm_num

theorem trace_goldenReflection167 :
    Matrix.trace (goldenReflection goldenProjector167) = 11 := by
  unfold goldenReflection
  rw [Matrix.trace_sub, Matrix.trace_smul, trace_goldenProjector167]
  norm_num

/-- On the actual level-167 carrier, the three twisted moments required by
the two Krein color-halving identities cannot all vanish for any nonzero
untwisted second moment.  The reflections remain useful sector labels. -/
theorem no_three_color_cancellations167
    (B : Matrix (Fin 15) (Fin 15) ℝ) (hB : Matrix.trace B ≠ 0) :
    ¬ (Matrix.trace (flowReflection photonProjector167 * B) = 0 ∧
       Matrix.trace (goldenReflection goldenProjector167 * B) = 0 ∧
       Matrix.trace ((flowReflection photonProjector167 *
         goldenReflection goldenProjector167) * B) = 0) := by
  rintro ⟨hflow, hgold, hboth⟩
  exact hB (triple_character_cancellation_forces_zero
    photonProjector167 goldenProjector167 B
    photonProjector167_mul_goldenProjector167_zero hflow hgold hboth)

end

end RHClose.FlowGoldenProjectorSplit

#print axioms RHClose.FlowGoldenProjectorSplit.missing_joint_sector
#print axioms RHClose.FlowGoldenProjectorSplit.triple_character_cancellation_forces_zero
#print axioms RHClose.FlowGoldenProjectorSplit.goldenProjector167_sq
#print axioms RHClose.FlowGoldenProjectorSplit.fricke167R_eq_goldenReflection
#print axioms RHClose.FlowGoldenProjectorSplit.level_endpoint_eq_goldenReflection
#print axioms RHClose.FlowGoldenProjectorSplit.goldenProjector167_commutes_HeckeTooth
#print axioms RHClose.FlowGoldenProjectorSplit.missing_joint_sector167
#print axioms RHClose.FlowGoldenProjectorSplit.trace_flowReflection167
#print axioms RHClose.FlowGoldenProjectorSplit.trace_goldenReflection167
#print axioms RHClose.FlowGoldenProjectorSplit.no_three_color_cancellations167
