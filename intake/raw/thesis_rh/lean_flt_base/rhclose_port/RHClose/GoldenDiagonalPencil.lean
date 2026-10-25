import RHClose.InvoluteQToP

/-!
# GoldenDiagonalPencil — the golden polynomial supplies the `1/8` diagonal

The reduction used here is the existing matrix square/positivity route in
`ClassicalRH.MarkovReflection` and the Eichler--Ward positive carrier in
`RHClose.WardPositivity`.  On a Hecke-invariant golden block the minimal
polynomial `B^2 + B = I` turns the shifted Hecke-2 Laplacian into an explicit
positive square.  This is finite algebra; the continuum window lift remains a
separate datum.
-/

namespace RHClose.GoldenDiagonalPencil

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Hecke-2 graph Laplacian on a golden block. -/
def goldenLaplacian (B : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (3 : ℝ) • (1 : Matrix ι ι ℝ) - B

/-- **The golden diagonal identity.**  If `B^2 + B = I`, then subtracting the
golden coefficient `1/8` from `3I-B` leaves a manifest square plus `9/4 I`.
This is equation (5) of the Fricke--Pólya matching-pencil receipt. -/
theorem golden_shifted_square (B : Matrix ι ι ℝ)
    (hgold : B * B + B = 1) :
    goldenLaplacian B - (1 / 8 : ℝ) • (1 : Matrix ι ι ℝ) =
      (1 / 2 : ℝ) •
          ((B - (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ)) *
            (B - (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ))) +
        (9 / 4 : ℝ) • (1 : Matrix ι ι ℝ) := by
  have hsq : B * B = (1 : Matrix ι ι ℝ) - B := by
    apply eq_sub_iff_add_eq.mpr
    exact hgold
  unfold goldenLaplacian
  rw [show
      (B - (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ)) *
          (B - (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ)) =
        B * B - B + (1 / 4 : ℝ) • (1 : Matrix ι ι ℝ) by
          noncomm_ring
          module]
  rw [hsq]
  module

/-- The same identity with an arbitrary pencil parameter `lambda`. -/
theorem golden_entire_pencil (B : Matrix ι ι ℝ)
    (hgold : B * B + B = 1) (lambda : ℝ) :
    goldenLaplacian B - lambda • (1 : Matrix ι ι ℝ) =
      (1 / 2 : ℝ) •
          ((B - (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ)) *
            (B - (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ))) +
        (19 / 8 - lambda) • (1 : Matrix ι ι ℝ) := by
  have hsq : B * B = (1 : Matrix ι ι ℝ) - B := by
    apply eq_sub_iff_add_eq.mpr
    exact hgold
  unfold goldenLaplacian
  rw [show
      (B - (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ)) *
          (B - (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ)) =
        B * B - B + (1 / 4 : ℝ) • (1 : Matrix ι ι ℝ) by
          noncomm_ring
          module]
  rw [hsq]
  module

/-- **The golden identity as a Gram identity.**  In a possibly
non-orthonormal basis, Eichler self-adjointness and `B^2+B=I` give
`G = B^T G B + G B` exactly. -/
theorem golden_identity_as_gram (B G : Matrix ι ι ℝ)
    (hgold : B * B + B = 1)
    (hself : G * B = B.transpose * G) :
    G = B.transpose * G * B + G * B := by
  calc
    G = G * (B * B + B) := by rw [hgold, Matrix.mul_one]
    _ = (G * B) * B + G * B := by noncomm_ring
    _ = B.transpose * G * B + G * B := by rw [hself]

/-- The whole weighted Eichler pencil, before specializing its parameter to
`1/8`. -/
theorem golden_metric_entire_pencil (B G : Matrix ι ι ℝ)
    (hgold : B * B + B = 1)
    (hself : G * B = B.transpose * G) (lambda : ℝ) :
    G * (goldenLaplacian B - lambda • (1 : Matrix ι ι ℝ)) =
      (1 / 2 : ℝ) •
          ((B - (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ)).transpose * G *
            (B - (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ))) +
        (19 / 8 - lambda) • G := by
  let A : Matrix ι ι ℝ := B - (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ)
  have hAself : G * A = A.transpose * G := by
    simp only [A, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
      Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, hself]
  rw [golden_entire_pencil B hgold lambda]
  change G * ((1 / 2 : ℝ) • (A * A) + (19 / 8 - lambda) • 1) =
    (1 / 2 : ℝ) • (A.transpose * G * A) + (19 / 8 - lambda) • G
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
    ← Matrix.mul_assoc, hAself]

/-- Weighted form of the shifted golden pencil.  This is the exact
non-orthonormal matrix identity behind the receipt's equation (5). -/
theorem golden_shifted_metric_square (B G : Matrix ι ι ℝ)
    (hgold : B * B + B = 1)
    (hself : G * B = B.transpose * G) :
    G * (goldenLaplacian B - (1 / 8 : ℝ) • (1 : Matrix ι ι ℝ)) =
      (1 / 2 : ℝ) •
          ((B - (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ)).transpose * G *
            (B - (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ))) +
        (9 / 4 : ℝ) • G := by
  let A : Matrix ι ι ℝ := B - (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ)
  have hAself : G * A = A.transpose * G := by
    simp only [A, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
      Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, hself]
  rw [golden_shifted_square B hgold]
  change G * ((1 / 2 : ℝ) • (A * A) + (9 / 4 : ℝ) • 1) =
    (1 / 2 : ℝ) • (A.transpose * G * A) + (9 / 4 : ℝ) • G
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
    ← Matrix.mul_assoc, hAself]

/-- Equation (7)'s distinguished weighted Hecke-2 term.  The von-Mangoldt
coefficient is kept symbolic here: the golden polynomial supplies exactly the
coefficient `(19*beta-1)/8` on the metric diagonal. -/
theorem golden_weighted_laplacian_shift (B G : Matrix ι ι ℝ)
    (hgold : B * B + B = 1)
    (hself : G * B = B.transpose * G) (beta : ℝ) :
    beta • (G * goldenLaplacian B) - (1 / 8 : ℝ) • G =
      (beta / 2) •
          ((B - (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ)).transpose * G *
            (B - (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ))) +
        ((19 * beta - 1) / 8) • G := by
  have hzero := golden_metric_entire_pencil B G hgold hself 0
  simp only [zero_smul, sub_zero] at hzero
  rw [hzero]
  module

/-- Once `beta ≥ 1/4`, the weighted Hecke-2 block alone pays the golden
`1/8` diagonal. -/
theorem golden_weighted_laplacian_shift_posDef (B G : Matrix ι ι ℝ)
    (hgold : B * B + B = 1)
    (hself : G * B = B.transpose * G) (hG : G.PosDef)
    (beta : ℝ) (hbeta : 1 / 4 ≤ beta) :
    (beta • (G * goldenLaplacian B) - (1 / 8 : ℝ) • G).PosDef := by
  let A : Matrix ι ι ℝ := B - (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ)
  have hsq : (A.transpose * G * A).PosSemidef := by
    have h := hG.posSemidef.mul_mul_conjTranspose_same A.transpose
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] at h
    exact h
  have hbeta_nonneg : 0 ≤ beta / 2 := by linarith
  have hsq_scaled : ((beta / 2) • (A.transpose * G * A)).PosSemidef :=
    hsq.smul hbeta_nonneg
  have hcoefficient : 0 < (19 * beta - 1) / 8 := by linarith
  have hmetric : (((19 * beta - 1) / 8) • G).PosDef :=
    hG.smul hcoefficient
  rw [golden_weighted_laplacian_shift B G hgold hself beta]
  change ((beta / 2) • (A.transpose * G * A) +
    ((19 * beta - 1) / 8) • G).PosDef
  exact Matrix.PosDef.posSemidef_add hsq_scaled hmetric

/-- Adding the remaining nonnegative prime-power blocks preserves the strict
golden `1/8` shifted positivity. -/
theorem golden_weighted_carrier_shift_posDef (B G R : Matrix ι ι ℝ)
    (hgold : B * B + B = 1)
    (hself : G * B = B.transpose * G) (hG : G.PosDef)
    (beta : ℝ) (hbeta : 1 / 4 ≤ beta) (hR : R.PosSemidef) :
    (beta • (G * goldenLaplacian B) + R - (1 / 8 : ℝ) • G).PosDef := by
  have hmain := golden_weighted_laplacian_shift_posDef
    B G hgold hself hG beta hbeta
  have hrearrange :
      beta • (G * goldenLaplacian B) + R - (1 / 8 : ℝ) • G =
        (beta • (G * goldenLaplacian B) - (1 / 8 : ℝ) • G) + R := by
    abel
  rw [hrearrange]
  exact hmain.add_posSemidef hR

/-- The actual Hecke-2 von-Mangoldt coefficient exceeds the rational control
`1/4` used in the finite shifted-carrier theorem. -/
theorem vonMangoldtSqrtCoefficient_two_ge_quarter :
    (1 / 4 : ℝ) ≤ RHClose.InvoluteQToP.vonMangoldtSqrtCoefficient 2 := by
  rw [RHClose.InvoluteQToP.vonMangoldtSqrtCoefficient,
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
  norm_num only [Nat.cast_ofNat]
  have hsqrt_pos : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  rw [le_div_iff₀ hsqrt_pos]
  have hsqrt_le : Real.sqrt (2 : ℝ) ≤ 2 := by
    nlinarith [Real.sqrt_nonneg (2 : ℝ), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hlog : (1 / 2 : ℝ) ≤ Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  calc
    (1 / 4 : ℝ) * Real.sqrt 2 ≤ (1 / 4 : ℝ) * 2 := by nlinarith
    _ = 1 / 2 := by norm_num
    _ ≤ Real.log 2 := hlog

/-- The finite shifted-carrier theorem specialized to the literal Hecke-2
von-Mangoldt coefficient used by `primePowerWaveEnergy`. -/
theorem golden_vonMangoldt_carrier_shift_posDef (B G R : Matrix ι ι ℝ)
    (hgold : B * B + B = 1)
    (hself : G * B = B.transpose * G) (hG : G.PosDef)
    (hR : R.PosSemidef) :
    (RHClose.InvoluteQToP.vonMangoldtSqrtCoefficient 2 •
          (G * goldenLaplacian B) + R - (1 / 8 : ℝ) • G).PosDef :=
  golden_weighted_carrier_shift_posDef B G R hgold hself hG
    (RHClose.InvoluteQToP.vonMangoldtSqrtCoefficient 2)
    vonMangoldtSqrtCoefficient_two_ge_quarter hR

/-- The shifted golden pencil remains positive definite in the reciprocal
Eichler metric. -/
theorem golden_shifted_metric_posDef (B G : Matrix ι ι ℝ)
    (hgold : B * B + B = 1)
    (hself : G * B = B.transpose * G) (hG : G.PosDef) :
    (G * (goldenLaplacian B - (1 / 8 : ℝ) • (1 : Matrix ι ι ℝ))).PosDef := by
  let A : Matrix ι ι ℝ := B - (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ)
  have hsq : (A.transpose * G * A).PosSemidef := by
    have h := hG.posSemidef.mul_mul_conjTranspose_same A.transpose
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] at h
    exact h
  have hsq_scaled : ((1 / 2 : ℝ) • (A.transpose * G * A)).PosSemidef :=
    hsq.smul (by norm_num)
  have hmetric : ((9 / 4 : ℝ) • G).PosDef := hG.smul (by norm_num)
  rw [golden_shifted_metric_square B G hgold hself]
  change ((1 / 2 : ℝ) • (A.transpose * G * A) + (9 / 4 : ℝ) • G).PosDef
  exact Matrix.PosDef.posSemidef_add hsq_scaled hmetric

/-- The square in `golden_shifted_square` is positive, so the shifted golden
Hecke-2 pencil is positive definite.  Symmetry here is the matrix presentation
of self-adjointness after passing to an orthonormal basis for the Eichler
metric. -/
theorem golden_shifted_posDef (B : Matrix ι ι ℝ)
    (hgold : B * B + B = 1) (hsymm : B.transpose = B) :
    (goldenLaplacian B - (1 / 8 : ℝ) • (1 : Matrix ι ι ℝ)).PosDef := by
  let A : Matrix ι ι ℝ := B - (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ)
  have hAtranspose : A.transpose = A := by
    simp only [A, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hsymm]
  have hconj : Aᴴ = A := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hAtranspose]
  have hsq : (A * A).PosSemidef := by
    have h := A.posSemidef_conjTranspose_mul_self
    rwa [hconj] at h
  have hsq_scaled : ((1 / 2 : ℝ) • (A * A)).PosSemidef :=
    hsq.smul (by norm_num)
  have hidentity : ((9 / 4 : ℝ) • (1 : Matrix ι ι ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num)
  rw [golden_shifted_square B hgold]
  exact Matrix.PosDef.posSemidef_add hsq_scaled hidentity

/-- Quadratic-form version: the golden polynomial supplies the exact diagonal
needed to put the Hecke-2 Laplacian above the golden coefficient `1/8`. -/
theorem eighth_dotProduct_le_goldenLaplacian (B : Matrix ι ι ℝ)
    (hgold : B * B + B = 1) (hsymm : B.transpose = B) (v : ι → ℝ) :
    (1 / 8 : ℝ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ goldenLaplacian B *ᵥ v := by
  have hnonneg :=
    (golden_shifted_posDef B hgold hsymm).posSemidef.dotProduct_mulVec_nonneg v
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul] at hnonneg
  simpa only [smul_eq_mul] using sub_nonneg.mp hnonneg

/-! ## The two-limit window-lift interface -/

open Filter ProbabilityTheory RiemannHypothesis
open RHClose.InvoluteQToP RHClose.PolyaProbability

/-- The aligned Pólya energy before the golden variance subtraction: full
archimedean energy plus the literal arithmetic partial sum `n ≤ P`. -/
noncomputable def goldenPolyaLevelEnergy {Level : Type*}
    {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  RHClose.PolyaLevyEnergyLimit.fullWeightedLevyEnergy f +
    RHClose.PolyaPrimeEnergyLimit.fullWeightedPrimeEnergyTo
      (G.levelPrime (rung k)) f

/-- The current aligned residual is exactly energy minus the golden
`1/8`-variance diagonal. -/
theorem goldenPolyaLevelResidual_eq_energy_sub_variance
    {Level : Type*} {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (f : ℝ → ℝ) (k : ℕ) :
    goldenPolyaLevelResidual G rung f k =
      goldenPolyaLevelEnergy G rung f k -
        (1 / 8 : ℝ) * variance f polyaMeasure := rfl

/-- The reciprocal Eichler norm squared used by the golden diagonal. -/
noncomputable def eichlerNormSq {H p : ℕ}
    {S : InvolutedHeckeTower H p} (M : HeckeEichlerMetric S)
    (v : Fin H → ℝ) : ℝ :=
  ∑ i, v i ^ 2 / M.weight i

/-- The exact finite adapter identity and two estimates required by the golden
spectral lift.

The metric, arithmetic scale, and both linear lifts are fixed *before* a
window is chosen.  This prevents a window-by-window fitted normalization.  The
`adapter_identity` field realizes the finite golden matrix identity in those
tower lifts; it is a construction obligation, not one of the analytic limits.
The two independent limits compare the resulting raw quantities with the
aligned Pólya energy and variance.  A linear all-window realization must
therefore confront the carrier-dimension requirement rather than hiding it in a
per-window choice. -/
structure GoldenWindowLiftEstimates {Level : Type*}
    {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level) where
  metric : (k : ℕ) → HeckeEichlerMetric (G.tower (rung k))
  scale : ℕ → ℝ
  unshiftedLift : (k : ℕ) →
    (ℝ → ℝ) →ₗ[ℝ] (Fin (G.height (rung k)) → ℝ)
  adaptedLift : (k : ℕ) →
    (ℝ → ℝ) →ₗ[ℝ] (Fin (G.height (rung k)) → ℝ)
  adapter_identity : ∀ k f,
    primePowerWaveEnergy (G.tower (rung k)) (metric k) (adaptedLift k f) =
      scale k *
          primePowerWaveEnergy (G.tower (rung k)) (metric k) (unshiftedLift k f) -
        (1 / 8 : ℝ) * eichlerNormSq (metric k) (unshiftedLift k f)
  energy_tendsto : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
    Tendsto
      (fun k => scale k *
          primePowerWaveEnergy (G.tower (rung k)) (metric k) (unshiftedLift k f) -
        goldenPolyaLevelEnergy G rung f k)
      atTop (nhds 0)
  norm_tendsto : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
    Tendsto
      (fun k => eichlerNormSq (metric k) (unshiftedLift k f) -
        variance f polyaMeasure)
      atTop (nhds 0)

/-- Energy matching and variance-norm matching, after the explicit golden
diagonal adapter, supply the single discrepancy limit used by the current
linear-carrier close. -/
theorem goldenPrimeWaveDirichletMatch_of_windowLiftEstimates
    {Level : Type*} {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (hrung : Function.Surjective rung)
    (hlevels : Tendsto (fun k => G.levelPrime (rung k)) atTop atTop)
    (hlift : GoldenWindowLiftEstimates G rung) :
    GoldenPrimeWaveDirichletMatch G rung := by
  refine ⟨hrung, hlevels, ?_⟩
  intro x hx f hf
  refine ⟨hlift.metric, (fun k => hlift.adaptedLift k f), ?_⟩
  have henergy := hlift.energy_tendsto x hx f hf
  have hnorm := hlift.norm_tendsto x hx f hf
  have hscaled : Tendsto
      (fun k => (1 / 8 : ℝ) *
        (eichlerNormSq (hlift.metric k) (hlift.unshiftedLift k f) -
          variance f polyaMeasure))
      atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.mul hnorm)
  have hdiff := henergy.sub hscaled
  have hpoint :
      (fun k => primePowerWaveEnergy (G.tower (rung k))
          (hlift.metric k) (hlift.adaptedLift k f) -
          goldenPolyaLevelResidual G rung f k) =
        (fun k =>
          (hlift.scale k * primePowerWaveEnergy (G.tower (rung k))
              (hlift.metric k) (hlift.unshiftedLift k f) -
            goldenPolyaLevelEnergy G rung f k) -
          (1 / 8 : ℝ) *
            (eichlerNormSq (hlift.metric k) (hlift.unshiftedLift k f) -
              variance f polyaMeasure)) := by
    funext k
    rw [hlift.adapter_identity k f,
      goldenPolyaLevelResidual_eq_energy_sub_variance]
    ring
  rw [hpoint]
  simpa only [sub_zero] using hdiff

/-- **Connected close.**  Across a cofinal enumeration of every golden level,
the two norm-controlled window-lift limits exposed by the golden diagonal
adapter imply RH through the existing all-`Q ≤ P`, all-prime-power positive
carrier. -/
theorem rh_of_golden_windowLiftEstimates
    {Level : Type*} {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (p₀ : Level) (i₀ : F.Orbit p₀)
    (hrung : Function.Surjective rung)
    (hlevels : Tendsto (fun k => G.levelPrime (rung k)) atTop atTop)
    (hlift : GoldenWindowLiftEstimates G rung) :
    RiemannHypothesis.RiemannHypothesis :=
  rh_of_golden_prime_wave_dirichletMatch G rung p₀ i₀
    (goldenPrimeWaveDirichletMatch_of_windowLiftEstimates
      G rung hrung hlevels hlift)

#print axioms golden_shifted_square
#print axioms golden_entire_pencil
#print axioms golden_identity_as_gram
#print axioms golden_metric_entire_pencil
#print axioms golden_shifted_metric_square
#print axioms golden_shifted_metric_posDef
#print axioms golden_weighted_laplacian_shift
#print axioms golden_weighted_laplacian_shift_posDef
#print axioms golden_weighted_carrier_shift_posDef
#print axioms vonMangoldtSqrtCoefficient_two_ge_quarter
#print axioms golden_vonMangoldt_carrier_shift_posDef
#print axioms golden_shifted_posDef
#print axioms eighth_dotProduct_le_goldenLaplacian
#print axioms goldenPolyaLevelResidual_eq_energy_sub_variance
#print axioms goldenPrimeWaveDirichletMatch_of_windowLiftEstimates
#print axioms rh_of_golden_windowLiftEstimates

end RHClose.GoldenDiagonalPencil
