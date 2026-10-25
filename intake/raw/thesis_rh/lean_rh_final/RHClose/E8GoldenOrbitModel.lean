import RHClose.E8BrandtGolden167
import RHClose.GoldenWaveShellBridge

/-!
# The same E8 clock models every supplied golden-orbit shell

No new tower or packet interface is introduced. The existing
`SignedGoldenShellFamily` already records each level's all-index affine
golden action, and `GoldenWaveShellBridge.scalarWaveShellFamily` derives that
action from both conjugate waves of a supplied `GoldenPrimeWaveFamily`.

The certified E8 clock supplies one fixed eight-dimensional realization of
either sign branch, with the octant `A₂` metric on its selected two-plane.
This is pure algebra; it does not instantiate the arithmetic family or prove
the moving prime/color/variance limits.
-/

namespace RHClose.E8GoldenOrbitModel

open Matrix RHClose.E8BrandtGolden167
open RHClose.MetricCovariantGolden RHClose.SignedMetricCovariantGolden
open RHClose.GoldenWaveShellBridge RHClose.InvoluteQToP
open RHClose.GoldenMetricTraceTransport
open RHClose.BrandtVEdgeTrace

noncomputable section

variable {Level : Type*}

/-- The common E8 realization of one signed golden shell at any level and
Hecke index. -/
def e8Action (F : SignedGoldenShellFamily Level) (P : Level) (n : ℕ) :
    Matrix (Fin 8) (Fin 8) ℝ :=
  F.coeffI P n • (1 : Matrix (Fin 8) (Fin 8) ℝ) +
    F.coeffGolden P n • ((-F.traceSign P) • e8ThetaRᵀ)

/-- The selected E8 plane in the octant `A₂` coordinates. -/
def e8FaceBasis : Matrix (Fin 8) (Fin 2) ℝ :=
  e8ScaledBasis * octantToGolden

theorem e8FaceBasis_metric :
    e8FaceBasisᵀ * e8GramR * e8FaceBasis = octantGram := by
  unfold e8FaceBasis
  rw [Matrix.transpose_mul]
  calc
    (octantToGoldenᵀ * e8ScaledBasisᵀ) * e8GramR *
        (e8ScaledBasis * octantToGolden) =
      octantToGoldenᵀ *
        (e8ScaledBasisᵀ * e8GramR * e8ScaledBasis) *
        octantToGolden := by simp only [Matrix.mul_assoc]
    _ = octantToGoldenᵀ * ((2 : ℝ) • 1) * octantToGolden := by
          rw [e8ScaledBasis_gram]
    _ = (2 : ℝ) • (octantToGoldenᵀ * octantToGolden) := by
          simp
    _ = octantGram := by
          simpa only [two_smul] using two_mul_transpose_mul_octantToGolden

theorem e8Action_on_scaledBasis (F : SignedGoldenShellFamily Level)
    (P : Level) (n : ℕ) :
    e8Action F P n * e8ScaledBasis =
      e8ScaledBasis * F.targetAction P n := by
  unfold e8Action SignedGoldenShellFamily.targetAction
    signedGoldenShell signedGoldenOperator
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    e8ScaledBasis_intertwines,
    smul_smul]

theorem e8Action_on_faceBasis (F : SignedGoldenShellFamily Level)
    (P : Level) (n : ℕ) :
    e8Action F P n * e8FaceBasis =
      e8FaceBasis * F.sourceAction P n := by
  unfold e8FaceBasis
  calc
    e8Action F P n * (e8ScaledBasis * octantToGolden) =
        (e8Action F P n * e8ScaledBasis) * octantToGolden := by
          rw [Matrix.mul_assoc]
    _ = (e8ScaledBasis * F.targetAction P n) * octantToGolden := by
          rw [e8Action_on_scaledBasis]
    _ = e8ScaledBasis * (F.targetAction P n * octantToGolden) := by
          rw [Matrix.mul_assoc]
    _ = e8ScaledBasis * (octantToGolden * F.sourceAction P n) := by
          rw [F.frame_intertwines]
    _ = (e8ScaledBasis * octantToGolden) * F.sourceAction P n := by
          rw [Matrix.mul_assoc]

/-- The integral E8 clock commutes with every signed affine action,
independently of the level, index, and number of golden copies. -/
theorem e8ClockR_commutes_action (F : SignedGoldenShellFamily Level)
    (P : Level) (n : ℕ) :
    e8ClockR * e8Action F P n = e8Action F P n * e8ClockR := by
  unfold e8Action
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, smul_smul]
  rw [e8ClockR_commutes_theta]

/-- Direct specialization to every stored orbit copy of a supplied golden
prime-wave family. Empty orbit fibers contribute no fictitious packet. -/
theorem e8Action_on_each_golden_orbit
    {O : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily O) (P : Level) (i : O.Orbit P)
    (n : ℕ) :
    e8Action (scalarWaveShellFamily G) ⟨P, i⟩ n * e8FaceBasis =
      e8FaceBasis * (scalarWaveShellFamily G).sourceAction ⟨P, i⟩ n :=
  e8Action_on_faceBasis _ _ _

/-- Metric left inverse of the selected E8 face plane. -/
def e8FaceLeft : Matrix (Fin 2) (Fin 8) ℝ :=
  octantGramInv * (e8FaceBasisᵀ * e8GramR)

theorem e8FaceLeft_mul_basis : e8FaceLeft * e8FaceBasis = 1 := by
  unfold e8FaceLeft
  calc
    (octantGramInv * (e8FaceBasisᵀ * e8GramR)) * e8FaceBasis =
        octantGramInv *
          (e8FaceBasisᵀ * e8GramR * e8FaceBasis) := by
            simp only [Matrix.mul_assoc]
    _ = octantGramInv * octantGram := by rw [e8FaceBasis_metric]
    _ = 1 := octantGramInv_mul_octantGram

/-- Given an actual metric packet at a level and orbit, its E8 partial
transfer is concrete matrix multiplication, not a new assumed interface. -/
def e8ToGoldenPacket
    {O : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    {G : GoldenPrimeWaveFamily O}
    (T : GoldenPrimeMetricTraceFamily G (scalarWaveShellFamily G))
    (P : Level) (i : O.Orbit P) :
    Matrix (Fin (G.height P)) (Fin 8) ℝ :=
  (T.packet P i).embed * e8FaceLeft

theorem e8ToGoldenPacket_on_basis
    {O : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    {G : GoldenPrimeWaveFamily O}
    (T : GoldenPrimeMetricTraceFamily G (scalarWaveShellFamily G))
    (P : Level) (i : O.Orbit P) :
    e8ToGoldenPacket T P i * e8FaceBasis = (T.packet P i).embed := by
  unfold e8ToGoldenPacket
  rw [Matrix.mul_assoc, e8FaceLeft_mul_basis, Matrix.mul_one]

theorem e8ToGoldenPacket_metric_on_basis
    {O : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    {G : GoldenPrimeWaveFamily O}
    (T : GoldenPrimeMetricTraceFamily G (scalarWaveShellFamily G))
    (P : Level) (i : O.Orbit P) :
    e8FaceBasisᵀ * e8GramR * e8FaceBasis =
      (T.packet P i).embedᵀ *
        RHClose.HeckeEnergyGram.normGram (T.metric P) *
        (T.packet P i).embed := by
  rw [e8FaceBasis_metric, (T.packet P i).isometry]

/-- Every supplied Hecke tooth transports through the same E8 plane at
every actual orbit copy, with multiplicities retained by the caller's
`Orbit P` index. This is conditional on `G` and `T`, not their construction. -/
theorem e8ToGoldenPacket_intertwines_all
    {O : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    {G : GoldenPrimeWaveFamily O}
    (T : GoldenPrimeMetricTraceFamily G (scalarWaveShellFamily G))
    (P : Level) (i : O.Orbit P) (n : ℕ) :
    RHClose.InvolutedBornWave.realHeckeMatrix (G.tower P) n *
        (e8ToGoldenPacket T P i * e8FaceBasis) =
      e8ToGoldenPacket T P i *
        (e8Action (scalarWaveShellFamily G) ⟨P, i⟩ n * e8FaceBasis) := by
  rw [e8ToGoldenPacket_on_basis,
    e8Action_on_faceBasis,
    ← Matrix.mul_assoc,
    e8ToGoldenPacket_on_basis]
  exact (T.packet P i).intertwines n

/-- The full first-and-higher-prime-power V action in the common E8 model. -/
def e8VAction (F : SignedGoldenShellFamily Level) (P : Level)
    (q a : ℕ) : Matrix (Fin 8) (Fin 8) ℝ :=
  if a = 1 then e8Action F P q
  else e8Action F P (q ^ a) - e8Action F P (q ^ (a - 2))

theorem e8ClockR_commutes_vAction (F : SignedGoldenShellFamily Level)
    (P : Level) (q a : ℕ) :
    e8ClockR * e8VAction F P q a =
      e8VAction F P q a * e8ClockR := by
  by_cases ha : a = 1
  · simpa [e8VAction, ha] using e8ClockR_commutes_action F P q
  · simp only [e8VAction, if_neg ha, Matrix.mul_sub, Matrix.sub_mul]
    rw [e8ClockR_commutes_action F P (q ^ a),
      e8ClockR_commutes_action F P (q ^ (a - 2))]

/-- Every actual V prime-power operator in a supplied golden metric tower
acts through the same E8 plane at each actual orbit copy. -/
theorem e8ToGoldenPacket_intertwines_vAction
    {O : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    {G : GoldenPrimeWaveFamily O}
    (T : GoldenPrimeMetricTraceFamily G (scalarWaveShellFamily G))
    (P : Level) (i : O.Orbit P) (q a : ℕ) :
    vHeckeMatrix (G.tower P) q a *
        (e8ToGoldenPacket T P i * e8FaceBasis) =
      e8ToGoldenPacket T P i *
        (e8VAction (scalarWaveShellFamily G) ⟨P, i⟩ q a *
          e8FaceBasis) := by
  by_cases ha : a = 1
  · simpa [vHeckeMatrix, e8VAction, ha] using
      e8ToGoldenPacket_intertwines_all T P i q
  · simp only [vHeckeMatrix, e8VAction, if_neg ha,
      Matrix.sub_mul, Matrix.mul_sub]
    rw [e8ToGoldenPacket_intertwines_all T P i (q ^ a),
      e8ToGoldenPacket_intertwines_all T P i (q ^ (a - 2))]

/-! The additional measured Q(sqrt 5) factor at P=67 is the shifted clock.
This does not assert a general arithmetic supplier for that factor. -/

def e8ShiftedGenerator : Matrix (Fin 8) (Fin 8) ℝ :=
  e8ThetaRᵀ - 1

theorem e8Theta_on_faceBasis :
    e8ThetaRᵀ * e8FaceBasis =
      e8FaceBasis * covariantGoldenOperator := by
  unfold e8FaceBasis
  calc
    e8ThetaRᵀ * (e8ScaledBasis * octantToGolden) =
        (e8ThetaRᵀ * e8ScaledBasis) * octantToGolden := by
          rw [Matrix.mul_assoc]
    _ = (e8ScaledBasis * goldenOperator) * octantToGolden := by
          rw [e8ScaledBasis_intertwines]
    _ = e8ScaledBasis * (goldenOperator * octantToGolden) := by
          rw [Matrix.mul_assoc]
    _ = e8ScaledBasis *
          (octantToGolden * covariantGoldenOperator) := by
          rw [octantToGolden_mul_covariantGoldenOperator]
    _ = (e8ScaledBasis * octantToGolden) * covariantGoldenOperator := by
          rw [Matrix.mul_assoc]

theorem e8Shifted_on_faceBasis :
    e8ShiftedGenerator * e8FaceBasis =
      e8FaceBasis * (covariantGoldenOperator - 1) := by
  unfold e8ShiftedGenerator
  rw [Matrix.sub_mul, Matrix.mul_sub,
    e8Theta_on_faceBasis, Matrix.one_mul, Matrix.mul_one]

theorem e8ClockR_commutes_shifted :
    e8ClockR * e8ShiftedGenerator =
      e8ShiftedGenerator * e8ClockR := by
  unfold e8ShiftedGenerator
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    Matrix.one_mul, e8ClockR_commutes_theta]

/-- The shifted two-dimensional source has the observed P=67 polynomial
`X² + 3X + 1`. -/
theorem shifted_covariant_golden_polynomial :
    (covariantGoldenOperator - 1) * (covariantGoldenOperator - 1) +
      (3 : ℝ) • (covariantGoldenOperator - 1) + 1 = 0 := by
  have h := covariantGoldenOperator_golden_polynomial
  calc
    (covariantGoldenOperator - 1) * (covariantGoldenOperator - 1) +
        (3 : ℝ) • (covariantGoldenOperator - 1) + 1 =
      covariantGoldenOperator * covariantGoldenOperator +
        covariantGoldenOperator - 1 := by
          noncomm_ring
          module
    _ = 0 := h

end

end RHClose.E8GoldenOrbitModel

#print axioms RHClose.E8GoldenOrbitModel.e8FaceBasis_metric
#print axioms RHClose.E8GoldenOrbitModel.e8Action_on_scaledBasis
#print axioms RHClose.E8GoldenOrbitModel.e8Action_on_faceBasis
#print axioms RHClose.E8GoldenOrbitModel.e8ClockR_commutes_action
#print axioms RHClose.E8GoldenOrbitModel.e8Action_on_each_golden_orbit
#print axioms RHClose.E8GoldenOrbitModel.e8FaceLeft_mul_basis
#print axioms RHClose.E8GoldenOrbitModel.e8ToGoldenPacket_metric_on_basis
#print axioms RHClose.E8GoldenOrbitModel.e8ToGoldenPacket_intertwines_all
#print axioms RHClose.E8GoldenOrbitModel.e8ClockR_commutes_vAction
#print axioms RHClose.E8GoldenOrbitModel.e8ToGoldenPacket_intertwines_vAction
#print axioms RHClose.E8GoldenOrbitModel.e8Shifted_on_faceBasis
#print axioms RHClose.E8GoldenOrbitModel.e8ClockR_commutes_shifted
#print axioms RHClose.E8GoldenOrbitModel.shifted_covariant_golden_polynomial
