import RHClose.LowerHorizonVariance
import RHClose.PrimePowerLabelSupport
import RHClose.BrandtVEdgeTrace

/-!
# A fixed linear lower-horizon window-to-Hecke coefficient map

This ports the finite mass-form Householder construction of the horizon-to-V
audit as an actual linear map.  At each outer level and compact cutoff, the
shell weights, V masses and reflection are fixed *before* the window is
chosen.  The final map uses the prime-power V-to-T subtraction and the
`1/√2` orientation normalization.  No class-error or cofinal energy/variance
limit is asserted here.
-/

namespace RHClose.HouseholderHorizonLift

open Matrix RHClose.PrimePowerLabelSupport
open RHClose.GoldenHorizonRelativeKernel
open RHClose.GoldenHorizonCovarianceQuadrature
open RHClose.LowerHorizonVariance
open RHClose.InvoluteQToP RHClose.InvolutedBornWave
open RHClose.CompleteWaveTraceStitch RHClose.BrandtVEdgeTrace
open RHClose.BrandtAllPrimePowerV
open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def totalMass (w : ι → ℝ) : ℝ := ∑ i, w i

def weightedMean (w f : ι → ℝ) : ℝ :=
  (∑ i, w i * f i) / totalMass w

def massDirection (w : ι → ℝ) (i : ι) : ℝ :=
  Real.sqrt (w i / totalMass w)

theorem massDirection_dot_self (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hW : 0 < totalMass w) :
    massDirection w ⬝ᵥ massDirection w = 1 := by
  have hpoint : ∀ i, massDirection w i ^ 2 = w i / totalMass w := by
    intro i
    exact Real.sq_sqrt (div_nonneg (hw i) hW.le)
  change (∑ i, massDirection w i * massDirection w i) = 1
  simp only [← pow_two, hpoint]
  rw [← Finset.sum_div]
  change totalMass w / totalMass w = 1
  exact div_self hW.ne'

/-- The total Householder reflection.  At coincident directions its
rank-one correction is zero under Lean's total division convention. -/
def householderMatrix (w m : ι → ℝ) : Matrix ι ι ℝ :=
  let d := fun i => massDirection w i - massDirection m i
  1 - (2 / (d ⬝ᵥ d) : ℝ) • Matrix.vecMulVec d d

/-- The finite reflection is an involution even when its two directions
coincide: in that case the rank-one correction is zero. -/
theorem householderMatrix_sq (w m : ι → ℝ) :
    householderMatrix w m * householderMatrix w m = 1 := by
  let d : ι → ℝ := fun i => massDirection w i - massDirection m i
  let t : ℝ := d ⬝ᵥ d
  let P : Matrix ι ι ℝ := Matrix.vecMulVec d d
  let c : ℝ := 2 / t
  have hPP : P * P = t • P := by
    simpa [P, t] using Matrix.vecMulVec_mul_vecMulVec d d d d
  have hscalar : 2 * c - c * c * t = 0 := by
    by_cases ht : t = 0
    · simp [c, ht]
    · dsimp [c]
      field_simp [ht]
      ring
  change (1 - c • P) * (1 - c • P) = 1
  calc
    (1 - c • P) * (1 - c • P) =
        1 - (2 * c - c * c * t) • P := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
        Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
        hPP, smul_smul]
      module
    _ = 1 := by rw [hscalar]; simp

theorem householderMatrix_transpose (w m : ι → ℝ) :
    (householderMatrix w m)ᵀ = householderMatrix w m := by
  simp [householderMatrix, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_vecMulVec]

/-- The fixed Householder map preserves the Euclidean quadratic form. -/
theorem householderMatrix_preserves_dotProduct (w m x : ι → ℝ) :
    (householderMatrix w m *ᵥ x) ⬝ᵥ
        (householderMatrix w m *ᵥ x) = x ⬝ᵥ x := by
  let H := householderMatrix w m
  calc
    (H *ᵥ x) ⬝ᵥ (H *ᵥ x) =
        ((H *ᵥ x) ᵥ* H) ⬝ᵥ x := dotProduct_mulVec _ _ _
    _ = (x ᵥ* (Hᵀ * H)) ⬝ᵥ x := by rw [vecMul_mulVec]
    _ = (x ᵥ* (1 : Matrix ι ι ℝ)) ⬝ᵥ x := by
      rw [householderMatrix_transpose, householderMatrix_sq]
    _ = x ⬝ᵥ x := by simp

/-- The Householder reflector sends the unit shell-mass direction to the
unit V-mass direction.  This is the photon-centering property of the audit. -/
theorem householderMatrix_maps_massDirection
    (w m : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hm : ∀ i, 0 ≤ m i)
    (hW : 0 < totalMass w) (hM : 0 < totalMass m) :
    householderMatrix w m *ᵥ massDirection w = massDirection m := by
  let a := massDirection w
  let b := massDirection m
  let d := a - b
  let t := d ⬝ᵥ d
  have haa : a ⬝ᵥ a = 1 := massDirection_dot_self w hw hW
  have hbb : b ⬝ᵥ b = 1 := massDirection_dot_self m hm hM
  by_cases ht : t = 0
  · have hd : d = 0 := dotProduct_self_eq_zero.mp ht
    have hab : a = b := sub_eq_zero.mp hd
    change (1 - (2 / t : ℝ) • Matrix.vecMulVec d d) *ᵥ a = b
    rw [ht]
    simp [hab]
  · have hda : d ⬝ᵥ a = 1 - b ⬝ᵥ a := by
      dsimp [d]
      rw [sub_dotProduct, haa]
    have hdd : t = 2 * (d ⬝ᵥ a) := by
      dsimp [t, d]
      rw [dotProduct_sub, sub_dotProduct, sub_dotProduct,
        haa, hbb, dotProduct_comm a b]
      ring
    have hc : (2 / t : ℝ) * (d ⬝ᵥ a) = 1 := by
      rw [hdd]
      have hda0 : d ⬝ᵥ a ≠ 0 := by
        intro hz
        apply ht
        rw [hdd, hz]
        ring
      field_simp [hda0]
    change (1 - (2 / t : ℝ) • Matrix.vecMulVec d d) *ᵥ a = b
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Matrix.vecMulVec_mulVec]
    simp only [op_smul_eq_smul, smul_smul]
    rw [hc, one_smul]
    simpa [d] using sub_sub_cancel_left a b

/-- The horizon profile is centered against the fixed shell masses before
being put in Euclidean coordinates. -/
def centeredInput (w : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun f i := Real.sqrt (totalMass w * w i) * (f i - weightedMean w f)
  map_add' f g := by
    funext i
    have hsum : (∑ j, w j * (f j + g j)) =
        (∑ j, w j * f j) + (∑ j, w j * g j) := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib]
    unfold weightedMean
    simp only [Pi.add_apply]
    rw [hsum]
    ring
  map_smul' c f := by
    funext i
    have hsum : (∑ j, w j * (c * f j)) =
        c * (∑ j, w j * f j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    unfold weightedMean
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    rw [hsum]
    ring

/-- The input is centered in the shell-mass direction before the
Householder reflection acts. -/
theorem massDirection_dot_centeredInput_zero
    (w f : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hW : 0 < totalMass w) :
    massDirection w ⬝ᵥ centeredInput w f = 0 := by
  have hWroot : Real.sqrt (totalMass w) ≠ 0 :=
    (Real.sqrt_pos.2 hW).ne'
  have hpoint : ∀ i,
      massDirection w i * centeredInput w f i =
        w i * (f i - weightedMean w f) := by
    intro i
    change Real.sqrt (w i / totalMass w) *
      (Real.sqrt (totalMass w * w i) * (f i - weightedMean w f)) = _
    rw [Real.sqrt_div (hw i), Real.sqrt_mul hW.le]
    field_simp [hWroot]
    rw [Real.sq_sqrt (hw i)]
    ring
  change (∑ i, massDirection w i * centeredInput w f i) = 0
  simp_rw [hpoint, mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  change (∑ i, w i * f i) - totalMass w * weightedMean w f = 0
  unfold weightedMean
  field_simp [hW.ne']
  ring

/-- After reflection, the centered input is orthogonal to the V-mass
direction: the unsplit V packet has zero Ward photon moment. -/
theorem massDirection_dot_householderCentered_zero
    (w m f : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hm : ∀ i, 0 ≤ m i)
    (hW : 0 < totalMass w) (hM : 0 < totalMass m) :
    massDirection m ⬝ᵥ
      (householderMatrix w m *ᵥ centeredInput w f) = 0 := by
  let H := householderMatrix w m
  let a := massDirection w
  let b := massDirection m
  let x := centeredInput w f
  have ha : H *ᵥ a = b :=
    householderMatrix_maps_massDirection w m hw hm hW hM
  have hb : H *ᵥ b = a := by
    calc
      H *ᵥ b = H *ᵥ (H *ᵥ a) := by rw [ha]
      _ = (H * H) *ᵥ a := Matrix.mulVec_mulVec a H H
      _ = a := by rw [householderMatrix_sq]; simp
  have hT : Hᵀ = H := householderMatrix_transpose w m
  calc
    b ⬝ᵥ (H *ᵥ x) = (b ᵥ* H) ⬝ᵥ x := dotProduct_mulVec _ _ _
    _ = (H *ᵥ b) ⬝ᵥ x := by
      simpa only [hT] using
        congrArg (fun y : ι → ℝ => y ⬝ᵥ x) (Matrix.vecMul_transpose H b)
    _ = a ⬝ᵥ x := by rw [hb]
    _ = 0 := massDirection_dot_centeredInput_zero w f hw hW

/-- The Householder mass isometry followed by V-mass normalization and
the Born `1/√2` factor.  Linearity is structural, not an extra assumption. -/
def householderVCoefficient (w m : ι → ℝ) :
    (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
  (Matrix.diagonal (fun i => 1 / Real.sqrt (2 * m i))).mulVecLin.comp
    ((householderMatrix w m).mulVecLin.comp (centeredInput w))

theorem householderVCoefficient_apply (w m f : ι → ℝ) (i : ι) :
    householderVCoefficient w m f i =
      (1 / Real.sqrt (2 * m i)) *
        (householderMatrix w m *ᵥ centeredInput w f) i := by
  simp [householderVCoefficient, Matrix.mulVec_diagonal]

/-- The `1/√2` candidate has exactly half of the centered horizon
mass-form covariance, before the arithmetic class-number remainder. -/
theorem householderVCoefficient_massNorm_eq_half_covariance
    (w m f : ι → ℝ)
    (hW : 0 ≤ totalMass w) (hw : ∀ i, 0 ≤ w i)
    (hm : ∀ i, 0 < m i) :
    (∑ i, m i * (householderVCoefficient w m f i) ^ 2) =
      (1 / 2 : ℝ) * totalMass w *
        (∑ i, w i * (f i - weightedMean w f) ^ 2) := by
  let x := centeredInput w f
  let H := householderMatrix w m
  have hmass : ∀ i, m i * (householderVCoefficient w m f i) ^ 2 =
      (1 / 2 : ℝ) * (H *ᵥ x) i ^ 2 := by
    intro i
    rw [householderVCoefficient_apply]
    have hroot : Real.sqrt (2 * m i) ^ 2 = 2 * m i :=
      Real.sq_sqrt (mul_nonneg (by norm_num) (hm i).le)
    have hne : Real.sqrt (2 * m i) ≠ 0 :=
      (Real.sqrt_pos.2 (mul_pos (by norm_num) (hm i))).ne'
    dsimp [H, x]
    field_simp [hne, (hm i).ne']
    rw [show Real.sqrt (m i * 2) ^ 2 = 2 * m i by
      rw [mul_comm]; exact hroot]
    field_simp [(hm i).ne']
  calc
    (∑ i, m i * (householderVCoefficient w m f i) ^ 2) =
        (1 / 2 : ℝ) * ((H *ᵥ x) ⬝ᵥ (H *ᵥ x)) := by
      change (∑ i, m i * (householderVCoefficient w m f i) ^ 2) =
        (1 / 2 : ℝ) * (∑ i, (H *ᵥ x) i * (H *ᵥ x) i)
      conv_rhs => rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hmass i]
      ring
    _ = (1 / 2 : ℝ) * (x ⬝ᵥ x) := by
      rw [householderMatrix_preserves_dotProduct]
    _ = (1 / 2 : ℝ) * totalMass w *
          (∑ i, w i * (f i - weightedMean w f) ^ 2) := by
      change (1 / 2 : ℝ) *
        (∑ i, (Real.sqrt (totalMass w * w i) *
          (f i - weightedMean w f)) *
          (Real.sqrt (totalMass w * w i) *
            (f i - weightedMean w f))) = _
      conv_rhs => rw [Finset.mul_sum]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hroot : Real.sqrt (totalMass w * w i) ^ 2 =
          totalMass w * w i := Real.sq_sqrt (mul_nonneg hW (hw i))
      nlinarith [hroot]

/-- The mass-centered V packet has zero photon eigenvalue *before* the
horizon amplitudes are applied.  Those amplitudes can reintroduce distinct
forward/reflected photons, which `OrientationPhotonClip` removes separately. -/
theorem householderVCoefficient_photon_zero
    (w m f : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hm : ∀ i, 0 < m i)
    (hW : 0 < totalMass w) (hM : 0 < totalMass m) :
    (∑ i, m i * householderVCoefficient w m f i) = 0 := by
  let y := householderMatrix w m *ᵥ centeredInput w f
  let C : ℝ := Real.sqrt (totalMass m / 2)
  have hfactor : ∀ i,
      m i / Real.sqrt (2 * m i) =
        C * massDirection m i := by
    intro i
    have hmi := hm i
    have hM0 : 0 ≤ totalMass m := hM.le
    have hL0 : 0 ≤ m i / Real.sqrt (2 * m i) :=
      div_nonneg hmi.le (Real.sqrt_nonneg _)
    have hR0 : 0 ≤ C * massDirection m i := by
      unfold C massDirection
      positivity
    have hL2 : (m i / Real.sqrt (2 * m i)) ^ 2 = m i / 2 := by
      rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ (2 : ℝ) * m i)]
      field_simp [hmi.ne']
    have hR2 : (C * massDirection m i) ^ 2 = m i / 2 := by
      unfold C massDirection
      rw [mul_pow, Real.sq_sqrt (div_nonneg hM0 (by norm_num)),
        Real.sq_sqrt (div_nonneg hmi.le hM0)]
      field_simp [hM.ne']
    nlinarith [hL2, hR2]
  calc
    (∑ i, m i * householderVCoefficient w m f i) =
        ∑ i, C * (massDirection m i * y i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [householderVCoefficient_apply]
      dsimp [y]
      rw [← mul_assoc, ← div_eq_mul_one_div, hfactor i]
      ring
    _ = C * (massDirection m ⬝ᵥ y) := by
      change (∑ i, C * (massDirection m i * y i)) =
        C * (∑ i, massDirection m i * y i)
      rw [Finset.mul_sum]
    _ = 0 := by
      rw [massDirection_dot_householderCentered_zero w m f hw
        (fun i => (hm i).le) hW hM]
      ring

/-- Sampling a window at each logarithmic lower shell is a linear map. -/
def shellEvaluation (P : ℕ) (label : ι → ℕ × ℕ) :
    (ℝ → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun f i := f (horizonDistance P ((label i).1 ^ (label i).2))
  map_add' f g := by
    funext i
    rfl
  map_smul' c f := by
    funext i
    rfl

/-- One V tooth is `T_(q^a)` minus `T_(q^(a-2))` when `a≥2`. -/
def rawToothBasis (qa : ℕ × ℕ) (n : ℕ) : ℝ :=
  (if n = qa.1 ^ qa.2 then 1 else 0) -
    (if 2 ≤ qa.2 ∧ n = qa.1 ^ (qa.2 - 2) then 1 else 0)

/-- One raw V-basis coefficient reconstructs the actual V Hecke operator
on the literal lower support, including the `T₁` subtraction at exponent 2. -/
theorem rawToothBasis_completeHeckeOperator_eq_vHeckeMatrix
    {H P q a : ℕ} (S : InvolutedHeckeTower H P)
    (hq : q.Prime) (ha : 1 ≤ a) (hlevel : q ^ a < P) :
    completeHeckeOperator S (Finset.Ico 1 P) (rawToothBasis (q,a)) =
      vHeckeMatrix S q a := by
  let s := Finset.Ico 1 P
  have hmain : q ^ a ∈ s := by
    apply Finset.mem_Ico.mpr
    exact ⟨Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hq.ne_zero), hlevel⟩
  have hsum (n : ℕ) (hn : n ∈ s) :
      (∑ r ∈ s, (if r = n then (1 : ℝ) else 0) • realHeckeMatrix S r) =
        realHeckeMatrix S n := by
    rw [Finset.sum_eq_single n]
    · simp
    · intro r _ hrn
      simp [hrn]
    · exact fun hnot => (hnot hn).elim
  by_cases ha1 : a = 1
  · subst a
    unfold completeHeckeOperator vHeckeMatrix rawToothBasis
    simp only [show ¬ (2 ≤ (1 : ℕ)) by omega, false_and,
      ite_false, sub_zero, pow_one]
    exact hsum q (by simpa only [pow_one] using hmain)
  · have ha2 : 2 ≤ a := by omega
    have hlower : q ^ (a - 2) ∈ s := by
      apply Finset.mem_Ico.mpr
      have hpow : q ^ (a - 2) ≤ q ^ a :=
        Nat.pow_le_pow_right hq.pos (by omega)
      exact ⟨Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hq.ne_zero),
        lt_of_le_of_lt hpow hlevel⟩
    unfold completeHeckeOperator vHeckeMatrix rawToothBasis
    rw [if_neg ha1]
    simp only [ha2, true_and, sub_smul, Finset.sum_sub_distrib]
    rw [hsum (q ^ a) hmain, hsum (q ^ (a - 2)) hlower]

/-- Change from V-label coefficients back to the literal through-level
integer Hecke index, preserving every prime-power subtraction. -/
def vToRawHeckeCoefficient (label : ι → ℕ × ℕ) :
    (ι → ℝ) →ₗ[ℝ] (ℕ → ℝ) where
  toFun c n := ∑ i, rawToothBasis (label i) n * c i
  map_add' c d := by
    funext n
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a c := by
    funext n
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- The V-to-T coefficient conversion really assembles one complete Hecke
wave, not a separate per-tooth square.  Every prime-power subtraction is
inside the same finite operator before its trace is taken. -/
theorem completeHeckeOperator_vToRaw_eq_vWave
    {H P : ℕ} (S : InvolutedHeckeTower H P)
    (label : ι → ℕ × ℕ) (c : ι → ℝ)
    (hprime : ∀ i, (label i).1.Prime)
    (hpos : ∀ i, 1 ≤ (label i).2)
    (hlevel : ∀ i, (label i).1 ^ (label i).2 < P) :
    completeHeckeOperator S (Finset.Ico 1 P)
      (vToRawHeckeCoefficient label c) =
      ∑ i, c i • vHeckeMatrix S (label i).1 (label i).2 := by
  unfold completeHeckeOperator vToRawHeckeCoefficient
  calc
    (∑ n ∈ Finset.Ico 1 P,
      (∑ i, rawToothBasis (label i) n * c i) • realHeckeMatrix S n) =
        ∑ n ∈ Finset.Ico 1 P,
          ∑ i, (rawToothBasis (label i) n * c i) •
            realHeckeMatrix S n := by
      apply Finset.sum_congr rfl
      intro n _
      rw [Finset.sum_smul]
    _ = ∑ i, ∑ n ∈ Finset.Ico 1 P,
          (rawToothBasis (label i) n * c i) • realHeckeMatrix S n := by
      rw [Finset.sum_comm]
    _ = ∑ i, c i •
          (∑ n ∈ Finset.Ico 1 P,
            rawToothBasis (label i) n • realHeckeMatrix S n) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro n _
      rw [smul_smul]
      congr 1
      ring
    _ = ∑ i, c i • vHeckeMatrix S (label i).1 (label i).2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← completeHeckeOperator]
      rw [rawToothBasis_completeHeckeOperator_eq_vHeckeMatrix S
        (hprime i) (hpos i) (hlevel i)]

/-- The full fixed linear map from a window to raw Hecke coefficients. -/
def windowToRawHeckeCoefficient (P : ℕ) (label : ι → ℕ × ℕ)
    (w m : ι → ℝ) : (ℝ → ℝ) →ₗ[ℝ] (ℕ → ℝ) :=
  (vToRawHeckeCoefficient label).comp
    ((householderVCoefficient w m).comp (shellEvaluation P label))

/-- Exact complete-wave trace accounting for arbitrary coefficients in the
V basis. The error is the existing arithmetic `vClassError` contraction;
no bound or vanishing of it is assumed here. -/
theorem normalized_completeV_trace_eq_mass_add_error
    {H P : ℕ} (S : InvolutedHeckeTower H P)
    (label : ι → ℕ × ℕ) (c : ι → ℝ)
    (hinj : Function.Injective label)
    (hprime : ∀ i, (label i).1.Prime)
    (hpos : ∀ i, 1 ≤ (label i).2)
    (hlevel : ∀ i, (label i).1 ^ (label i).2 < P) :
    (12 / ((P : ℝ) - 1)) * Matrix.trace
      (completeHeckeOperator S (Finset.Ico 1 P) (vToRawHeckeCoefficient label c) *
       completeHeckeOperator S (Finset.Ico 1 P) (vToRawHeckeCoefficient label c)) =
      (∑ i, vMassNorm (label i) * c i ^ 2) +
      ∑ i, ∑ j, c i * c j *
        vClassError S (label i).1 (label j).1 (label i).2 (label j).2 := by
  have hmass : (∑ i, ∑ j, c i * c j *
      (massInnerVAll (label i).1 (label j).1 (label i).2 (label j).2 : ℝ)) =
      ∑ i, vMassNorm (label i) * c i ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · rw [massInnerVAll_self (hprime i) (hpos i)]
      push_cast
      unfold vMassNorm
      ring
    · intro j _ hji
      have hpairs : ((label i).1, (label i).2) ≠
          ((label j).1, (label j).2) := by
        simpa only [Prod.mk.eta] using (fun h => hji (hinj h).symm)
      rw [massInnerVAll_zero_of_pair_ne (hprime i) (hprime j)
        (hpos i) (hpos j) hpairs]
      simp
    · simp
  rw [completeHeckeOperator_vToRaw_eq_vWave S label c hprime hpos hlevel]
  have htrace : Matrix.trace
      ((∑ i, c i • vHeckeMatrix S (label i).1 (label i).2) *
       (∑ i, c i • vHeckeMatrix S (label i).1 (label i).2)) =
      ∑ i, ∑ j, c i * c j *
        vTraceProduct S (label i).1 (label j).1 (label i).2 (label j).2 := by
    rw [Finset.sum_mul_sum]
    simp only [Matrix.trace_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.trace_smul, ← vTraceProduct_eq_trace_mul]
    simp only [smul_eq_mul]
    ring
  rw [htrace, Finset.mul_sum]
  calc
    _ = ∑ i, ∑ j,
        (c i * c j *
          (massInnerVAll (label i).1 (label j).1 (label i).2 (label j).2 : ℝ) +
         c i * c j *
          vClassError S (label i).1 (label j).1 (label i).2 (label j).2) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      have h := normalized_vTraceProduct_eq_mass_add_error S
        (label i).1 (label j).1 (label i).2 (label j).2
      calc
        _ = c i * c j *
            ((12 / ((P : ℝ) - 1)) *
              vTraceProduct S (label i).1 (label j).1 (label i).2 (label j).2) := by ring
        _ = _ := by rw [h]; ring
    _ = _ := by simp_rw [Finset.sum_add_distrib]; rw [hmass]

/-- The Householder map now joins directly to the actual complete Hecke
trace: its mass term is half the horizon covariance, and the entire remaining
term is one explicit cross-tooth class-error contraction. -/
theorem normalized_householder_trace_eq_covariance_add_error
    {H P : ℕ} (S : InvolutedHeckeTower H P)
    (label : ι → ℕ × ℕ) (w f : ι → ℝ)
    (hinj : Function.Injective label)
    (hprime : ∀ i, (label i).1.Prime)
    (hpos : ∀ i, 1 ≤ (label i).2)
    (hlevel : ∀ i, (label i).1 ^ (label i).2 < P)
    (hw : ∀ i, 0 ≤ w i) :
    let c := householderVCoefficient w (fun i => vMassNorm (label i)) f
    (12 / ((P : ℝ) - 1)) * Matrix.trace
      (completeHeckeOperator S (Finset.Ico 1 P) (vToRawHeckeCoefficient label c) *
       completeHeckeOperator S (Finset.Ico 1 P) (vToRawHeckeCoefficient label c)) =
      (1 / 2 : ℝ) * totalMass w *
        (∑ i, w i * (f i - weightedMean w f) ^ 2) +
      ∑ i, ∑ j, c i * c j *
        vClassError S (label i).1 (label j).1 (label i).2 (label j).2 := by
  dsimp only
  rw [normalized_completeV_trace_eq_mass_add_error S label _ hinj hprime hpos hlevel,
    householderVCoefficient_massNorm_eq_half_covariance w
      (fun i => vMassNorm (label i)) f
      (Finset.sum_nonneg (fun i _ => hw i)) hw
      (fun i => vMassNorm_pos (hprime i) (hpos i))]

/-! ## Canonical moving prime-power support -/

def lowerPrimePowerLabels (P : ℕ) (R : ℝ) : Finset (ℕ × ℕ) :=
  (primePowerLabels P).filter fun qa =>
    horizonDistance P (qa.1 ^ qa.2) ≤ R

def lowerShellWeight (P : ℕ) (R epsilon : ℝ)
    (qa : lowerPrimePowerLabels P R) : ℝ :=
  compactHorizonMass P (qa.1.1 ^ qa.1.2)
    (lowerPolyaProfile R epsilon)

def vMass (qa : ℕ × ℕ) : ℝ :=
  (qa.1 : ℝ) ^ (qa.2 - 1) + (qa.1 : ℝ) ^ qa.2

/-- An explicit, window-linear candidate for the `coefficient` field in
`ClippedGlobalClose`.  The two cofinal comparisons remain unproved. -/
def canonicalLowerWindowCoefficient (P : ℕ) (R epsilon : ℝ) :
    (ℝ → ℝ) →ₗ[ℝ] (ℕ → ℝ) :=
  windowToRawHeckeCoefficient P
    (fun qa : lowerPrimePowerLabels P R => qa.1)
    (lowerShellWeight P R epsilon)
    (fun qa : lowerPrimePowerLabels P R => vMass qa.1)

/-- A trace of a Brandt operator scales with class number.  The exact
Eichler/Petersson mass normalization is `12/(P-1)`, so its square root must
be applied to the *linear coefficient map* before either trace square. -/
def brandtTraceAmplitude (P : ℕ) : ℝ :=
  Real.sqrt (12 / ((P : ℝ) - 1))

theorem brandtTraceAmplitude_sq {P : ℕ} (hP : 1 < P) :
    brandtTraceAmplitude P ^ 2 = 12 / ((P : ℝ) - 1) := by
  unfold brandtTraceAmplitude
  apply Real.sq_sqrt
  have hP' : (1 : ℝ) < P := by exact_mod_cast hP
  exact div_nonneg (by norm_num) (sub_nonneg.mpr hP'.le)

def normalizedCanonicalLowerWindowCoefficient (P : ℕ)
    (R epsilon : ℝ) : (ℝ → ℝ) →ₗ[ℝ] (ℕ → ℝ) :=
  brandtTraceAmplitude P • canonicalLowerWindowCoefficient P R epsilon

theorem normalizedCanonicalLowerWindowCoefficient_apply
    (P : ℕ) (R epsilon : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    normalizedCanonicalLowerWindowCoefficient P R epsilon f n =
      brandtTraceAmplitude P *
        canonicalLowerWindowCoefficient P R epsilon f n := by
  simp [normalizedCanonicalLowerWindowCoefficient]

/-- The explicit candidate uses every lower-horizon prime-power V tooth in
one complete Hecke operator.  This is the finite operator that the clipped
global close evaluates; no prime-power or lower-order subtraction is lost. -/
theorem canonicalLowerWindowCoefficient_wave_eq_vWave
    {H P : ℕ} (S : InvolutedHeckeTower H P)
    (R epsilon : ℝ) (f : ℝ → ℝ) :
    completeHeckeOperator S (Finset.Ico 1 P)
      (canonicalLowerWindowCoefficient P R epsilon f) =
      ∑ qa : lowerPrimePowerLabels P R,
        (householderVCoefficient
          (lowerShellWeight P R epsilon)
          (fun qa : lowerPrimePowerLabels P R => vMass qa.1)
          (shellEvaluation P (fun qa : lowerPrimePowerLabels P R => qa.1) f)) qa •
          vHeckeMatrix S qa.1.1 qa.1.2 := by
  let label : lowerPrimePowerLabels P R → ℕ × ℕ := fun qa => qa.1
  let c := householderVCoefficient
    (lowerShellWeight P R epsilon)
    (fun qa : lowerPrimePowerLabels P R => vMass qa.1)
    (shellEvaluation P label f)
  have hprime : ∀ qa : lowerPrimePowerLabels P R, (label qa).1.Prime := by
    intro qa
    exact (mem_primePowerLabels_iff.mp
      (Finset.mem_filter.mp qa.property).1).2.2.1
  have hpos : ∀ qa : lowerPrimePowerLabels P R, 1 ≤ (label qa).2 := by
    intro qa
    exact (mem_primePowerLabels_iff.mp
      (Finset.mem_filter.mp qa.property).1).2.2.2.1
  have hlevel : ∀ qa : lowerPrimePowerLabels P R,
      (label qa).1 ^ (label qa).2 < P := by
    intro qa
    exact (mem_primePowerLabels_iff.mp
      (Finset.mem_filter.mp qa.property).1).2.2.2.2
  change completeHeckeOperator S (Finset.Ico 1 P)
      (vToRawHeckeCoefficient label c) =
    ∑ qa, c qa • vHeckeMatrix S (label qa).1 (label qa).2
  exact completeHeckeOperator_vToRaw_eq_vWave S label c hprime hpos hlevel

end

end RHClose.HouseholderHorizonLift

#print axioms RHClose.HouseholderHorizonLift.centeredInput
#print axioms RHClose.HouseholderHorizonLift.massDirection_dot_centeredInput_zero
#print axioms RHClose.HouseholderHorizonLift.massDirection_dot_householderCentered_zero
#print axioms RHClose.HouseholderHorizonLift.householderMatrix_sq
#print axioms RHClose.HouseholderHorizonLift.householderMatrix_preserves_dotProduct
#print axioms RHClose.HouseholderHorizonLift.householderMatrix_maps_massDirection
#print axioms RHClose.HouseholderHorizonLift.householderVCoefficient
#print axioms RHClose.HouseholderHorizonLift.householderVCoefficient_massNorm_eq_half_covariance
#print axioms RHClose.HouseholderHorizonLift.householderVCoefficient_photon_zero
#print axioms RHClose.HouseholderHorizonLift.rawToothBasis_completeHeckeOperator_eq_vHeckeMatrix
#print axioms RHClose.HouseholderHorizonLift.completeHeckeOperator_vToRaw_eq_vWave
#print axioms RHClose.HouseholderHorizonLift.windowToRawHeckeCoefficient
#print axioms RHClose.HouseholderHorizonLift.normalized_completeV_trace_eq_mass_add_error
#print axioms RHClose.HouseholderHorizonLift.normalized_householder_trace_eq_covariance_add_error
#print axioms RHClose.HouseholderHorizonLift.canonicalLowerWindowCoefficient
#print axioms RHClose.HouseholderHorizonLift.brandtTraceAmplitude_sq
#print axioms RHClose.HouseholderHorizonLift.normalizedCanonicalLowerWindowCoefficient
#print axioms RHClose.HouseholderHorizonLift.normalizedCanonicalLowerWindowCoefficient_apply
#print axioms RHClose.HouseholderHorizonLift.canonicalLowerWindowCoefficient_wave_eq_vWave
