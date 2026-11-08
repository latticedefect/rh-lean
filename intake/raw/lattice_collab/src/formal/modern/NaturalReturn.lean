import SphereMeasure
import CollisionNormalization
import PhysicalLifts
import ClockNonvanishing

namespace DesertOctavian
open MeasureTheory
open scoped BigOperators

section FiniteReturn
variable {ι : Type*} [Fintype ι]

noncomputable def rotationSum
    (R : ι → ClockEuclidean ≃ₗᵢ[ℝ] ClockEuclidean) (f : ClockSphere → ℂ)
    (y : ClockSphere) : ℂ := ∑ i, f (sphereRotation (R i) y)

omit [Fintype ι] in
theorem rotation_pair_integrable
    (R : ι → ClockEuclidean ≃ₗᵢ[ℝ] ClockEuclidean) {f : ClockSphere → ℂ}
    (hf : Measurable f) (hb : ∀ y, ‖f y‖ ≤ 1) (i j : ι) :
    Integrable (fun y => (starRingEnd ℂ) (f (sphereRotation (R i) y)) *
      f (sphereRotation (R j) y)) sphereMeasure := by
  apply integrable_of_norm_le_one
  · exact (Complex.continuous_conj.measurable.comp
      (hf.comp (sphereRotation (R i)).measurable)).mul
      (hf.comp (sphereRotation (R j)).measurable)
  · intro y
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_mul (hb _) (hb _) (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem integral_rotationSum_square
    (R : ι → ClockEuclidean ≃ₗᵢ[ℝ] ClockEuclidean) {f : ClockSphere → ℂ}
    (hf : Measurable f) (hb : ∀ y, ‖f y‖ ≤ 1) :
    (∫ y, (starRingEnd ℂ) (rotationSum R f y) * rotationSum R f y ∂sphereMeasure) =
      ∑ i, ∑ j, ∫ y, (starRingEnd ℂ) (f (sphereRotation (R i) y)) *
        f (sphereRotation (R j) y) ∂sphereMeasure := by
  have hp (y : ClockSphere) :
      (starRingEnd ℂ) (rotationSum R f y) * rotationSum R f y =
        ∑ i, ∑ j, (starRingEnd ℂ) (f (sphereRotation (R i) y)) * f (sphereRotation (R j) y) := by
    unfold rotationSum
    rw [map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
  simp_rw [hp]
  rw [integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro i _
    exact integral_finset_sum _ (fun j _ => rotation_pair_integrable R hf hb i j)
  · intro i _
    exact integrable_finset_sum _ (fun j _ => rotation_pair_integrable R hf hb i j)

theorem finite_double_return_eq_square
    (R : ι → ClockEuclidean ≃ₗᵢ[ℝ] ClockEuclidean)
    (inverseIndex : Equiv.Perm ι) (hinverse : ∀ i, R (inverseIndex i) = (R i).symm)
    {f : ClockSphere → ℂ} (hf : Measurable f) (hb : ∀ y, ‖f y‖ ≤ 1) :
    (∑ i, ∑ j, ∫ y, (starRingEnd ℂ) (f y) *
      f (sphereRotation (R j) (sphereRotation (R i) y)) ∂sphereMeasure) =
      ∫ y, (starRingEnd ℂ) (rotationSum R f y) * rotationSum R f y ∂sphereMeasure := by
  rw [integral_rotationSum_square R hf hb]
  calc
    _ = ∑ i, ∑ j, ∫ y, (starRingEnd ℂ) (f (sphereRotation (R (inverseIndex i)) y)) *
        f (sphereRotation (R j) y) ∂sphereMeasure := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [hinverse i]
      exact rotation_correlation_change (R i) f (fun y => f (sphereRotation (R j) y))
    _ = _ := Equiv.sum_comp inverseIndex
      (fun i => ∑ j, ∫ y, (starRingEnd ℂ) (f (sphereRotation (R i) y)) *
        f (sphereRotation (R j) y) ∂sphereMeasure)

noncomputable def normalizedRotationSum
    (R : ι → ClockEuclidean ≃ₗᵢ[ℝ] ClockEuclidean) (f : ClockSphere → ℂ)
    (y : ClockSphere) : ℂ :=
  (((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) * rotationSum R f y

noncomputable def rotationAmplitude
    (R : ι → ClockEuclidean ≃ₗᵢ[ℝ] ClockEuclidean) (f : ClockSphere → ℂ) : ℝ :=
  ∫ y, Complex.normSq (normalizedRotationSum R f y) ∂sphereMeasure

theorem rotationAmplitude_nonneg
    (R : ι → ClockEuclidean ≃ₗᵢ[ℝ] ClockEuclidean) (f : ClockSphere → ℂ) :
    0 ≤ rotationAmplitude R f :=
  integral_nonneg (fun _ => Complex.normSq_nonneg _)

theorem rotationAmplitude_eq_integral
    (R : ι → ClockEuclidean ≃ₗᵢ[ℝ] ClockEuclidean) (f : ClockSphere → ℂ) :
    (rotationAmplitude R f : ℂ) = (Fintype.card ι : ℂ)⁻¹ *
      ∫ y, (starRingEnd ℂ) (rotationSum R f y) * rotationSum R f y ∂sphereMeasure := by
  have hc : ((((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ)) ^ 2 =
      (Fintype.card ι : ℂ)⁻¹ := by
    rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    simp
  unfold rotationAmplitude
  rw [← integral_complex_ofReal]
  simp_rw [Complex.normSq_eq_conj_mul_self, normalizedRotationSum, map_mul,
    Complex.conj_ofReal]
  have hp (y : ClockSphere) :
      ((((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (rotationSum R f y)) *
      ((((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) * rotationSum R f y) =
        (Fintype.card ι : ℂ)⁻¹ * ((starRingEnd ℂ) (rotationSum R f y) * rotationSum R f y) := by
    rw [← hc]
    ring
  simp_rw [hp]
  exact integral_const_mul _ _

theorem normalized_double_return_eq_amplitude
    (R : ι → ClockEuclidean ≃ₗᵢ[ℝ] ClockEuclidean)
    (inverseIndex : Equiv.Perm ι) (hinverse : ∀ i, R (inverseIndex i) = (R i).symm)
    {f : ClockSphere → ℂ} (hf : Measurable f) (hb : ∀ y, ‖f y‖ ≤ 1) :
    (Fintype.card ι : ℂ)⁻¹ *
      (∑ i, ∑ j, ∫ y, (starRingEnd ℂ) (f y) *
        f (sphereRotation (R j) (sphereRotation (R i) y)) ∂sphereMeasure) =
      (rotationAmplitude R f : ℂ) := by
  rw [finite_double_return_eq_square R inverseIndex hinverse hf hb,
    rotationAmplitude_eq_integral]


end FiniteReturn


abbrev ShellIndex (n : ℕ) := {k : VecZ // k ∈ shell n}

instance shellIndex_nonempty (n : ℕ) : Nonempty (ShellIndex n) := by
  obtain ⟨k, hk⟩ := shell_nonempty n
  exact ⟨⟨k, hk⟩⟩

noncomputable def shellRotation (n : ℕ) (hn : 1 ≤ n) (k : ShellIndex n) :
    ClockEuclidean ≃ₗᵢ[ℝ] ClockEuclidean :=
  clockRotation (castZ k.1) (castZ_norm_pos hn k.2)

theorem shellRotation_inverse (n : ℕ) (hn : 1 ≤ n) (k : ShellIndex n) :
    shellRotation n hn (shellConjEquiv n k) = (shellRotation n hn k).symm := by
  apply LinearIsometryEquiv.ext
  intro y
  change weigh (leftRotate (castZ (conjZ k.1)) (unweigh y)) =
    weigh (leftRotate (octConj (castZ k.1)) (unweigh y))
  rw [castZ_conjZ]

noncomputable def shellOperator (n : ℕ) (hn : 1 ≤ n) (t : ℝ) : ClockSphere → ℂ :=
  normalizedRotationSum (shellRotation n hn) (sphereClock t)

noncomputable def shellAmplitude (n : ℕ) (hn : 1 ≤ n) (t : ℝ) : ℝ :=
  rotationAmplitude (shellRotation n hn) (sphereClock t)

theorem shellAmplitude_nonneg (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    0 ≤ shellAmplitude n hn t := rotationAmplitude_nonneg _ _

theorem actual_shell_double_return_eq_amplitude (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    ((shell n).card : ℂ)⁻¹ *
      (∑ i : ShellIndex n, ∑ j : ShellIndex n,
        ∫ y, (starRingEnd ℂ) (sphereClock t y) *
          sphereClock t (sphereRotation (shellRotation n hn j)
            (sphereRotation (shellRotation n hn i) y)) ∂sphereMeasure) =
      (shellAmplitude n hn t : ℂ) := by
  simpa only [shellAmplitude, Fintype.card_coe] using
    normalized_double_return_eq_amplitude (shellRotation n hn) (shellConjEquiv n)
      (shellRotation_inverse n hn) (sphereClock_measurable t) (fun y => by simp)


theorem sphereClock_eq_coordinatePhase (t : ℝ) (y : ClockSphere) :
    sphereClock t y = coordinatePhase t (unweigh y) := rfl

theorem sphereClock_inv (t : ℝ) (y : ClockSphere) :
    (sphereClock t y)⁻¹ = (starRingEnd ℂ) (sphereClock t y) := by
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, sphereClock_norm]
  simp

theorem unweigh_shellRotation (n : ℕ) (hn : 1 ≤ n) (k : ShellIndex n) (y : ClockSphere) :
    unweigh (sphereRotation (shellRotation n hn k) y) =
      leftRotate (physicalVec k.1) (unweigh y) := by
  change unweigh (clockRotation (castZ k.1) (castZ_norm_pos hn k.2) y) = _
  rw [← physicalVec_clockRotation hn k.2]
  exact unweigh_clockRotation _ _ _

noncomputable def physicalEndpoint {n : ℕ} (i j : ShellIndex n) (y : ClockSphere) : VecR :=
  star (physicalVec j.1) (star (physicalVec i.1) (unweigh y))

theorem physicalEndpoint_eq_radial (n : ℕ) (hn : 1 ≤ n)
    (i j : ShellIndex n) (y : ClockSphere) :
    physicalEndpoint i j y = (n : ℝ) •
      unweigh (sphereRotation (shellRotation n hn j)
        (sphereRotation (shellRotation n hn i) y)) := by
  rw [unweigh_shellRotation, unweigh_shellRotation]
  exact two_step_radial_identity _ _ _ _ (physicalVec_norm_shell j.2)
    (physicalVec_norm_shell i.2) (by exact_mod_cast (show 0<n by omega))

theorem physicalEndpoint_ae_ne_zero (n : ℕ) (hn : 1 ≤ n) (i j : ShellIndex n) :
    ∀ᵐ y ∂sphereMeasure, fieldNormPoly (physicalEndpoint i j y) ≠ 0 := by
  have hj := (sphereRotation_measurePreserving (shellRotation n hn j)).quasiMeasurePreserving.ae
    sphereFieldNorm_ae_ne_zero
  have hij := (sphereRotation_measurePreserving (shellRotation n hn i)).quasiMeasurePreserving.ae hj
  filter_upwards [hij] with y hy
  rw [physicalEndpoint_eq_radial n hn, fieldNormPoly_smul]
  exact mul_ne_zero (pow_ne_zero 8 (by exact_mod_cast (show n≠0 by omega))) hy

theorem physicalEndpoint_phase_ae (n : ℕ) (hn : 1 ≤ n) (t : ℝ) (i j : ShellIndex n) :
    ∀ᵐ y ∂sphereMeasure,
      coordinatePhase t (physicalEndpoint i j y) =
        Complex.exp (Complex.I * ((-t*Real.log n : ℝ) : ℂ)) *
          sphereClock t (sphereRotation (shellRotation n hn j)
            (sphereRotation (shellRotation n hn i) y)) := by
  filter_upwards [physicalEndpoint_ae_ne_zero n hn i j] with y hy
  rw [sphereClock_eq_coordinatePhase, unweigh_shellRotation, unweigh_shellRotation]
  exact coordinatePhase_two_step t _ _ _ (n:ℝ) (physicalVec_norm_shell j.2)
    (physicalVec_norm_shell i.2) (by exact_mod_cast (show 0<n by omega)) hy

theorem fullPathReturn_eq (n : ℕ) (hn : 1 ≤ n) (t : ℝ) (i j : ShellIndex n) :
    (∫ y, coordinatePhase t (physicalEndpoint i j y) / coordinatePhase t (unweigh y)
        ∂sphereMeasure) =
      Complex.exp (Complex.I * ((-t*Real.log n : ℝ) : ℂ)) *
        ∫ y, (starRingEnd ℂ) (sphereClock t y) *
          sphereClock t (sphereRotation (shellRotation n hn j)
            (sphereRotation (shellRotation n hn i) y)) ∂sphereMeasure := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [physicalEndpoint_phase_ae n hn t i j] with y hy
  rw [hy, ← sphereClock_eq_coordinatePhase, div_eq_mul_inv, sphereClock_inv]
  ring

/-- The actual eighth-root clock ratio, summed over every ordered pair in the complete shell. -/
noncomputable def fullShellReturn (n : ℕ) (t : ℝ) : ℂ :=
  ((shell n).card : ℂ)⁻¹ *
    ∑ i : ShellIndex n, ∑ j : ShellIndex n,
      ∫ y, coordinatePhase t (physicalEndpoint i j y) / coordinatePhase t (unweigh y)
        ∂sphereMeasure

/-- Exact actual-clock carrier, with no amplitude estimate as an assumption. -/
theorem fullShellReturn_eq (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    fullShellReturn n t =
      Complex.exp (Complex.I * ((-t*Real.log n : ℝ) : ℂ)) * (shellAmplitude n hn t : ℂ) := by
  unfold fullShellReturn
  simp_rw [fullPathReturn_eq n hn t]
  rw [← actual_shell_double_return_eq_amplitude n hn t]
  simp_rw [← Finset.mul_sum]
  ring


theorem coordinatePhase_div_eq_normRatio (t : ℝ) (x y : VecR)
    (hx : fieldNormPoly x ≠ 0) (hy : fieldNormPoly y ≠ 0) :
    coordinatePhase t x / coordinatePhase t y =
      Complex.exp (Complex.I * ((-(t/8)*Real.log (fieldNormPoly x / fieldNormPoly y) : ℝ) : ℂ)) := by
  unfold coordinatePhase
  rw [← Complex.exp_sub, Real.log_div hx hy]
  congr 1
  push_cast
  ring

/-- The literal full-field-norm ratio clock from the analytic return construction. -/
noncomputable def fullNormRatioReturn (n : ℕ) (t : ℝ) : ℂ :=
  ((shell n).card : ℂ)⁻¹ *
    ∑ i : ShellIndex n, ∑ j : ShellIndex n,
      ∫ y, Complex.exp (Complex.I *
        ((-(t/8)*Real.log (fieldNormPoly (physicalEndpoint i j y) / sphereFieldNorm y) : ℝ) : ℂ))
        ∂sphereMeasure

theorem fullNormRatioReturn_eq_fullShellReturn (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    fullNormRatioReturn n t = fullShellReturn n t := by
  unfold fullNormRatioReturn fullShellReturn
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply integral_congr_ae
  filter_upwards [physicalEndpoint_ae_ne_zero n hn i j, sphereFieldNorm_ae_ne_zero] with y hnum hden
  exact (coordinatePhase_div_eq_normRatio t (physicalEndpoint i j y) (unweigh y) hnum hden).symm

/-- Full natural-return identity on the literal norm ratio, with no amplitude hypothesis. -/
theorem fullNormRatioReturn_eq (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    fullNormRatioReturn n t =
      Complex.exp (Complex.I * ((-t*Real.log n : ℝ) : ℂ)) * (shellAmplitude n hn t : ℂ) := by
  rw [fullNormRatioReturn_eq_fullShellReturn n hn t, fullShellReturn_eq n hn t]


theorem shellOperator_measurable (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    Measurable (shellOperator n hn t) := by
  unfold shellOperator normalizedRotationSum rotationSum
  apply Measurable.const_mul
  exact Finset.measurable_sum _ (fun i _ =>
    (sphereClock_measurable t).comp (sphereRotation (shellRotation n hn i)).measurable)

theorem shellOperator_normSq_integrable (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    Integrable (fun y => Complex.normSq (shellOperator n hn t y)) sphereMeasure := by
  let c : ℂ := (((Real.sqrt (Fintype.card (ShellIndex n)))⁻¹ : ℝ) : ℂ)
  let M : ℝ := ‖c‖ * (Fintype.card (ShellIndex n) : ℝ)
  have hb (y : ClockSphere) : ‖shellOperator n hn t y‖ ≤ M := by
    have hs : ‖rotationSum (shellRotation n hn) (sphereClock t) y‖ ≤
        (Fintype.card (ShellIndex n) : ℝ) := by
      unfold rotationSum
      calc
        _ ≤ ∑ i : ShellIndex n, ‖sphereClock t (sphereRotation (shellRotation n hn i) y)‖ :=
          norm_sum_le _ _
        _ = _ := by simp only [sphereClock_norm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    change ‖c * rotationSum (shellRotation n hn) (sphereClock t) y‖ ≤ M
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hs (norm_nonneg _)
  apply (integrable_const (M^2)).mono'
    (Complex.continuous_normSq.measurable.comp (shellOperator_measurable n hn t)).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro y
  change ‖Complex.normSq (shellOperator n hn t y)‖ ≤ M^2
  rw [Real.norm_eq_abs, abs_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (hb y) 2

theorem fullNormRatioReturn_zero (n : ℕ) :
    fullNormRatioReturn n 0 = ((shell n).card : ℂ) := by
  have hc : ((shell n).card : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (shell_card_pos n))
  simp [fullNormRatioReturn, nsmul_eq_mul, hc]

theorem shellAmplitude_zero (n : ℕ) (hn : 1 ≤ n) :
    shellAmplitude n hn 0 = ((shell n).card : ℝ) := by
  have h := fullNormRatioReturn_eq n hn 0
  rw [fullNormRatioReturn_zero] at h
  norm_num at h
  exact_mod_cast h.symm


theorem physicalEndpoint_continuous {n : ℕ} (i j : ShellIndex n) :
    Continuous (physicalEndpoint i j) := by
  have hu : Continuous (fun y : ClockSphere => unweigh y) := by
    unfold unweigh
    fun_prop
  exact (leftLinear (physicalVec j.1)).continuous_of_finiteDimensional.comp
    ((leftLinear (physicalVec i.1)).continuous_of_finiteDimensional.comp hu)

/-- Every literal full-norm ratio integrand is an actual integrable unit phase. -/
theorem fullNormRatioPath_integrable (n : ℕ) (t : ℝ) (i j : ShellIndex n) :
    Integrable (fun y => Complex.exp (Complex.I *
      ((-(t/8)*Real.log (fieldNormPoly (physicalEndpoint i j y) / sphereFieldNorm y) : ℝ) : ℂ)))
      sphereMeasure := by
  have hm : Measurable (fun y => fieldNormPoly (physicalEndpoint i j y) / sphereFieldNorm y) :=
    (continuous_fieldNormPoly.comp (physicalEndpoint_continuous i j)).measurable.div
      sphereFieldNorm_continuous.measurable
  exact phaseClock_integrable hm t


end DesertOctavian

#print axioms DesertOctavian.actual_shell_double_return_eq_amplitude
#print axioms DesertOctavian.shellAmplitude_nonneg

#print axioms DesertOctavian.physicalEndpoint_ae_ne_zero
#print axioms DesertOctavian.fullShellReturn_eq

#print axioms DesertOctavian.fullNormRatioReturn_eq

#print axioms DesertOctavian.shellOperator_normSq_integrable
#print axioms DesertOctavian.fullNormRatioReturn_zero
#print axioms DesertOctavian.shellAmplitude_zero

#print axioms DesertOctavian.fullNormRatioPath_integrable
