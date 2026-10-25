import OAI.Bridge.LowPhotonCauchy
import OAI.Bridge.PaymentPhoton
import OAI.NumberTheory.DirichletL.Detector.LowTupleGram

/-!
# The photon split over time, woven into OpenAI's low chain (2026-10-23)

OpenAI bounds its low integrand pointwise in the time variable `v` (Cauchy–Schwarz per `v`,
`lowSeparatedIntegrand_actual_energies`) and then integrates (`lowSeparatedIntegral_actual_gram`). The exceptional
Gram block is indefinite at fixed time (`LowPhotonBound`, correction), so the photon cannot pay there. Over time it
can: the kernel becomes PSD/negative with a fast-decaying positive spectrum (side notes `euler_half/kernel_time*`).

So the split goes after the time integral. The time-integrated amplitude is
`Ã_σ(m) = ∫ dv mellin W₀(iv) · w(m, v) · A_σ(m, v)` (`timeAmp`), and exactly
`∫ dv (OpenAI's low integrand) = Σ_σ ⟪Ã_σ, B_σ⟫_{ℓ²(R)}` (`integral_eq_sum_timeInner`), on OpenAI's own row set
`R = lowNumeratorRows`. One photon split per `σ`, after the integral, gives the analogue of OpenAI's
`lowSeparatedIntegral_actual_gram` **without the `P^{1/6}`** (`lowSeparatedIntegral_photon`).

Named open input (the only one in this file): `photon_time_split`. It asks for a photon family per ray class (a few
vectors per exceptional class) that carries `Ã`'s exceptional energy over time, and carries at most a `P^{−1/6}`
share of OpenAI's rows (κ ≥ b/6).
-/

namespace OAI

noncomputable section
open scoped InnerProductSpace ComplexConjugate Classical ContDiff
open MeasureTheory

namespace Bridge.LowPhotonTime
open SevenEighths SevenEighths.ProbePhysical Bridge.GramPhotonSplit Bridge.LowPhotonCauchy RayFourExpansion
open CanonicalQuadraticSieve CompletedGauss
local notation "O" => ActualEisensteinCubic.O
local notation "Id" => Ideal O

/-! ## 1. The time-integrated amplitude -/

/-- OpenAI's row set for the low pairing at scales `X, Y`. -/
abbrev rowSet (C : CalibrationData) (a₀ b₀ : ℝ) (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (X Y : ℝ) (hX : 0 < X)
    (hY : 0 < Y) : Finset O :=
  lowNumeratorRows a₀ b₀ ha₀ hb₀ (lowPhysicalScale C X Y) (lowPhysicalScale_pos C X Y hX hY)

/-- **The time-integrated amplitude** `Ã_σ(m) = ∫ mellin W₀(iv) · w(m, v) · A_σ(m, v) dv`. -/
def timeAmp (C : CalibrationData) (W0 W1 : ℝ → ℂ) (a₀ b₀ X Y : ℝ) (σ : RayRing) (m : O) : ℂ :=
  ∫ v : ℝ, mellin W0 ((v : ℂ) * Complex.I) * lowNumeratorWeight C (lowOuterCutoff a₀ b₀) X Y m v *
    lowRayAmplitude C W1 Y σ m v

/-- `Ã_σ` as a vector of `ℓ²(R)` (conjugated, so the pairing with a row is bilinear). -/
def timeVec (C : CalibrationData) (W0 W1 : ℝ → ℂ) (a₀ b₀ X Y : ℝ) (R : Finset O) (σ : RayRing) :
    EuclideanSpace ℂ R :=
  WithLp.toLp 2 fun m : R => conj (timeAmp C W0 W1 a₀ b₀ X Y σ m)

theorem inner_timeVec_rowVec (C : CalibrationData) (W0 W1 : ℝ → ℂ) (a₀ b₀ X Y : ℝ) (R : Finset O)
    (B : RayRing → O → ℂ) (σ : RayRing) :
    ⟪timeVec C W0 W1 a₀ b₀ X Y R σ, rowVec R B σ⟫_ℂ = ∑ m ∈ R, timeAmp C W0 W1 a₀ b₀ X Y σ m * B σ m := by
  rw [PiLp.inner_apply]
  simp only [timeVec, rowVec, RCLike.inner_apply, Complex.conj_conj]
  rw [← Finset.sum_coe_sort R]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [mul_comm]

lemma timeIntegrand_integrable (C : CalibrationData) (W0 W1 : ℝ → ℂ) (a₀ b₀ : ℝ) (ha₀ : 0 < a₀)
    (a0 b0 : ℝ) (ha0 : 0 < a0) (hW0 : Function.support W0 ⊆ Set.Icc a0 b0) (hW0s : ContDiff ℝ ∞ W0)
    (hW1c : HasCompactSupport W1) (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) (σ : RayRing) (m : O) :
    Integrable (fun v : ℝ => mellin W0 ((v : ℂ) * Complex.I) *
      lowNumeratorWeight C (lowOuterCutoff a₀ b₀) X Y m v * lowRayAmplitude C W1 Y σ m v) := by
  obtain ⟨F, hF⟩ := lowRayAmplitude_eq_finite C W1 hW1c Y hY
  have hΩ0 : lowOuterCutoff a₀ b₀ 0 = 0 := lowOuterCutoff_small a₀ b₀ ha₀ 0 (by positivity)
  have he : (fun v : ℝ => mellin W0 ((v : ℂ) * Complex.I) *
      lowNumeratorWeight C (lowOuterCutoff a₀ b₀) X Y m v * lowRayAmplitude C W1 Y σ m v) =
      fun v => ∑ s ∈ F, if physicalIdealRay s = σ then
        lowRowMellinIntegrand C W0 W1 (lowOuterCutoff a₀ b₀) X Y (s, m) v else 0 := by
    funext v
    rw [hF σ m v, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs
    · simp only [lowRowMellinIntegrand, lowNumeratorWeight]
      ring
    · rw [mul_zero]
  rw [he]
  refine integrable_finsetSum _ fun s _ => ?_
  split_ifs
  · exact lowRowMellinIntegrand_integrable C W0 W1 _ a0 b0 ha0 hW0 hW0s hΩ0 X Y hX hY (s, m)
  · exact integrable_zero _ _ _

/-- **Exact: OpenAI's time-integrated low pairing is `Σ_σ ⟪Ã_σ, B_σ⟫`.** -/
theorem integral_eq_sum_timeInner (C : CalibrationData) (W0 W1 : ℝ → ℂ) (a₀ b₀ : ℝ) (ha₀ : 0 < a₀)
    (hb₀ : 0 < b₀) (a0 b0 : ℝ) (ha0 : 0 < a0) (hW0 : Function.support W0 ⊆ Set.Icc a0 b0)
    (hW0s : ContDiff ℝ ∞ W0) (hW1c : HasCompactSupport W1) (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y)
    (B : RayRing → O → ℂ) :
    ∫ v : ℝ, lowSeparatedIntegrand C W0 W1 (lowOuterCutoff a₀ b₀) X Y B v =
      ∑ σ : RayRing, ⟪timeVec C W0 W1 a₀ b₀ X Y (rowSet C a₀ b₀ ha₀ hb₀ X Y hX hY) σ,
        rowVec (rowSet C a₀ b₀ ha₀ hb₀ X Y hX hY) B σ⟫_ℂ := by
  set R := rowSet C a₀ b₀ ha₀ hb₀ X Y hX hY with hRdef
  have hpt : ∀ v : ℝ, lowSeparatedIntegrand C W0 W1 (lowOuterCutoff a₀ b₀) X Y B v =
      ∑ σ : RayRing, ∑ m ∈ R, (mellin W0 ((v : ℂ) * Complex.I) *
        lowNumeratorWeight C (lowOuterCutoff a₀ b₀) X Y m v * lowRayAmplitude C W1 Y σ m v) * B σ m := by
    intro v
    unfold lowSeparatedIntegrand
    have hz : ∀ m ∉ R, lowOuterCutoff a₀ b₀ (elementNorm m / lowPhysicalScale C X Y) * C.residueMonoid m *
        ((elementNorm m / lowPhysicalScale C X Y : ℝ) : ℂ) ^ (-((v : ℂ) * Complex.I)) *
          ∑ σ : RayRing, lowRayAmplitude C W1 Y σ m v * B σ m = 0 := by
      intro m hm
      have h0 : lowOuterCutoff a₀ b₀ (elementNorm m / lowPhysicalScale C X Y) = 0 := by
        simpa only [hRdef, rowSet, lowNumeratorRows_mem, not_not] using hm
      rw [h0, zero_mul, zero_mul, zero_mul]
    rw [tsum_eq_sum hz, Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [lowNumeratorWeight]
    ring
  have hint : ∀ σ : RayRing, ∀ m : O, Integrable (fun v : ℝ => (mellin W0 ((v : ℂ) * Complex.I) *
      lowNumeratorWeight C (lowOuterCutoff a₀ b₀) X Y m v * lowRayAmplitude C W1 Y σ m v) * B σ m) :=
    fun σ m => (timeIntegrand_integrable C W0 W1 a₀ b₀ ha₀ a0 b0 ha0 hW0 hW0s hW1c X Y hX hY σ m).mul_const _
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_finsetSum _ fun σ _ => integrable_finsetSum _ fun m _ => hint σ m]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [integral_finsetSum _ fun m _ => hint σ m, inner_timeVec_rowVec]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_mul_const]
  rfl

/-! ## 2. The full energy of `Ã` over time (Minkowski over `v` with OpenAI's Gram bound) -/

lemma integral_toLp {ι : Type} [Fintype ι] [DecidableEq ι] (f : ℝ → ι → ℂ)
    (hf : ∀ i, Integrable (fun v => f v i)) :
    (∫ v, (WithLp.toLp 2 (f v) : EuclideanSpace ℂ ι)) = WithLp.toLp 2 (fun i => ∫ v, f v i) := by
  have hrep : ∀ v, (WithLp.toLp 2 (f v) : EuclideanSpace ℂ ι) =
      ∑ i, f v i • EuclideanSpace.single i (1 : ℂ) := by
    intro v
    ext j
    simp [Pi.single_apply]
  simp_rw [hrep]
  rw [integral_finsetSum _ (fun i _ => (hf i).smul_const _)]
  simp_rw [integral_smul_const]
  ext j
  simp [Pi.single_apply]

/-- **`‖Ã_σ‖² ≤ K·(Q/Y)(1 + P^{1/6} + P²/Y)Y^δ`**: Minkowski over time with OpenAI's `actual_additive_gram_bound` at
each time and the decay of `mellin W₀` (`low_mellin_sqrt_weight_bound`). -/
theorem timeVec_energy (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) (a b M : ℝ) (ha : 0 < a) (hab : a < b) (hM : 0 ≤ M)
    (W1 : ℝ → ℂ) (hW1c : HasCompactSupport W1) (hW1 : Function.support W1 ⊆ Set.Icc a b)
    (hW1s : ContDiff ℝ ∞ W1) (hWM : ∀ x, ‖W1 x‖ ≤ M) (a₀ b₀ : ℝ) (ha₀ : 0 < a₀) (hb₀ : 0 < b₀)
    (W0 : ℝ → ℂ) (a0 b0 : ℝ) (ha0 : 0 < a0) (hW0 : Function.support W0 ⊆ Set.Icc a0 b0)
    (hW0s : ContDiff ℝ ∞ W0) :
    ∀ (S : Finset Id) (hS : ∀ p ∈ S, p.IsMaximal), fixedBadPrimes ⊆ S →
      ∃ K : ℝ, 0 < K ∧ ∀ (X Y : ℝ) (hX : 0 < X) (hY : 1 ≤ Y) (σ : RayRing),
        1 ≤ Y ^ 2 / lowPhysicalScale (calibrationForSet S hS) X Y →
        ‖timeVec (calibrationForSet S hS) W0 W1 a₀ b₀ X Y
            (rowSet (calibrationForSet S hS) a₀ b₀ ha₀ hb₀ X Y hX (lt_of_lt_of_le zero_lt_one hY)) σ‖ ^ 2 ≤
          K * ((lowPhysicalScale (calibrationForSet S hS) X Y / Y) *
            (1 + (Y ^ 2 / lowPhysicalScale (calibrationForSet S hS) X Y) ^ (1 / 6 : ℝ) +
              (Y ^ 2 / lowPhysicalScale (calibrationForSet S hS) X Y) ^ 2 / Y) * Y ^ δ) := by
  obtain ⟨J, hgram⟩ := ProbeGramCommon.actual_additive_gram_bound δ hδ hδ1 a b M ha hab hM
    W1 hW1c hW1 hW1s hWM
  obtain ⟨CM, hCM, hmel⟩ := low_mellin_sqrt_weight_bound W0 a0 b0 ha0 hW0 hW0s J
  intro S hS hbad
  obtain ⟨K, hK, hgram⟩ := hgram S hS hbad (lowGaussMajorant a₀ b₀ ha₀ hb₀)
  refine ⟨K * CM ^ 2 * Real.pi ^ 2, by positivity, ?_⟩
  intro X Y hX hY σ hP
  have hy : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  set C := calibrationForSet S hS
  set Q := lowPhysicalScale C X Y with hQdef
  have hQ : 0 < Q := lowPhysicalScale_pos _ X Y hX hy
  set R := rowSet C a₀ b₀ ha₀ hb₀ X Y hX hy with hRdef
  set F := (Q / Y) * (1 + (Y ^ 2 / Q) ^ (1 / 6 : ℝ) + (Y ^ 2 / Q) ^ 2 / Y) * Y ^ δ with hF
  have hF0 : 0 ≤ F := by rw [hF]; positivity
  set f : ℝ → R → ℂ := fun v m => conj (mellin W0 ((v : ℂ) * Complex.I) *
    lowNumeratorWeight C (lowOuterCutoff a₀ b₀) X Y m v * lowRayAmplitude C W1 Y σ m v) with hfdef
  have hfint : ∀ m : R, Integrable (fun v => f v m) := fun m =>
    Complex.conjCLE.toContinuousLinearMap.integrable_comp
      (timeIntegrand_integrable C W0 W1 a₀ b₀ ha₀ a0 b0 ha0 hW0 hW0s hW1c X Y hX hy σ m)
  have hvec : timeVec C W0 W1 a₀ b₀ X Y R σ = ∫ v, (WithLp.toLp 2 (f v) : EuclideanSpace ℂ R) := by
    rw [integral_toLp f hfint]
    unfold timeVec timeAmp
    congr 1
    funext m
    exact (integral_conj).symm
  have hpt : ∀ v : ℝ, ‖(WithLp.toLp 2 (f v) : EuclideanSpace ℂ R)‖ ≤
      Real.sqrt (K * F) * CM * (1 + v ^ 2)⁻¹ := by
    intro v
    have hA := lowRayAmplitude_actual_energy a₀ b₀ ha₀ hb₀ C W1 hW1c Y hy σ v Q hQ
    have hG := (Complex.re_le_norm _).trans (hgram σ v Y Q hY hQ hP)
    have hsq : ‖(WithLp.toLp 2 (f v) : EuclideanSpace ℂ R)‖ ^ 2 ≤
        ‖mellin W0 ((v : ℂ) * Complex.I)‖ ^ 2 * (K * (1 + |v|) ^ J * F) := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ m : R, ‖(WithLp.toLp 2 (f v) : EuclideanSpace ℂ R) m‖ ^ 2 ≤
          ‖mellin W0 ((v : ℂ) * Complex.I)‖ ^ 2 * ‖lowRayAmplitude C W1 Y σ m v‖ ^ 2 := by
        intro m
        have hw := lowNumeratorWeight_norm C _ (lowOuterCutoff_norm a₀ b₀)
          (lowOuterCutoff_small a₀ b₀ ha₀ 0 (by positivity)) X Y hX hy m v
        simp only [hfdef, Complex.norm_conj, norm_mul, mul_pow]
        have h1 : ‖lowNumeratorWeight C (lowOuterCutoff a₀ b₀) X Y (↑m) v‖ ^ 2 ≤ 1 := by
          have := pow_le_pow_left₀ (norm_nonneg _) hw 2
          simpa using this
        nlinarith [sq_nonneg ‖mellin W0 ((v : ℂ) * Complex.I)‖, sq_nonneg ‖lowRayAmplitude C W1 Y σ m v‖,
          mul_le_mul_of_nonneg_left h1 (mul_nonneg (sq_nonneg ‖mellin W0 ((v : ℂ) * Complex.I)‖)
            (sq_nonneg ‖lowRayAmplitude C W1 Y σ m v‖))]
      calc ∑ m : R, ‖(WithLp.toLp 2 (f v) : EuclideanSpace ℂ R) m‖ ^ 2
          ≤ ∑ m : R, ‖mellin W0 ((v : ℂ) * Complex.I)‖ ^ 2 * ‖lowRayAmplitude C W1 Y σ m v‖ ^ 2 :=
            Finset.sum_le_sum fun m _ => hterm m
        _ = ‖mellin W0 ((v : ℂ) * Complex.I)‖ ^ 2 * ∑ m ∈ R, ‖lowRayAmplitude C W1 Y σ m v‖ ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_coe_sort R (fun m => ‖lowRayAmplitude C W1 Y σ m v‖ ^ 2)]
        _ ≤ ‖mellin W0 ((v : ℂ) * Complex.I)‖ ^ 2 * (K * (1 + |v|) ^ J * F) := by
            apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
            refine hA.trans (le_of_le_of_eq hG ?_)
            rw [hF]; ring
    have hle : ‖(WithLp.toLp 2 (f v) : EuclideanSpace ℂ R)‖ ≤
        Real.sqrt (K * F) * (‖mellin W0 ((v : ℂ) * Complex.I)‖ * Real.sqrt ((1 + |v|) ^ J)) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      refine (Real.sqrt_le_sqrt hsq).trans (le_of_eq ?_)
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
        show K * (1 + |v|) ^ J * F = (K * F) * (1 + |v|) ^ J by ring,
        Real.sqrt_mul (by positivity)]
      ring
    refine hle.trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    rw [← div_eq_mul_inv]
    exact hmel v
  have hint : Integrable (fun v : ℝ => Real.sqrt (K * F) * CM * (1 + v ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul _
  have hnorm := norm_integral_le_of_norm_le hint (Filter.Eventually.of_forall hpt)
  rw [integral_const_mul, integral_univ_inv_one_add_sq] at hnorm
  rw [← hvec] at hnorm
  calc ‖timeVec C W0 W1 a₀ b₀ X Y R σ‖ ^ 2 ≤ (Real.sqrt (K * F) * CM * Real.pi) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = K * CM ^ 2 * Real.pi ^ 2 * F := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
        ring

/-! ## 3. The open input: a photon family over time -/

/-- OpenAI's low rows: the rows `B` that `compensation_tuple_actual_gram` feeds into the low pairing. -/
def IsLowRow (S : Finset Id) (hS : ∀ p ∈ S, p.IsMaximal) (B : RayRing → O → ℂ) : Prop :=
  ∃ (K : ℕ) (η : HeckeFamily.Character) (slots : Fin K → Finset O) (J : Finset (Fin K)) (W : Fin K → ℝ → ℂ)
    (P : Fin K → ℝ) (T t : ℝ),
    B = lowSelectedInverseRow Finset.univ (lowSelectedWeight η slots J W P t) η S hS (lowSelectedIdeal slots J) T t

/-- **Open input (named sorry): the photon over time.** For each ray class there is a photon family on OpenAI's row
set, built from the windows and scales and not from the row. It carries `Ã_σ`'s exceptional energy, so the cusp part
of `Ã_σ` meets OpenAI's Gram bound **without** `P^{1/6}`. It also carries at most a `P^{−1/6}` share of every OpenAI
low row (κ ≥ b/6). Evidence: the over-time exceptional kernel is PSD/negative with fast-decaying positive spectrum
(`euler_half/kernel_time_decay.py`), and `PaymentPhoton.paid_nonneg` is the payment step. -/
theorem photon_time_split (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) (a b M : ℝ) (ha : 0 < a) (hab : a < b)
    (hM : 0 ≤ M) (W1 : ℝ → ℂ) (hW1c : HasCompactSupport W1) (hW1 : Function.support W1 ⊆ Set.Icc a b)
    (hW1s : ContDiff ℝ ∞ W1) (hWM : ∀ x, ‖W1 x‖ ≤ M) (a₀ b₀ : ℝ) (ha₀ : 0 < a₀) (hb₀ : 0 < b₀)
    (W0 : ℝ → ℂ) (a0 b0 : ℝ) (ha0 : 0 < a0) (hW0 : Function.support W0 ⊆ Set.Icc a0 b0)
    (hW0s : ContDiff ℝ ∞ W0) :
    ∀ (S : Finset Id) (hS : ∀ p ∈ S, p.IsMaximal), fixedBadPrimes ⊆ S →
      ∃ K : ℝ, 0 < K ∧ ∀ (X Y : ℝ) (hX : 0 < X) (hY : 1 ≤ Y),
        1 ≤ Y ^ 2 / lowPhysicalScale (calibrationForSet S hS) X Y →
        ∃ (r : ℕ) (u : RayRing → Fin r → EuclideanSpace ℂ
            (rowSet (calibrationForSet S hS) a₀ b₀ ha₀ hb₀ X Y hX (lt_of_lt_of_le zero_lt_one hY))),
          (∀ σ, Orthonormal ℂ (u σ)) ∧
          (∀ σ, ‖timeVec (calibrationForSet S hS) W0 W1 a₀ b₀ X Y
              (rowSet (calibrationForSet S hS) a₀ b₀ ha₀ hb₀ X Y hX (lt_of_lt_of_le zero_lt_one hY)) σ -
            photon (u σ) (timeVec (calibrationForSet S hS) W0 W1 a₀ b₀ X Y
              (rowSet (calibrationForSet S hS) a₀ b₀ ha₀ hb₀ X Y hX (lt_of_lt_of_le zero_lt_one hY)) σ)‖ ^ 2 ≤
            K * ((lowPhysicalScale (calibrationForSet S hS) X Y / Y) *
              (1 + (Y ^ 2 / lowPhysicalScale (calibrationForSet S hS) X Y) ^ 2 / Y) * Y ^ δ)) ∧
          (∀ B, IsLowRow S hS B → ∀ σ,
            ∑ c, ‖⟪u σ c, rowVec (rowSet (calibrationForSet S hS) a₀ b₀ ha₀ hb₀ X Y hX
              (lt_of_lt_of_le zero_lt_one hY)) B σ⟫_ℂ‖ ^ 2 ≤
            (Y ^ 2 / lowPhysicalScale (calibrationForSet S hS) X Y) ^ (-(1 / 6 : ℝ)) *
              ‖rowVec (rowSet (calibrationForSet S hS) a₀ b₀ ha₀ hb₀ X Y hX
                (lt_of_lt_of_le zero_lt_one hY)) B σ‖ ^ 2) := by
  sorry

/-! ## 4. OpenAI's low integral without `P^{1/6}` -/

lemma split_arith {Ef Ec R F F' P : ℝ} (hEf : 0 ≤ Ef) (_hEc : 0 ≤ Ec) (hR : 0 ≤ R) (hP : 1 ≤ P)
    (hF' : 0 ≤ F') (hEfF : Ef ≤ F) (hFP : F * P ^ (-(1 / 6 : ℝ)) ≤ 3 * F') (hEcF : Ec ≤ F')
    (phA phB cA cB : ℝ) (hphA : 0 ≤ phA) (hphB : 0 ≤ phB) (_hcA : 0 ≤ cA) (hcB : 0 ≤ cB)
    (h1 : phA ≤ Ef) (h2 : phB ≤ P ^ (-(1 / 6 : ℝ)) * R) (h3 : cA ^ 2 ≤ Ec) (h4 : cB ^ 2 ≤ R) :
    Real.sqrt phA * Real.sqrt phB + cA * cB ≤ (Real.sqrt 3 + 1) * Real.sqrt F' * Real.sqrt R := by
  have hPp : 0 ≤ P ^ (-(1 / 6 : ℝ)) := Real.rpow_nonneg (by linarith) _
  have e1 : Real.sqrt phA * Real.sqrt phB ≤ Real.sqrt 3 * Real.sqrt F' * Real.sqrt R := by
    rw [← Real.sqrt_mul hphA, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    calc phA * phB ≤ Ef * (P ^ (-(1 / 6 : ℝ)) * R) := mul_le_mul h1 h2 hphB hEf
      _ ≤ F * (P ^ (-(1 / 6 : ℝ)) * R) := mul_le_mul_of_nonneg_right hEfF (by positivity)
      _ = (F * P ^ (-(1 / 6 : ℝ))) * R := by ring
      _ ≤ (3 * F') * R := mul_le_mul_of_nonneg_right hFP hR
  have e2 : cA * cB ≤ Real.sqrt F' * Real.sqrt R :=
    mul_le_mul (Real.le_sqrt_of_sq_le (h3.trans hEcF)) (Real.le_sqrt_of_sq_le h4) hcB (Real.sqrt_nonneg _)
  nlinarith [Real.sqrt_nonneg F', Real.sqrt_nonneg R]

/-- **OpenAI's `lowSeparatedIntegral_actual_gram` with the photon split over time: no `P^{1/6}`.** For OpenAI's
low rows. Inputs: `photon_time_split` (the open input) and the technical `timeVec_energy`,
`integral_eq_sum_timeInner`. -/
theorem lowSeparatedIntegral_photon (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) (a b M : ℝ) (ha : 0 < a) (hab : a < b)
    (hM : 0 ≤ M) (W1 : ℝ → ℂ) (hW1c : HasCompactSupport W1) (hW1 : Function.support W1 ⊆ Set.Icc a b)
    (hW1s : ContDiff ℝ ∞ W1) (hWM : ∀ x, ‖W1 x‖ ≤ M) (a₀ b₀ : ℝ) (ha₀ : 0 < a₀) (hb₀ : 0 < b₀)
    (W0 : ℝ → ℂ) (a0 b0 : ℝ) (ha0 : 0 < a0) (hW0 : Function.support W0 ⊆ Set.Icc a0 b0)
    (hW0s : ContDiff ℝ ∞ W0) :
    ∀ (S : Finset Id) (hS : ∀ p ∈ S, p.IsMaximal), fixedBadPrimes ⊆ S →
      ∃ C : ℝ, 0 < C ∧ ∀ (X Y : ℝ) (hX : 0 < X) (hY : 1 ≤ Y) (B : RayRing → O → ℂ), IsLowRow S hS B →
        1 ≤ Y ^ 2 / lowPhysicalScale (calibrationForSet S hS) X Y →
      ‖∫ v : ℝ, lowSeparatedIntegrand (calibrationForSet S hS) W0 W1 (lowOuterCutoff a₀ b₀) X Y B v‖ ≤
        C * Real.sqrt ((lowPhysicalScale (calibrationForSet S hS) X Y / Y) *
          (1 + (Y ^ 2 / lowPhysicalScale (calibrationForSet S hS) X Y) ^ 2 / Y) * Y ^ δ) *
        ∑ σ : RayRing, Real.sqrt (∑ m ∈ lowNumeratorRows a₀ b₀ ha₀ hb₀
          (lowPhysicalScale (calibrationForSet S hS) X Y)
          (lowPhysicalScale_pos _ X Y hX (lt_of_lt_of_le zero_lt_one hY)), ‖B σ m‖ ^ 2) := by
  intro S hS hbad
  obtain ⟨Kf, hKf, hfull⟩ := timeVec_energy δ hδ hδ1 a b M ha hab hM W1 hW1c hW1 hW1s hWM a₀ b₀ ha₀ hb₀
    W0 a0 b0 ha0 hW0 hW0s S hS hbad
  obtain ⟨Kc, hKc, hsplit⟩ := photon_time_split δ hδ hδ1 a b M ha hab hM W1 hW1c hW1 hW1s hWM a₀ b₀ ha₀ hb₀
    W0 a0 b0 ha0 hW0 hW0s S hS hbad
  refine ⟨(Real.sqrt 3 + 1) * Real.sqrt (Kf + Kc), by positivity, ?_⟩
  intro X Y hX hY B hB hP
  have hy : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  set C := calibrationForSet S hS
  set Q := lowPhysicalScale C X Y with hQdef
  have hQ : 0 < Q := lowPhysicalScale_pos _ X Y hX hy
  set R := rowSet C a₀ b₀ ha₀ hb₀ X Y hX hy
  obtain ⟨r, u, hu, hcusp, hrow⟩ := hsplit X Y hX hY hP
  set F := (Q / Y) * (1 + (Y ^ 2 / Q) ^ (1 / 6 : ℝ) + (Y ^ 2 / Q) ^ 2 / Y) * Y ^ δ with hF
  set F' := (Q / Y) * (1 + (Y ^ 2 / Q) ^ 2 / Y) * Y ^ δ with hF'
  have hF'0 : 0 ≤ F' := by rw [hF']; positivity
  have hFP : ((Kf + Kc) * F) * (Y ^ 2 / Q) ^ (-(1 / 6 : ℝ)) ≤ 3 * ((Kf + Kc) * F') := by
    have hp1 : (1 : ℝ) ≤ Y ^ 2 / Q := hP
    have hpm : (Y ^ 2 / Q) ^ (-(1 / 6 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hp1 (by norm_num)
    have hpm0 : 0 ≤ (Y ^ 2 / Q) ^ (-(1 / 6 : ℝ)) := Real.rpow_nonneg (by linarith) _
    have hcancel : (Y ^ 2 / Q) ^ (1 / 6 : ℝ) * (Y ^ 2 / Q) ^ (-(1 / 6 : ℝ)) = 1 := by
      rw [← Real.rpow_add (by linarith)]; norm_num
    have hY0 : 0 ≤ (Y ^ 2 / Q) ^ 2 / Y := by positivity
    have hK0 : 0 ≤ Kf + Kc := by linarith
    have hQY : 0 ≤ Q / Y * Y ^ δ := by positivity
    have key : (1 + (Y ^ 2 / Q) ^ (1 / 6 : ℝ) + (Y ^ 2 / Q) ^ 2 / Y) * (Y ^ 2 / Q) ^ (-(1 / 6 : ℝ)) ≤
        3 * (1 + (Y ^ 2 / Q) ^ 2 / Y) := by
      nlinarith [mul_le_mul_of_nonneg_left hpm hY0]
    calc ((Kf + Kc) * F) * (Y ^ 2 / Q) ^ (-(1 / 6 : ℝ)) =
        ((Kf + Kc) * (Q / Y * Y ^ δ)) * ((1 + (Y ^ 2 / Q) ^ (1 / 6 : ℝ) + (Y ^ 2 / Q) ^ 2 / Y) *
          (Y ^ 2 / Q) ^ (-(1 / 6 : ℝ))) := by rw [hF]; ring
      _ ≤ ((Kf + Kc) * (Q / Y * Y ^ δ)) * (3 * (1 + (Y ^ 2 / Q) ^ 2 / Y)) :=
          mul_le_mul_of_nonneg_left key (by positivity)
      _ = 3 * ((Kf + Kc) * F') := by rw [hF']; ring
  rw [integral_eq_sum_timeInner _ W0 W1 a₀ b₀ ha₀ hb₀ a0 b0 ha0 hW0 hW0s hW1c X Y hX hy B, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  refine (norm_inner_le_split (hu σ) _ _).trans ?_
  have hEf := hfull X Y hX hY σ hP
  have hph := (photon_energy_le (hu σ) (timeVec C W0 W1 a₀ b₀ X Y R σ)).trans hEf
  have hcB : ‖rowVec R B σ - photon (u σ) (rowVec R B σ)‖ ^ 2 ≤ ‖rowVec R B σ‖ ^ 2 := by
    rw [norm_sq_cusp (hu σ)]
    linarith [Finset.sum_nonneg fun c (_ : c ∈ Finset.univ) => sq_nonneg ‖⟪u σ c, rowVec R B σ⟫_ℂ‖]
  have hrowsum : ‖rowVec R B σ‖ ^ 2 = ∑ m ∈ R, ‖B σ m‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp only [rowVec]
    rw [← Finset.sum_coe_sort R]
  have h := split_arith (Ef := Kf * F) (Ec := Kc * F') (R := ‖rowVec R B σ‖ ^ 2) (F := (Kf + Kc) * F)
    (F' := (Kf + Kc) * F') (P := Y ^ 2 / Q) (by rw [hF]; positivity) (by positivity) (sq_nonneg _) hP
    (by positivity) (by rw [hF]; nlinarith [show 0 ≤ F by rw [hF]; positivity]) hFP
    (by nlinarith) _ _ _ _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (norm_nonneg _) (norm_nonneg _) hph (hrow B hB σ)
    (hcusp σ) hcB
  rw [hrowsum] at h
  refine h.trans (le_of_eq ?_)
  rw [Real.sqrt_mul (by linarith) F']
  ring

end Bridge.LowPhotonTime

end

end OAI

#print axioms OAI.Bridge.LowPhotonTime.lowSeparatedIntegral_photon
