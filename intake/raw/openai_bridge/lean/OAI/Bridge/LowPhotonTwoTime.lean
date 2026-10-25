import OAI.Bridge.LowPhotonTime

/-!
# The time-integrated amplitude's energy at two times (2026-10-23)

`LowPhotonTime.timeVec_energy` bounds `‖Ã_σ‖²` by Minkowski over time: `‖∫ f(v) dv‖ ≤ ∫ ‖f(v)‖ dv`, then OpenAI's
Gram bound at each single time. That throws away the cross-time structure, and with it the only place the photon can
pay: OpenAI's exceptional block is indefinite at one time (`LowPhotonBound`), and becomes the `J₀` kernel only after
two times are paired through `∫ mellin W₀(iv) λ^{iv} dv = 2π W₀(1/λ)`.

This file keeps the two times. With `f_m(v) = mellin W₀(iv) · w(m, v) · A_σ(m, v)` (`timeIntegrand`, the integrand of
`timeAmp`):

* `timeVec_norm_sq_twoTime` (**proved**): `‖Ã_σ‖² = ∫∫ Σ_{m∈R} f_m(v) · conj f_m(v') dv dv'`, exactly, on OpenAI's row
  set `R`.
* `timeIntegrand_pair` (**proved**, for a row `m` with `N(m) > 0`; at `m = 0` it fails since `0^0 = 1`): OpenAI's
  weight is `w(m, v) = Ω(λ_m) · res(m) · λ_m^{−iv}`, `λ_m = N(m)/Q`, so
  `f_m(v) · conj f_m(v') = |Ω(λ_m) res(m)|² · M(v) conj M(v') · λ_m^{−i(v−v')} · A_σ(m, v) conj A_σ(m, v')`,
  `M(v) = mellin W₀(iv)`. The time difference enters only through `λ_m^{−i(v−v')}`, which is where the time integral
  turns OpenAI's archimedean weight into the `J₀` kernel.

Open (not here): OpenAI's Gram decomposition (zero mode + non-exceptional + exceptional, `actual_additive_gram_bound`)
for the paired amplitude `Σ_m λ_m^{−iτ} A_σ(m, v) conj A_σ(m, v')`, and the spectral bound on its exceptional block.
-/

namespace OAI

noncomputable section
open scoped InnerProductSpace ComplexConjugate Classical ContDiff
open MeasureTheory

namespace Bridge.LowPhotonTwoTime
open SevenEighths SevenEighths.ProbePhysical Bridge.LowPhotonTime Bridge.GramPhotonSplit
open CanonicalQuadraticSieve CompletedGauss RayFourExpansion
local notation "O" => ActualEisensteinCubic.O

/-- The integrand of `timeAmp`: `f_m(v) = mellin W₀(iv) · w(m, v) · A_σ(m, v)`. -/
def timeIntegrand (C : CalibrationData) (W0 W1 : ℝ → ℂ) (a₀ b₀ X Y : ℝ) (σ : RayRing) (m : O) (v : ℝ) : ℂ :=
  mellin W0 ((v : ℂ) * Complex.I) * lowNumeratorWeight C (lowOuterCutoff a₀ b₀) X Y m v *
    lowRayAmplitude C W1 Y σ m v

theorem timeAmp_eq (C : CalibrationData) (W0 W1 : ℝ → ℂ) (a₀ b₀ X Y : ℝ) (σ : RayRing) (m : O) :
    timeAmp C W0 W1 a₀ b₀ X Y σ m = ∫ v : ℝ, timeIntegrand C W0 W1 a₀ b₀ X Y σ m v := rfl

/-- **`‖Ã_σ‖²` at two times**: `∫∫ Σ_{m∈R} f_m(v) conj f_m(v') dv dv'`, exactly. -/
theorem timeVec_norm_sq_twoTime (C : CalibrationData) (W0 W1 : ℝ → ℂ) (a₀ b₀ : ℝ) (ha₀ : 0 < a₀)
    (a0 b0 : ℝ) (ha0 : 0 < a0) (hW0 : Function.support W0 ⊆ Set.Icc a0 b0) (hW0s : ContDiff ℝ ∞ W0)
    (hW1c : HasCompactSupport W1) (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) (R : Finset O) (σ : RayRing) :
    ((‖timeVec C W0 W1 a₀ b₀ X Y R σ‖ ^ 2 : ℝ) : ℂ) =
      ∫ p : ℝ × ℝ, ∑ m ∈ R, timeIntegrand C W0 W1 a₀ b₀ X Y σ m p.1 *
        conj (timeIntegrand C W0 W1 a₀ b₀ X Y σ m p.2) ∂(volume.prod volume) := by
  have hint : ∀ m : O, Integrable (fun v => timeIntegrand C W0 W1 a₀ b₀ X Y σ m v) := fun m =>
    timeIntegrand_integrable C W0 W1 a₀ b₀ ha₀ a0 b0 ha0 hW0 hW0s hW1c X Y hX hY σ m
  have hpair : ∀ m : O, Integrable (fun p : ℝ × ℝ => timeIntegrand C W0 W1 a₀ b₀ X Y σ m p.1 *
      conj (timeIntegrand C W0 W1 a₀ b₀ X Y σ m p.2)) (volume.prod volume) := fun m =>
    (hint m).mul_prod (Complex.conjCLE.toContinuousLinearMap.integrable_comp (hint m))
  rw [integral_finset_sum R (fun m _ => hpair m)]
  rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum, ← Finset.sum_coe_sort R]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_prod_mul (fun v => timeIntegrand C W0 W1 a₀ b₀ X Y σ m v)
    (fun v => conj (timeIntegrand C W0 W1 a₀ b₀ X Y σ m v)), integral_conj, ← timeAmp_eq]
  simp only [timeVec, PiLp.toLp_apply, Complex.norm_conj]
  rw [Complex.ofReal_pow, ← Complex.mul_conj']

/-- **The time difference enters only through `λ^{−i(v − v')}`** (for a row `m ≠ 0`, `λ_m > 0`). -/
theorem timeIntegrand_pair (C : CalibrationData) (W0 W1 : ℝ → ℂ) (a₀ b₀ X Y : ℝ) (hX : 0 < X) (hY : 0 < Y)
    (σ : RayRing) (m : O) (hm : 0 < elementNorm m) (v v' : ℝ) :
    timeIntegrand C W0 W1 a₀ b₀ X Y σ m v * conj (timeIntegrand C W0 W1 a₀ b₀ X Y σ m v') =
      ((‖lowOuterCutoff a₀ b₀ (elementNorm m / lowPhysicalScale C X Y) * C.residueMonoid m‖ ^ 2 : ℝ) : ℂ) *
        (mellin W0 ((v : ℂ) * Complex.I) * conj (mellin W0 ((v' : ℂ) * Complex.I))) *
        ((elementNorm m / lowPhysicalScale C X Y : ℝ) : ℂ) ^ (-(((v - v' : ℝ) : ℂ) * Complex.I)) *
        (lowRayAmplitude C W1 Y σ m v * conj (lowRayAmplitude C W1 Y σ m v')) := by
  set lm : ℝ := elementNorm m / lowPhysicalScale C X Y with hl
  have hlpos : 0 < lm := div_pos hm (lowPhysicalScale_pos C X Y hX hY)
  have hne : (lm : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlpos.ne'
  set c : ℂ := lowOuterCutoff a₀ b₀ lm * C.residueMonoid m
  have hconj : conj ((lm : ℂ) ^ (-((v' : ℂ) * Complex.I))) = (lm : ℂ) ^ ((v' : ℂ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero hne, Complex.cpow_def_of_ne_zero hne, ← Complex.exp_conj,
      ← Complex.ofReal_log hlpos.le]
    congr 1
    simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hpow : (lm : ℂ) ^ (-((v : ℂ) * Complex.I)) * (lm : ℂ) ^ ((v' : ℂ) * Complex.I) =
      (lm : ℂ) ^ (-(((v - v' : ℝ) : ℂ) * Complex.I)) := by
    rw [← Complex.cpow_add _ _ hne]
    congr 1; push_cast; ring
  have hc : c * conj c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.ofReal_pow, Complex.mul_conj']
  unfold timeIntegrand lowNumeratorWeight
  rw [← hl]
  simp only [map_mul, hconj]
  calc _ = (c * conj c) * (mellin W0 ((v : ℂ) * Complex.I) * conj (mellin W0 ((v' : ℂ) * Complex.I))) *
        ((lm : ℂ) ^ (-((v : ℂ) * Complex.I)) * (lm : ℂ) ^ ((v' : ℂ) * Complex.I)) *
        (lowRayAmplitude C W1 Y σ m v * conj (lowRayAmplitude C W1 Y σ m v')) := by
          simp only [c, map_mul]; ring
    _ = _ := by rw [hc, hpow]

/-- Every row of OpenAI's row set has `N(m) > 0` (the outer cutoff vanishes on `N(m)/Q ≤ a₀/2`), so
`timeIntegrand_pair` applies on all of `R`. -/
theorem rowSet_norm_pos (C : CalibrationData) (a₀ b₀ : ℝ) (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (X Y : ℝ) (hX : 0 < X)
    (hY : 0 < Y) (m : O) (hm : m ∈ rowSet C a₀ b₀ ha₀ hb₀ X Y hX hY) : 0 < elementNorm m := by
  have hQ := lowPhysicalScale_pos C X Y hX hY
  have hne := (lowNumeratorRows_mem a₀ b₀ ha₀ hb₀ _ hQ m).mp hm
  by_contra h
  have h0 : elementNorm m / lowPhysicalScale C X Y ≤ a₀ / 2 := by
    have : elementNorm m ≤ 0 := not_lt.mp h
    have : elementNorm m / lowPhysicalScale C X Y ≤ 0 := div_nonpos_of_nonpos_of_nonneg this hQ.le
    linarith
  exact hne (lowOuterCutoff_small a₀ b₀ ha₀ _ h0)

end Bridge.LowPhotonTwoTime

end

end OAI

#print axioms OAI.Bridge.LowPhotonTwoTime.timeVec_norm_sq_twoTime
#print axioms OAI.Bridge.LowPhotonTwoTime.timeIntegrand_pair
#print axioms OAI.Bridge.LowPhotonTwoTime.rowSet_norm_pos
