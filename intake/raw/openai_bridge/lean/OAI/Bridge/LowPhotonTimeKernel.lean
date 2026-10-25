import OAI.Bridge.LowGramTwoTimeLattice
import OAI.NumberTheory.DirichletL.Detector.LowGramIntegrated

/-!
# The time-integrated shell kernel (2026-10-23)

(A2)'s archimedean side. At two times OpenAI's shell profile is (`shellProfile_twoTime`)
`W₁(x) x^{−1+iv} · conj (W₁(y) y^{−1+iv'}) · Û_τ(T/(xy))`, and the row weight carries the time difference,
`U_τ(s) = U(s) s^{−iτ}`, `τ = v − v'` (`LowPhotonTwoTime.timeIntegrand_pair`). The time integral against
`M(v) conj M(v')`, `M(v) = mellin W₀(iv)`, is done exactly here by Mellin inversion (Mathlib `mellinInv_mellin_eq`):

* `window_mellin_inversion`: `∫ λ^{−(σ+iv)} M(σ+iv) dv = 2π W₀(λ)` on every line `Re s = σ` (OpenAI's window has
  compact support in `(0, ∞)`, so `mellin W₀` is entire and decays on every vertical line).
* **`timeIntegrated_kernel`**: on the line `Re s = σ` (complex time `v − iσ`),
  `∫∫ M(σ+iv) conj M(σ+iv') x^{σ+iv} y^{σ−iv'} F[U · s^{−2σ−i(v−v')}](t) dv dv'
    = 4π² F[U · W₀(·/x) · conj W₀(·/y)](t)`,
  with `F = paperRadialFourier`. The right side does not depend on `σ`: complex time only moves the weight `s^{−2σ}`
  into the row weight and `x^σ y^σ` into the columns.
* **`timeIntegrated_shellProfile`**: the same at `σ = 0` in OpenAI's shell variables,
  `∫∫ M(v) conj M(v') shellProfile_twoTime W₁ v v' U_{v−v'} T x y dv dv'
    = 4π² (W₁(x) conj W₁(y)/(xy)) F[U · W₀(·/x) · conj W₀(·/y)](T/(xy))`.

`F` of a radial function is its order-0 Hankel transform, `F[g](t) ∝ ∫ g(s) J₀(c √(ts)) ds`; Mathlib has no
Bessel functions, so the kernel is stated through `paperRadialFourier` itself. Open (not here): the spectral bound on
this kernel's exceptional block, and the rows' photon share (B).
-/

namespace OAI

noncomputable section
open scoped ComplexConjugate ContDiff
open MeasureTheory Complex

namespace Bridge.LowPhotonTimeKernel
open CubicReflectionKernel EisensteinSchwartzPoisson SevenEighths.ProbeGramCommon SevenEighths.ProbePhysical

lemma paperE_norm_one (z : ℂ) : ‖paperE z‖ = 1 := by
  rw [paperE_eq_exp, Complex.norm_exp]
  simp

lemma ofReal_cpow_exp {r : ℝ} (hr : 0 < r) (w : ℂ) : (r : ℂ) ^ w = exp (Real.log r * w) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hr.ne'), ← ofReal_log hr.le]

lemma window_mellin_continuous (W0 : ℝ → ℂ) (a0 b0 : ℝ) (ha0 : 0 < a0)
    (hW0 : Function.support W0 ⊆ Set.Icc a0 b0) (hW0s : ContDiff ℝ ∞ W0) (σ : ℝ) :
    Continuous (fun v : ℝ => mellin W0 ((σ : ℂ) + v * I)) :=
  (compact_source_mellin_differentiable W0 a0 b0 ha0 hW0 hW0s).continuous.comp (by fun_prop)

/-- `mellin W₀` is integrable on every vertical line (OpenAI's strip decay). -/
lemma window_mellin_vertical_integrable (W0 : ℝ → ℂ) (a0 b0 : ℝ) (ha0 : 0 < a0)
    (hW0 : Function.support W0 ⊆ Set.Icc a0 b0) (hW0s : ContDiff ℝ ∞ W0) (σ : ℝ) :
    Integrable (fun v : ℝ => mellin W0 ((σ : ℂ) + v * I)) := by
  obtain ⟨C, hC, hb⟩ := compact_source_mellin_strip_decay W0 a0 b0 ha0 hW0 hW0s σ σ 2
  refine (integrable_inv_one_add_sq.const_mul C).mono'
    (window_mellin_continuous W0 a0 b0 ha0 hW0 hW0s σ).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun v => by
    simpa only [div_eq_mul_inv] using
      weighted_two_to_cauchy (norm_nonneg _) v (hb σ ⟨le_rfl, le_rfl⟩ v)

/-- **Mellin inversion on the line `Re s = σ`**: `∫ λ^{−(σ+iv)} M(σ+iv) dv = 2π W₀(λ)`. -/
theorem window_mellin_inversion (W0 : ℝ → ℂ) (a0 b0 : ℝ) (ha0 : 0 < a0)
    (hW0 : Function.support W0 ⊆ Set.Icc a0 b0) (hW0s : ContDiff ℝ ∞ W0) (σ : ℝ) {l : ℝ} (hl : 0 < l) :
    ∫ v : ℝ, (l : ℂ) ^ (-((σ : ℂ) + v * I)) * mellin W0 ((σ : ℂ) + v * I) = 2 * Real.pi * W0 l := by
  have h := mellinInv_mellin_eq σ W0 hl (compact_source_mellin_convergent W0 a0 b0 ha0 hW0 hW0s _)
    (window_mellin_vertical_integrable W0 a0 b0 ha0 hW0 hW0s σ) hW0s.continuous.continuousAt
  rw [mellinInv, Complex.real_smul] at h
  simp only [smul_eq_mul] at h
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2 : 2 * (Real.pi : ℂ) * ((1 / (2 * Real.pi) : ℝ) : ℂ) = 1 := by push_cast; field_simp
  rw [← h, ← mul_assoc, h2, one_mul]

/-- At a radial point `s > 0` the time powers regroup into `(s/x)^{−(σ+iv)}` and `conj (s/y)^{−(σ+iv')}`. -/
lemma time_powers_regroup {x y s : ℝ} (hx : 0 < x) (hy : 0 < y) (hs : 0 < s) (σ v v' : ℝ) (A B u : ℂ) :
    A * conj B * ((x : ℂ) ^ ((σ : ℂ) + v * I) * (y : ℂ) ^ ((σ : ℂ) - v' * I)) *
        (u * (s : ℂ) ^ (-(2 * σ : ℂ) - ((v - v' : ℝ) : ℂ) * I)) =
      u * (((s / x : ℝ) : ℂ) ^ (-((σ : ℂ) + v * I)) * A) *
        conj (((s / y : ℝ) : ℂ) ^ (-((σ : ℂ) + v' * I)) * B) := by
  rw [ofReal_cpow_exp hx, ofReal_cpow_exp hy, ofReal_cpow_exp hs, ofReal_cpow_exp (div_pos hs hx),
    ofReal_cpow_exp (div_pos hs hy), Real.log_div hs.ne' hx.ne', Real.log_div hs.ne' hy.ne', map_mul,
    ← exp_conj]
  have he : exp (Real.log x * ((σ : ℂ) + v * I)) * exp (Real.log y * ((σ : ℂ) - v' * I)) *
      exp (Real.log s * (-(2 * σ : ℂ) - ((v - v' : ℝ) : ℂ) * I)) =
      exp (((Real.log s - Real.log x : ℝ) : ℂ) * -((σ : ℂ) + v * I)) *
        exp (conj (((Real.log s - Real.log y : ℝ) : ℂ) * -((σ : ℂ) + v' * I))) := by
    rw [← exp_add, ← exp_add, ← exp_add]
    congr 1
    simp only [map_mul, map_neg, map_add, conj_ofReal, conj_I]
    push_cast
    ring
  calc _ = u * A * conj B * (exp (Real.log x * ((σ : ℂ) + v * I)) * exp (Real.log y * ((σ : ℂ) - v' * I)) *
        exp (Real.log s * (-(2 * σ : ℂ) - ((v - v' : ℝ) : ℂ) * I))) := by ring
    _ = _ := by rw [he]; ring

/-- **The time-integrated shell kernel on the line `Re s = σ`**:
`∫∫ M(σ+iv) conj M(σ+iv') x^{σ+iv} y^{σ−iv'} F[U s^{−2σ−i(v−v')}](t) = 4π² F[U W₀(·/x) conj W₀(·/y)](t)`. -/
theorem timeIntegrated_kernel (W0 : ℝ → ℂ) (a0 b0 : ℝ) (ha0 : 0 < a0)
    (hW0 : Function.support W0 ⊆ Set.Icc a0 b0) (hW0s : ContDiff ℝ ∞ W0) (σ : ℝ)
    (U : ℝ → ℂ) (hUm : Measurable U)
    (hU : Integrable (fun z : ℂ => ‖U (‖z‖ ^ 2)‖ * (‖z‖ ^ 2) ^ (-(2 * σ))))
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (t : ℝ) :
    ∫ v : ℝ, ∫ v' : ℝ, mellin W0 ((σ : ℂ) + v * I) * conj (mellin W0 ((σ : ℂ) + v' * I)) *
        ((x : ℂ) ^ ((σ : ℂ) + v * I) * (y : ℂ) ^ ((σ : ℂ) - v' * I)) *
        paperRadialFourier (fun s => U s * (s : ℂ) ^ (-(2 * σ : ℂ) - ((v - v' : ℝ) : ℂ) * I)) t =
      ((4 * Real.pi ^ 2 : ℝ) : ℂ) *
        paperRadialFourier (fun s => U s * (W0 (s / x) * conj (W0 (s / y)))) t := by
  set M : ℝ → ℂ := fun v => mellin W0 ((σ : ℂ) + v * I) with hM
  set u : ℂ := (Real.sqrt t : ℂ) with hu
  set A : ℝ → ℝ → ℂ → ℂ := fun l v z => (((‖z‖ ^ 2 / l : ℝ)) : ℂ) ^ (-((σ : ℂ) + v * I)) * M v with hA
  set H : (ℝ × ℝ) × ℂ → ℂ := fun q =>
    paperE (-(q.2 * u)) * U (‖q.2‖ ^ 2) * (A x q.1.1 q.2 * conj (A y q.1.2 q.2)) with hH
  have hMc : Continuous M := window_mellin_continuous W0 a0 b0 ha0 hW0 hW0s σ
  have hMi : Integrable M := window_mellin_vertical_integrable W0 a0 b0 ha0 hW0 hW0s σ
  have hz0 : ∀ᵐ z : ℂ, z ≠ 0 := Measure.ae_ne volume 0
  have hs0 {z : ℂ} (hz : z ≠ 0) : 0 < ‖z‖ ^ 2 := by positivity
  -- integrability of the regrouped integrand on `(ℝ × ℝ) × ℂ`
  have hnormA {l : ℝ} (hl : 0 < l) (v : ℝ) {z : ℂ} (hz : z ≠ 0) :
      ‖A l v z‖ = (‖z‖ ^ 2 / l) ^ (-σ) * ‖M v‖ := by
    simp only [hA, norm_mul]
    rw [norm_cpow_eq_rpow_re_of_pos (div_pos (hs0 hz) hl)]
    simp
  have hHm : AEStronglyMeasurable H ((volume.prod volume).prod volume) := by
    have hE : Continuous (fun q : (ℝ × ℝ) × ℂ => paperE (-(q.2 * u))) := by
      simp_rw [paperE_eq_exp]; fun_prop
    have hUq : Measurable (fun q : (ℝ × ℝ) × ℂ => U (‖q.2‖ ^ 2)) := hUm.comp (by fun_prop)
    have hAx : Measurable (fun q : (ℝ × ℝ) × ℂ => A x q.1.1 q.2) := by
      simp only [hA]
      exact (by fun_prop : Measurable (fun q : (ℝ × ℝ) × ℂ =>
        (((‖q.2‖ ^ 2 / x : ℝ)) : ℂ) ^ (-((σ : ℂ) + q.1.1 * I)))).mul
        (hMc.measurable.comp (measurable_fst.comp measurable_fst))
    have hAy : Measurable (fun q : (ℝ × ℝ) × ℂ => A y q.1.2 q.2) := by
      simp only [hA]
      exact (by fun_prop : Measurable (fun q : (ℝ × ℝ) × ℂ =>
        (((‖q.2‖ ^ 2 / y : ℝ)) : ℂ) ^ (-((σ : ℂ) + q.1.2 * I)))).mul
        (hMc.measurable.comp (measurable_snd.comp measurable_fst))
    exact ((hE.measurable.mul hUq).mul (hAx.mul (continuous_conj.measurable.comp hAy))).aestronglyMeasurable
  have hHi : Integrable H ((volume.prod volume).prod volume) := by
    refine (((hMi.norm.mul_prod hMi.norm)).mul_prod (hU.const_mul (x ^ σ * y ^ σ))).mono' hHm ?_
    filter_upwards [Measure.QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd) hz0] with q hq
    have hs := hs0 hq
    simp only [hH, norm_mul, Complex.norm_conj, paperE_norm_one, one_mul, hnormA hx _ hq, hnormA hy _ hq]
    apply le_of_eq
    rw [Real.div_rpow hs.le hx.le, Real.div_rpow hs.le hy.le, Real.rpow_neg hx.le, Real.rpow_neg hy.le]
    have h2 : (‖q.2‖ ^ 2) ^ (-(2 * σ)) = (‖q.2‖ ^ 2) ^ (-σ) * (‖q.2‖ ^ 2) ^ (-σ) := by
      rw [← Real.rpow_add hs]; ring_nf
    rw [h2]
    simp only [div_inv_eq_mul]
    ring
  -- step 1: each time pair is `(2/√3) ∫ H`
  have hstep1 (v v' : ℝ) :
      M v * conj (M v') * ((x : ℂ) ^ ((σ : ℂ) + v * I) * (y : ℂ) ^ ((σ : ℂ) - v' * I)) *
        paperRadialFourier (fun s => U s * (s : ℂ) ^ (-(2 * σ : ℂ) - ((v - v' : ℝ) : ℂ) * I)) t =
      (2 / Real.sqrt 3 : ℝ) • ∫ z : ℂ, H ((v, v'), z) := by
    rw [paperRadialFourier, paperFourier, mul_smul_comm, ← integral_const_mul]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hz0] with z hz
    have h := time_powers_regroup hx hy (hs0 hz) σ v v' (M v) (M v') (U (‖z‖ ^ 2))
    simp only [hH, hA]
    rw [← hu]
    calc _ = paperE (-(z * u)) * (M v * conj (M v') *
          ((x : ℂ) ^ ((σ : ℂ) + v * I) * (y : ℂ) ^ ((σ : ℂ) - v' * I)) *
          (U (‖z‖ ^ 2) * ((‖z‖ ^ 2 : ℝ) : ℂ) ^ (-(2 * σ : ℂ) - ((v - v' : ℝ) : ℂ) * I))) := by ring
      _ = _ := by rw [h]; ring
  -- step 2: Fubini, then Mellin inversion in each time
  have hinner {z : ℂ} (hz : z ≠ 0) :
      ∫ p : ℝ × ℝ, H (p, z) ∂(volume.prod volume) =
        ((4 * Real.pi ^ 2 : ℝ) : ℂ) * (paperE (-(z * u)) *
          (U (‖z‖ ^ 2) * (W0 (‖z‖ ^ 2 / x) * conj (W0 (‖z‖ ^ 2 / y))))) := by
    simp only [hH]
    rw [integral_const_mul, integral_prod_mul (fun v => A x v z) (fun v' => conj (A y v' z)), integral_conj]
    simp only [hA, hM]
    rw [window_mellin_inversion W0 a0 b0 ha0 hW0 hW0s σ (div_pos (hs0 hz) hx),
      window_mellin_inversion W0 a0 b0 ha0 hW0 hW0s σ (div_pos (hs0 hz) hy)]
    simp only [map_mul, conj_ofReal, map_ofNat]
    push_cast
    ring
  calc _ = ∫ v : ℝ, ∫ v' : ℝ, (2 / Real.sqrt 3 : ℝ) • ∫ z : ℂ, H ((v, v'), z) := by
        congr 1; funext v; congr 1; funext v'; exact hstep1 v v'
    _ = (2 / Real.sqrt 3 : ℝ) • ∫ v : ℝ, ∫ v' : ℝ, ∫ z : ℂ, H ((v, v'), z) := by
        simp only [integral_smul]
    _ = (2 / Real.sqrt 3 : ℝ) • ∫ p : ℝ × ℝ, (∫ z : ℂ, H (p, z)) ∂(volume.prod volume) := by
        congr 1; exact (integral_prod _ hHi.integral_prod_left).symm
    _ = (2 / Real.sqrt 3 : ℝ) • ∫ z : ℂ, ∫ p : ℝ × ℝ, H (p, z) ∂(volume.prod volume) := by
        congr 1; exact integral_integral_swap (f := fun p z => H (p, z)) hHi
    _ = (2 / Real.sqrt 3 : ℝ) • ∫ z : ℂ, ((4 * Real.pi ^ 2 : ℝ) : ℂ) * (paperE (-(z * u)) *
          (U (‖z‖ ^ 2) * (W0 (‖z‖ ^ 2 / x) * conj (W0 (‖z‖ ^ 2 / y))))) := by
        congr 1
        refine integral_congr_ae ?_
        filter_upwards [hz0] with z hz
        exact hinner hz
    _ = _ := by
        rw [integral_const_mul, paperRadialFourier, paperFourier, ← hu, mul_smul_comm]

/-- **The time-integrated shell kernel in OpenAI's shell variables** (`σ = 0`): with the row weight
`U_τ(s) = U(s) s^{−iτ}`,
`∫∫ M(v) conj M(v') shellProfile_twoTime W₁ v v' U_{v−v'} T x y = 4π² (W₁(x) conj W₁(y)/(xy))
  F[U W₀(·/x) conj W₀(·/y)](T/(xy))`. -/
theorem timeIntegrated_shellProfile (W0 : ℝ → ℂ) (a0 b0 : ℝ) (ha0 : 0 < a0)
    (hW0 : Function.support W0 ⊆ Set.Icc a0 b0) (hW0s : ContDiff ℝ ∞ W0) (W1 : ℝ → ℂ)
    (U : ℝ → ℂ) (hUm : Measurable U) (hU : Integrable (fun z : ℂ => U (‖z‖ ^ 2)))
    (Uτ : ℝ → SchwartzMap ℝ ℂ) (hUτ : ∀ τ s, Uτ τ s = U s * (s : ℂ) ^ (-((τ : ℂ) * I)))
    (T : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ∫ v : ℝ, ∫ v' : ℝ, mellin W0 ((v : ℂ) * I) * conj (mellin W0 ((v' : ℂ) * I)) *
        shellProfile_twoTime W1 v v' (Uτ (v - v')) T x y =
      ((4 * Real.pi ^ 2 : ℝ) : ℂ) * (W1 x * conj (W1 y) / ((x : ℂ) * y)) *
        paperRadialFourier (fun s => U s * (W0 (s / x) * conj (W0 (s / y)))) (T / (x * y)) := by
  have hU0 : Integrable (fun z : ℂ => ‖U (‖z‖ ^ 2)‖ * (‖z‖ ^ 2) ^ (-(2 * (0 : ℝ)))) := by
    simpa using hU.norm
  have hk := timeIntegrated_kernel W0 a0 b0 ha0 hW0 hW0s 0 U hUm hU0 hx hy (T / (x * y))
  have hxne : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hyne : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  have hshell (v v' : ℝ) :
      mellin W0 ((v : ℂ) * I) * conj (mellin W0 ((v' : ℂ) * I)) *
        shellProfile_twoTime W1 v v' (Uτ (v - v')) T x y =
      (W1 x * conj (W1 y) / ((x : ℂ) * y)) *
        (mellin W0 (((0 : ℝ) : ℂ) + v * I) * conj (mellin W0 (((0 : ℝ) : ℂ) + v' * I)) *
          ((x : ℂ) ^ (((0 : ℝ) : ℂ) + v * I) * (y : ℂ) ^ (((0 : ℝ) : ℂ) - v' * I)) *
          paperRadialFourier (fun s => U s * (s : ℂ) ^ (-(2 * ((0 : ℝ) : ℂ)) - ((v - v' : ℝ) : ℂ) * I))
            (T / (x * y))) := by
    have hF : paperRadialFourier (Uτ (v - v')) (T / (x * y)) =
        paperRadialFourier (fun s => U s * (s : ℂ) ^ (-(2 * ((0 : ℝ) : ℂ)) - ((v - v' : ℝ) : ℂ) * I))
          (T / (x * y)) := by
      congr 1
      funext s
      rw [hUτ]
      congr 2
      push_cast
      ring
    have hpx : (x : ℂ) ^ (-1 + (v : ℂ) * I) = (x : ℂ)⁻¹ * (x : ℂ) ^ ((v : ℂ) * I) := by
      rw [cpow_add _ _ hxne, cpow_neg_one]
    have hpy : conj ((y : ℂ) ^ (-1 + (v' : ℂ) * I)) = (y : ℂ)⁻¹ * (y : ℂ) ^ (-((v' : ℂ) * I)) := by
      rw [ofReal_cpow_exp hy, ofReal_cpow_exp hy, ← exp_conj]
      have hyl : (y : ℂ)⁻¹ = exp (-(Real.log y : ℂ)) := by
        rw [exp_neg, ← ofReal_exp, Real.exp_log hy]
      rw [hyl, ← exp_add]
      congr 1
      simp only [map_mul, map_add, map_neg, map_one, conj_ofReal, conj_I]
      ring
    unfold shellProfile_twoTime lowGramProfile
    rw [hF, Complex.star_def, map_mul, hpx, hpy]
    simp only [ofReal_zero, zero_add, zero_sub]
    field_simp
  simp only [hshell, integral_const_mul]
  rw [hk]
  ring

end Bridge.LowPhotonTimeKernel

end

end OAI

#print axioms OAI.Bridge.LowPhotonTimeKernel.timeIntegrated_kernel
#print axioms OAI.Bridge.LowPhotonTimeKernel.timeIntegrated_shellProfile
