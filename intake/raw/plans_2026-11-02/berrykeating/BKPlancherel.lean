import Mathlib
import Vendor.Nov01.Throat

/-!
# The throat's spectral side: `1/√cosh x ↔ |𝓜ξ(½ + it)|²` (2026-11-02)
Tom: "put a sonnet on 1, 2, and 3 please"  (item 2).

The sealed throat (`Vendor/Nov01/Throat.lean`) proves `∫_ℝ ξ(u) (U_x ξ)(u) du = 1/√cosh x` and says the spectral side
is missing. This file proves it, Mathlib only, with `ψ(u) = e^{−u/2} ξ(e^{−u})` (the log variable `u ↦ e^{−u}` turns the
Mellin transform on `Re s = ½` into a Fourier transform, `mellin_eq_fourier`):

* `fourier_psi`, `fourier_psi_eq_specM`: `𝓕ψ(t/2π) = 𝓜ξ(½ + it) = 2^{1/4} Γℝ(½ + it)/2` (Mathlib's `𝓕`, `e^{−2πi·}` convention);
* `norm_Gamma_le`, `norm_Gamma_quarter_le`, `integrable_fourier_psi`: `‖Γ(z)‖ ≤ Γ(Re z)` (not in Mathlib at the pin), then
  `‖Γ(¼ + iy)‖ (1/16 + y²) ≤ Γ(9/4)`, so `𝓕ψ` is `O(1/t²)` and integrable (needed for Fourier inversion);
* `integrable_psi`: `ψ` is integrable (substitution `v = e^{−u}` and `∫ v^{−1/2} e^{−πv²}`);
* `psi_parseval`: `∫ ψ(u+y) ψ(u) du = ∫ e^{2πiyw} 𝓕ψ(w) 𝓕ψ(−w) dw` (Fourier inversion + `∫ 𝓕f·g = ∫ f·𝓕g`);
  `fourier_psi_neg`: `𝓕ψ(−w) = conj 𝓕ψ(w)`;
* `autocorr_r_eq_halfLine`, `throat_halfLine`: `∫_ℝ r(u+y) r(u) du = ∫₀^∞ ξ·U_yξ = ½ · 1/√cosh y`;
* **`throat_spectral_exp`**: `1/√cosh x = (1/π) ∫_ℝ ‖𝓜ξ(½ + it)‖² e^{−ixt} dt` (`ℂ`-valued);
  **`throat_spectral`**: `1/√cosh x = (1/π) ∫_ℝ ‖𝓜ξ(½ + it)‖² cos(xt) dt`;
* `integral_specM_sq`: `∫_ℝ ‖𝓜ξ(½ + it)‖² dt = π` (the normalisation, Mellin–Plancherel for `ξ`);
* **`throat_spectral_gammaR`**: `1/√cosh x = (√2/4π) ∫ ‖Γℝ(½ + it)‖² cos(xt) dt`;
  **`throat_spectral_gamma`**: `1/√cosh x = (√2/(4π√π)) ∫ ‖Γ(¼ + it/2)‖² cos(xt) dt` (the constant is `(2π)^{−3/2}`).

The factor `1/π` (not `1/2π`) is the `ℝ` versus `(0,∞)` bookkeeping: the half-line pairing is `½ · 1/√cosh`.
The route is the `L¹` one (inversion + explicit Gamma decay), not `Lp.inner_fourier_eq`, which speaks about `Lp` classes
only and has no pointwise identification at the pin for non-Schwartz `ψ`.

Not here: the Mellin–Plancherel theorem in general (only for `ξ`); the converse direction (deriving the Gamma/Barnes integral
`∫ |Γ(¼ + it/2)|² e^{−ixt} dt` independently — here it is a consequence of the throat identity, not a proof of it).
-/

namespace RH.Plans.BerryKeating.Plancherel

open Real MeasureTheory RH.Thesis.Throat
open scoped FourierTransform

/-- `∫₀^∞ e^{−πu²} u^{s−1} du = Γℝ(s)/2`. -/
theorem mellin_gaussian {s : ℂ} (hs : 0 < s.re) :
    mellin (fun u : ℝ => ((exp (-π * u ^ 2) : ℝ) : ℂ)) s = Complex.Gammaℝ s / 2 := by
  have h1 : (fun u : ℝ => ((exp (-π * u ^ 2) : ℝ) : ℂ)) =
      fun u => (fun t : ℝ => ((exp (-π * t) : ℝ) : ℂ)) (u ^ (2 : ℝ)) := by
    funext u; simp
  have hs2 : 0 < (s / 2).re := by simpa using hs
  have h2 : mellin (fun t : ℝ => ((exp (-π * t) : ℝ) : ℂ)) (s / 2) =
      (1 / (π : ℂ)) ^ (s / 2) * Complex.Gamma (s / 2) := by
    rw [← Complex.integral_cpow_mul_exp_neg_mul_Ioi hs2 pi_pos]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    simp [smul_eq_mul, Complex.ofReal_exp]
  have h3 : (1 / (π : ℂ)) ^ (s / 2) = (π : ℂ) ^ (-s / 2) := by
    rw [one_div, Complex.inv_cpow _ _ (by simp [Complex.arg_ofReal_of_nonneg pi_pos.le, pi_pos.ne]),
      ← Complex.cpow_neg, neg_div]
  rw [h1, mellin_comp_rpow (fun t : ℝ => ((exp (-π * t) : ℝ) : ℂ)) s 2,
    show (s / ((2 : ℝ) : ℂ)) = s / 2 by push_cast; rfl, h2, h3, Complex.Gammaℝ_def]
  simp; ring

/-- The throat's ground state `ξ` has Mellin spectrum `2^{1/4} Γℝ(s)/2`. -/
theorem mellin_xi {s : ℂ} (hs : 0 < s.re) :
    mellin (fun u => ((xi u : ℝ) : ℂ)) s = ((2 ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (Complex.Gammaℝ s / 2) := by
  have h : (fun u => ((xi u : ℝ) : ℂ)) =
      fun u => ((2 ^ (1 / 4 : ℝ) : ℝ) : ℂ) • ((exp (-π * u ^ 2) : ℝ) : ℂ) := by
    funext u; simp [xi]
  rw [h, mellin_const_smul, mellin_gaussian hs, smul_eq_mul]

/-- The log-variable ground state `ψ(u) = e^{−u/2} ξ(e^{−u})` (complex valued). -/
noncomputable def psi (u : ℝ) : ℂ := ((Real.exp (-(1 / 2) * u) * xi (Real.exp (-u)) : ℝ) : ℂ)

/-- `𝓕ψ(w) = 2^{1/4} Γℝ(½ + 2πiw)/2`: the Fourier transform of the log-variable ground state is its Mellin spectrum on the critical line. -/
theorem fourier_psi (w : ℝ) :
    𝓕 psi w = ((2 ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
      (Complex.Gammaℝ (1 / 2 + ((2 * π * w : ℝ) : ℂ) * Complex.I) / 2) := by
  have hs : 0 < ((1 / 2 : ℂ) + ((2 * π * w : ℝ) : ℂ) * Complex.I).re := by simp
  rw [← mellin_xi hs, mellin_eq_fourier]
  have h1 : ((1 / 2 : ℂ) + ((2 * π * w : ℝ) : ℂ) * Complex.I).im / (2 * π) = w := by
    simp
  rw [h1]
  have h2 : psi = fun u => Real.exp (-((1 / 2 : ℂ) + ((2 * π * w : ℝ) : ℂ) * Complex.I).re * u) •
      ((xi (Real.exp (-u)) : ℝ) : ℂ) := by
    funext u
    simp [psi]
  rw [h2]

/-! ### The substitution `v = e^{−u}` -/

/-- The image of `u ↦ e^{−u}` is `(0,∞)`. -/
theorem rexp_neg_image : (Real.exp ∘ Neg.neg) '' Set.univ = Set.Ioi (0 : ℝ) := by
  rw [Set.image_comp, Set.image_univ_of_surjective neg_surjective, Set.image_univ, Real.range_exp]

/-- Derivative of `u ↦ e^{−u}`. -/
theorem rexp_neg_hasDeriv : ∀ x ∈ (Set.univ : Set ℝ),
    HasDerivWithinAt (Real.exp ∘ Neg.neg) (-Real.exp (-x)) Set.univ x :=
  fun x _ => mul_neg_one (Real.exp (-x)) ▸
    ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).hasDerivWithinAt

/-- `u ↦ e^{−u}` is injective. -/
theorem rexp_neg_injOn : (Set.univ : Set ℝ).InjOn (Real.exp ∘ Neg.neg) :=
  Real.exp_injective.injOn.comp neg_injective.injOn (Set.univ.mapsTo_univ _)

/-- `∫_{v>0} G(v) dv = ∫_ℝ G(e^{−u}) e^{−u} du`. -/
theorem integral_Ioi_eq_exp_neg (G : ℝ → ℝ) :
    ∫ v in Set.Ioi (0 : ℝ), G v = ∫ u, G (Real.exp (-u)) * Real.exp (-u) := by
  rw [← rexp_neg_image, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    rexp_neg_hasDeriv rexp_neg_injOn]
  rw [Measure.restrict_univ]
  congr 1; funext u
  simp [abs_of_pos (Real.exp_pos _), mul_comm]

/-- `G` is integrable on `(0,∞)` iff `u ↦ G(e^{−u}) e^{−u}` is integrable on `ℝ`. -/
theorem integrable_Ioi_iff_exp_neg (G : ℝ → ℝ) :
    IntegrableOn G (Set.Ioi (0 : ℝ)) ↔ Integrable (fun u => G (Real.exp (-u)) * Real.exp (-u)) := by
  rw [← rexp_neg_image, integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    rexp_neg_hasDeriv rexp_neg_injOn, integrableOn_univ]
  refine integrable_congr (Filter.Eventually.of_forall fun u => ?_)
  simp [abs_of_pos (Real.exp_pos _), mul_comm]

/-- The real-valued log-variable ground state. -/
noncomputable def r (u : ℝ) : ℝ := Real.exp (-(1 / 2) * u) * xi (Real.exp (-u))

/-- `ψ` is the real function `r` cast to `ℂ`. -/
theorem psi_eq (u : ℝ) : psi u = ((r u : ℝ) : ℂ) := rfl

/-- `r` is continuous. -/
theorem continuous_r : Continuous r := by
  unfold r xi; fun_prop

/-- `r(u) = G(e^{−u}) e^{−u}` with `G(v) = v^{−1/2} ξ(v)`. -/
theorem r_eq_comp (u : ℝ) :
    r u = (fun v : ℝ => v ^ (-(1 / 2 : ℝ)) * xi v) (Real.exp (-u)) * Real.exp (-u) := by
  simp only [r]
  have h : Real.exp (-(1 / 2) * u) =
      Real.exp (-u) ^ (-(1 / 2 : ℝ)) * Real.exp (-u) := by
    rw [← Real.exp_mul, ← Real.exp_add]; ring_nf
  rw [h]; ring

/-- `r` is integrable. -/
theorem integrable_r : Integrable r := by
  have h : IntegrableOn (fun v : ℝ => v ^ (-(1 / 2 : ℝ)) * xi v) (Set.Ioi 0) := by
    have := Integrable.const_mul
      (integrableOn_rpow_mul_exp_neg_mul_sq pi_pos (s := -(1 / 2)) (by norm_num)) (2 ^ (1 / 4 : ℝ))
    refine this.congr (Filter.Eventually.of_forall fun v => ?_)
    simp only [xi]; ring
  have := (integrable_Ioi_iff_exp_neg _).1 h
  exact this.congr (Filter.Eventually.of_forall fun u => (r_eq_comp u).symm)

/-! ### Decay of the Mellin spectrum on the critical line -/

/-- `‖Γ(z)‖ ≤ Γ(Re z)` for `Re z > 0`. -/
theorem norm_Gamma_le {z : ℂ} (hz : 0 < z.re) : ‖Complex.Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Complex.Gamma_eq_integral hz, Complex.GammaIntegral, Real.Gamma_eq_integral hz]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  have hx' : (0 : ℝ) < x := hx
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx']
  simp

/-- `‖Γ(¼ + iy)‖ · (1/16 + y²) ≤ Γ(9/4)`: quadratic decay on the line `Re = ¼`. -/
theorem norm_Gamma_quarter_le (y : ℝ) :
    ‖Complex.Gamma (1 / 4 + (y : ℂ) * Complex.I)‖ * (1 / 16 + y ^ 2) ≤ Real.Gamma (9 / 4) := by
  set z : ℂ := 1 / 4 + (y : ℂ) * Complex.I with hz
  have hzre : z.re = 1 / 4 := by simp [hz]
  have hz0 : z ≠ 0 := by intro h; rw [h] at hzre; simp at hzre
  have hz1 : z + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp [hzre] at this; linarith
  have e : Complex.Gamma (z + 1 + 1) = (z + 1) * (z * Complex.Gamma z) := by
    rw [Complex.Gamma_add_one _ hz1, Complex.Gamma_add_one _ hz0]
  have hb : ‖Complex.Gamma (z + 1 + 1)‖ ≤ Real.Gamma (9 / 4) := by
    have h := norm_Gamma_le (z := z + 1 + 1) (by simp [hzre]; norm_num)
    have : (z + 1 + 1).re = 9 / 4 := by simp [hzre]; norm_num
    rwa [this] at h
  rw [e, norm_mul, norm_mul] at hb
  have hn : ‖z‖ ^ 2 = 1 / 16 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [hz]; ring
  have hn1 : ‖z‖ ≤ ‖z + 1‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp [hz]; nlinarith
  rw [← hn]
  calc ‖Complex.Gamma z‖ * ‖z‖ ^ 2 = ‖Complex.Gamma z‖ * (‖z‖ * ‖z‖) := by ring
    _ ≤ ‖Complex.Gamma z‖ * (‖z‖ * ‖z + 1‖) := by
        gcongr
    _ = ‖z + 1‖ * (‖z‖ * ‖Complex.Gamma z‖) := by ring
    _ ≤ _ := hb

/-- `‖𝓕ψ(w)‖ = (2^{1/4}/2 · π^{−1/4}) ‖Γ(¼ + iπw)‖`. -/
theorem norm_fourier_psi (w : ℝ) :
    ‖𝓕 psi w‖ = (2 ^ (1 / 4 : ℝ) / 2 * π ^ (-(1 / 4) : ℝ)) *
      ‖Complex.Gamma (1 / 4 + ((π * w : ℝ) : ℂ) * Complex.I)‖ := by
  rw [fourier_psi, norm_mul, Complex.norm_real, Complex.Gammaℝ_def, norm_div, norm_mul]
  have hs : (-(1 / 2 + ((2 * π * w : ℝ) : ℂ) * Complex.I) / 2) =
      -(1 / 4 : ℂ) + (-((π * w : ℝ) : ℂ)) * Complex.I := by push_cast; ring
  have hs2 : (1 / 2 + ((2 * π * w : ℝ) : ℂ) * Complex.I) / 2 =
      1 / 4 + ((π * w : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hs2]
  have hp : ‖(π : ℂ) ^ (-(1 / 2 + ((2 * π * w : ℝ) : ℂ) * Complex.I) / 2)‖ = π ^ (-(1 / 4) : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos pi_pos, hs]; simp
  rw [hp, Real.norm_eq_abs, abs_of_pos (by positivity)]
  simp; ring

/-- `‖𝓕ψ(w)‖ ≤ K/(1 + (4πw)²)`. -/
theorem norm_fourier_psi_le (w : ℝ) :
    ‖𝓕 psi w‖ ≤ (2 ^ (1 / 4 : ℝ) / 2 * π ^ (-(1 / 4) : ℝ) * (16 * Real.Gamma (9 / 4))) *
      (1 + (4 * π * w) ^ 2)⁻¹ := by
  rw [norm_fourier_psi]
  have h := norm_Gamma_quarter_le (π * w)
  have hN : 0 < 1 / 16 + (π * w) ^ 2 := by positivity
  have h1 : ‖Complex.Gamma (1 / 4 + ((π * w : ℝ) : ℂ) * Complex.I)‖ ≤
      16 * Real.Gamma (9 / 4) * (1 + (4 * π * w) ^ 2)⁻¹ := by
    have e : 1 / 16 + (π * w) ^ 2 = (1 + (4 * π * w) ^ 2) / 16 := by ring
    rw [e] at h
    have hp : 0 < 1 + (4 * π * w) ^ 2 := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ hp]
    nlinarith
  have hc : 0 ≤ 2 ^ (1 / 4 : ℝ) / 2 * π ^ (-(1 / 4) : ℝ) := by positivity
  calc _ ≤ (2 ^ (1 / 4 : ℝ) / 2 * π ^ (-(1 / 4) : ℝ)) * (16 * Real.Gamma (9 / 4) * (1 + (4 * π * w) ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left h1 hc
    _ = _ := by ring

/-- `ψ` is integrable. -/
theorem integrable_psi : Integrable psi := integrable_r.ofReal

/-- `𝓕ψ` is continuous. -/
theorem continuous_fourier_psi : Continuous (𝓕 psi) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ integrable_psi

/-- The Mellin spectrum of the ground state is integrable on the critical line (decay `O(1/t²)`). -/
theorem integrable_fourier_psi : Integrable (𝓕 psi) := by
  have hg : Integrable (fun w : ℝ => (2 ^ (1 / 4 : ℝ) / 2 * π ^ (-(1 / 4) : ℝ) * (16 * Real.Gamma (9 / 4))) *
      (1 + (4 * π * w) ^ 2)⁻¹) :=
    (integrable_inv_one_add_sq.comp_mul_left' (R := 4 * π) (by positivity)).const_mul _
  exact hg.mono' continuous_fourier_psi.aestronglyMeasurable
    (Filter.Eventually.of_forall norm_fourier_psi_le)

/-! ### Parseval for the log-variable ground state -/

/-- Self-adjointness of `𝓕` on `ℝ`: `∫ 𝓕 f · g = ∫ f · 𝓕 g`. -/
theorem integral_fourier_mul {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    ∫ w, 𝓕 f w * g w = ∫ u, f u * 𝓕 g u := by
  have := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ) (μ := volume)
    (ν := volume) Real.continuous_fourierChar continuous_inner hf hg
  simpa using! this

/-- `𝓕` of the translate `ψ(· + y)` is `e^{2πiyw} 𝓕ψ(w)`. -/
theorem fourier_translate (f : ℝ → ℂ) (y w : ℝ) :
    𝓕 (fun u => f (u + y)) w = Complex.exp (((2 * π * y * w : ℝ) : ℂ) * Complex.I) * 𝓕 f w := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
    ← integral_const_mul]
  set F : ℝ → ℂ := fun v => Complex.exp (((-2 * π * (v - y) * w : ℝ) : ℂ) * Complex.I) * f v with hF
  have h1 : ∀ u : ℝ, Complex.exp (((-2 * π * u * w : ℝ) : ℂ) * Complex.I) • f (u + y) = F (u + y) := by
    intro u; simp [hF]
  simp_rw [h1]
  rw [integral_add_right_eq_self F y]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  simp only [hF, smul_eq_mul]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast; ring

/-- `ψ` is continuous. -/
theorem continuous_psi : Continuous psi := Complex.continuous_ofReal.comp continuous_r

/-- **Parseval for `ψ`.** `∫ ψ(u+y) ψ(u) du = ∫ e^{2πiyw} 𝓕ψ(w) 𝓕ψ(−w) dw`. -/
theorem psi_parseval (y : ℝ) :
    ∫ u, psi (u + y) * psi u =
      ∫ w, Complex.exp (((2 * π * y * w : ℝ) : ℂ) * Complex.I) * (𝓕 psi w * 𝓕 psi (-w)) := by
  have hg : 𝓕⁻ psi = fun w => 𝓕 psi (-w) := funext (fourierInv_eq_fourier_neg psi)
  have hgi : Integrable (𝓕⁻ psi) := by
    rw [hg]; exact integrable_fourier_psi.comp_neg
  have hinv : 𝓕 (𝓕⁻ psi) = psi :=
    continuous_psi.fourier_fourierInv_eq integrable_psi integrable_fourier_psi
  have h := integral_fourier_mul (f := fun u => psi (u + y)) (g := 𝓕⁻ psi)
    (integrable_psi.comp_add_right y) hgi
  rw [hinv] at h
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  simp only [fourier_translate, hg]
  ring

/-- `ψ` is real, so `𝓕ψ(−w) = conj 𝓕ψ(w)`. -/
theorem fourier_psi_neg (w : ℝ) : 𝓕 psi (-w) = (starRingEnd ℂ) (𝓕 psi w) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
    ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  simp only [smul_eq_mul, map_mul, ← Complex.exp_conj, psi_eq, Complex.conj_ofReal]
  congr 2
  simp

/-! ### The throat pairing on the half-line -/

/-- `∫_ℝ r(u+y) r(u) du = ∫_0^∞ ξ(v) (U_y ξ)(v) dv`: the half-line throat pairing is the autocorrelation of `r`. -/
theorem autocorr_r_eq_halfLine (y : ℝ) :
    ∫ u, r (u + y) * r u = ∫ v in Set.Ioi (0 : ℝ), xi v * dilate y xi v := by
  rw [integral_Ioi_eq_exp_neg]
  have h := integral_add_right_eq_self (μ := volume) (fun v => r v * r (v - y)) y
  simp only [add_sub_cancel_right] at h
  rw [h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  simp only [r, dilate]
  have e1 : Real.exp (-(1 / 2) * v) * Real.exp (-(1 / 2) * (v - y)) =
      Real.exp (y / 2) * Real.exp (-v) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (-(v - y)) = Real.exp y * Real.exp (-v) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e2]
  calc _ = (Real.exp (-(1 / 2) * v) * Real.exp (-(1 / 2) * (v - y))) * (xi (Real.exp (-v)) * xi (Real.exp y * Real.exp (-v))) := by ring
    _ = _ := by rw [e1]; ring

/-- `ξ` is even. -/
theorem xi_neg (u : ℝ) : xi (-u) = xi u := by simp [xi]

/-- The throat pairing over `ℝ` is twice the pairing over the half-line (`ξ` is even). -/
theorem throat_halfLine (y : ℝ) :
    ∫ v in Set.Ioi (0 : ℝ), xi v * dilate y xi v = 1 / √(cosh y) / 2 := by
  have h := integral_comp_abs (f := fun v => xi v * dilate y xi v)
  have h2 : ∫ v : ℝ, xi |v| * dilate y xi |v| = ∫ v, xi v * dilate y xi v := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    show xi |v| * dilate y xi |v| = xi v * dilate y xi v
    rcases abs_choice v with h | h <;> rw [h]
    simp [dilate, xi_neg]
  rw [h2, throat_vendored] at h
  linarith

/-- The complex autocorrelation of `ψ` is the real autocorrelation of `r`. -/
theorem integral_psi_mul (y : ℝ) :
    ∫ u, psi (u + y) * psi u = ((∫ u, r (u + y) * r u : ℝ) : ℂ) := by
  have := integral_complex_ofReal (μ := volume) (f := fun u => r (u + y) * r u)
  rw [← this]
  simp [psi_eq]

/-- `𝓕ψ(w) 𝓕ψ(−w) = ‖𝓕ψ(w)‖²`. -/
theorem mul_fourier_psi_neg (w : ℝ) :
    𝓕 psi w * 𝓕 psi (-w) = ((‖𝓕 psi w‖ ^ 2 : ℝ) : ℂ) := by
  rw [fourier_psi_neg, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- **The spectral side, Fourier-variable form.** `1/√cosh y = 2 ∫ e^{2πiyw} ‖𝓕ψ(w)‖² dw`
(complex-valued statement; the integrand is `ℂ`-valued). -/
theorem throat_spectral_w (y : ℝ) :
    ((1 / √(cosh y) : ℝ) : ℂ) =
      2 * ∫ w, Complex.exp (((2 * π * y * w : ℝ) : ℂ) * Complex.I) * ((‖𝓕 psi w‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : (1 / √(cosh y) : ℝ) = 2 * ∫ u, r (u + y) * r u := by
    rw [autocorr_r_eq_halfLine, throat_halfLine]; ring
  have h2 := psi_parseval y
  rw [integral_psi_mul] at h2
  have h3 : ∀ w : ℝ, Complex.exp (((2 * π * y * w : ℝ) : ℂ) * Complex.I) * (𝓕 psi w * 𝓕 psi (-w)) =
      Complex.exp (((2 * π * y * w : ℝ) : ℂ) * Complex.I) * ((‖𝓕 psi w‖ ^ 2 : ℝ) : ℂ) := by
    intro w; rw [mul_fourier_psi_neg]
  simp_rw [h3] at h2
  rw [← h2, h1]; push_cast; ring

/-! ### Back to the Mellin variable `t = 2πw` -/

/-- The Mellin spectrum of the ground state on the critical line: `𝓜ξ(½ + it)`. -/
noncomputable def specM (t : ℝ) : ℂ := mellin (fun u => ((xi u : ℝ) : ℂ)) (1 / 2 + (t : ℂ) * Complex.I)

/-- `𝓕ψ(t/2π) = 𝓜ξ(½ + it)`. -/
theorem fourier_psi_eq_specM (w : ℝ) : 𝓕 psi w = specM (2 * π * w) := by
  rw [fourier_psi, specM, mellin_xi (by simp)]

/-- The Parseval integrand `e^{2πiyw} ‖𝓕ψ(w)‖²` is integrable. -/
theorem integrable_sq_fourier_psi (y : ℝ) :
    Integrable (fun w : ℝ => Complex.exp (((2 * π * y * w : ℝ) : ℂ) * Complex.I) *
      ((‖𝓕 psi w‖ ^ 2 : ℝ) : ℂ)) := by
  set K : ℝ := 2 ^ (1 / 4 : ℝ) / 2 * π ^ (-(1 / 4) : ℝ) * (16 * Real.Gamma (9 / 4)) with hK
  have hK0 : 0 ≤ K := by
    have := Real.Gamma_pos_of_pos (show (0 : ℝ) < 9 / 4 by norm_num)
    positivity
  have hb : ∀ w, ‖𝓕 psi w‖ ≤ K := by
    intro w
    refine (norm_fourier_psi_le w).trans ?_
    have : (1 + (4 * π * w) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (4 * π * w)])
    nlinarith
  refine ((integrable_fourier_psi.norm).const_mul K).mono' ?_ ?_
  · exact (by
      have : Continuous fun w : ℝ => Complex.exp (((2 * π * y * w : ℝ) : ℂ) * Complex.I) *
          ((‖𝓕 psi w‖ ^ 2 : ℝ) : ℂ) := by
        have := continuous_fourier_psi
        fun_prop
      exact this.aestronglyMeasurable)
  · refine Filter.Eventually.of_forall fun w => ?_
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), one_mul]
    have := hb w
    nlinarith [norm_nonneg (𝓕 psi w)]

/-- **The spectral side of the throat (exponential form).** For real `x`,
`1/√cosh x = (1/π) ∫_ℝ ‖𝓜ξ(½ + it)‖² e^{−ixt} dt`. -/
theorem throat_spectral_exp (x : ℝ) :
    ((1 / √(cosh x) : ℝ) : ℂ) =
      ((1 / π : ℝ) : ℂ) * ∫ t : ℝ, Complex.exp (-((x * t : ℝ) : ℂ) * Complex.I) *
        ((‖specM t‖ ^ 2 : ℝ) : ℂ) := by
  have h := throat_spectral_w (-x)
  rw [cosh_neg] at h
  simp_rw [fourier_psi_eq_specM] at h
  have hc := Measure.integral_comp_mul_left
    (fun t : ℝ => Complex.exp (-((x * t : ℝ) : ℂ) * Complex.I) * ((‖specM t‖ ^ 2 : ℝ) : ℂ)) (2 * π)
  have e : ∀ w : ℝ, Complex.exp (((2 * π * -x * w : ℝ) : ℂ) * Complex.I) * ((‖specM (2 * π * w)‖ ^ 2 : ℝ) : ℂ) =
      Complex.exp (-((x * (2 * π * w) : ℝ) : ℂ) * Complex.I) * ((‖specM (2 * π * w)‖ ^ 2 : ℝ) : ℂ) := by
    intro w; congr 2; push_cast; ring
  simp_rw [e] at h
  rw [h, hc]
  have hpi : (0 : ℝ) < 2 * π := by positivity
  rw [abs_of_pos (inv_pos.mpr hpi), Complex.real_smul]
  generalize (∫ t : ℝ, Complex.exp (-((x * t : ℝ) : ℂ) * Complex.I) * ((‖specM t‖ ^ 2 : ℝ) : ℂ)) = J
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_pos.ne'
  push_cast
  field_simp

/-- The spectral integrand `e^{−ixt} ‖𝓜ξ(½ + it)‖²` is integrable in `t`. -/
theorem integrable_specM_sq (x : ℝ) :
    Integrable (fun t : ℝ => Complex.exp (-((x * t : ℝ) : ℂ) * Complex.I) *
      ((‖specM t‖ ^ 2 : ℝ) : ℂ)) := by
  have h := integrable_sq_fourier_psi (-x)
  have e : ∀ w : ℝ, Complex.exp (((2 * π * -x * w : ℝ) : ℂ) * Complex.I) * ((‖𝓕 psi w‖ ^ 2 : ℝ) : ℂ) =
      (fun t : ℝ => Complex.exp (-((x * t : ℝ) : ℂ) * Complex.I) * ((‖specM t‖ ^ 2 : ℝ) : ℂ)) (2 * π * w) := by
    intro w; simp only [fourier_psi_eq_specM]; congr 2; push_cast; ring
  simp_rw [e] at h
  exact (integrable_comp_mul_left_iff _ (by positivity : (2 * π : ℝ) ≠ 0)).1 h

/-- **The spectral side of the throat (real form).** For real `x`,
`1/√cosh x = (1/π) ∫_ℝ ‖𝓜ξ(½ + it)‖² cos(x t) dt`. -/
theorem throat_spectral (x : ℝ) :
    1 / √(cosh x) = (1 / π) * ∫ t : ℝ, ‖specM t‖ ^ 2 * Real.cos (x * t) := by
  have h := congrArg Complex.re (throat_spectral_exp x)
  rw [Complex.ofReal_re, Complex.re_ofReal_mul] at h
  rw [h]
  congr 1
  refine Eq.trans (integral_re (integrable_specM_sq x)).symm ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  have : -((x * t : ℝ) : ℂ) * Complex.I = (((-(x * t)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  show (Complex.exp (-((x * t : ℝ) : ℂ) * Complex.I) * ((‖specM t‖ ^ 2 : ℝ) : ℂ)).re = _
  rw [this, Complex.re_mul_ofReal]
  rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg]; ring

/-- Normalisation (Mellin–Plancherel for `ξ`): `∫_ℝ ‖𝓜ξ(½ + it)‖² dt = π`, i.e. `(1/2π)∫‖𝓜ξ‖² = ∫₀^∞ ξ² = ½`. -/
theorem integral_specM_sq : ∫ t : ℝ, ‖specM t‖ ^ 2 = π := by
  have h := throat_spectral 0
  simp only [zero_mul, Real.cos_zero, mul_one, cosh_zero, Real.sqrt_one, div_one] at h
  have hπ : π ≠ 0 := pi_pos.ne'
  field_simp at h
  linarith

/-- `‖𝓜ξ(½ + it)‖² = (√2 / 4√π) · ‖Γ(¼ + it/2)‖²`. -/
theorem norm_specM_sq (t : ℝ) :
    ‖specM t‖ ^ 2 = √2 / (4 * √π) * ‖Complex.Gamma (1 / 4 + ((t / 2 : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
  have h := norm_fourier_psi (t / (2 * π))
  rw [fourier_psi_eq_specM, show 2 * π * (t / (2 * π)) = t by field_simp,
    show π * (t / (2 * π)) = t / 2 by field_simp] at h
  rw [h, mul_pow]
  congr 1
  have h2 : ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = √2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Real.sqrt_eq_rpow]; norm_num
  have h3 : ((π : ℝ) ^ (-(1 / 4) : ℝ)) ^ 2 = (√π)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul pi_pos.le, Real.sqrt_eq_rpow, ← Real.rpow_neg pi_pos.le]
    norm_num
  rw [mul_pow, div_pow, h2, h3]
  have : (0 : ℝ) < √π := Real.sqrt_pos.2 pi_pos
  field_simp
  norm_num

/-- **The spectral side of the throat, Gamma form.** For real `x`,
`1/√cosh x = (√2 / (4π√π)) ∫_ℝ ‖Γ(¼ + it/2)‖² cos(x t) dt` (`= (2π)^{−3/2} ∫ |Γ(¼+it/2)|² cos(xt) dt`). -/
theorem throat_spectral_gamma (x : ℝ) :
    1 / √(cosh x) = (√2 / (4 * π * √π)) *
      ∫ t : ℝ, ‖Complex.Gamma (1 / 4 + ((t / 2 : ℝ) : ℂ) * Complex.I)‖ ^ 2 * Real.cos (x * t) := by
  rw [throat_spectral]
  have h : ∀ t : ℝ, ‖specM t‖ ^ 2 * Real.cos (x * t) =
      √2 / (4 * √π) * (‖Complex.Gamma (1 / 4 + ((t / 2 : ℝ) : ℂ) * Complex.I)‖ ^ 2 *
        Real.cos (x * t)) := by
    intro t; rw [norm_specM_sq]; ring
  simp_rw [h, integral_const_mul]
  ring

/-- `‖𝓜ξ(½ + it)‖² = (√2/4) ‖Γℝ(½ + it)‖²`. -/
theorem norm_specM_sq_gammaR (t : ℝ) :
    ‖specM t‖ ^ 2 = √2 / 4 * ‖Complex.Gammaℝ (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 := by
  rw [specM, mellin_xi (by simp), norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  have h2 : ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = √2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Real.sqrt_eq_rpow]; norm_num
  rw [mul_pow, div_pow, h2]
  simp; ring

/-- **The spectral side of the throat, `Γℝ` form.** For real `x`,
`1/√cosh x = (√2/(4π)) ∫_ℝ ‖Γℝ(½ + it)‖² cos(x t) dt`. -/
theorem throat_spectral_gammaR (x : ℝ) :
    1 / √(cosh x) = (√2 / (4 * π)) *
      ∫ t : ℝ, ‖Complex.Gammaℝ (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 * Real.cos (x * t) := by
  rw [throat_spectral]
  have h : ∀ t : ℝ, ‖specM t‖ ^ 2 * Real.cos (x * t) =
      √2 / 4 * (‖Complex.Gammaℝ (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 * Real.cos (x * t)) := by
    intro t; rw [norm_specM_sq_gammaR]; ring
  simp_rw [h, integral_const_mul]
  ring

end RH.Plans.BerryKeating.Plancherel
