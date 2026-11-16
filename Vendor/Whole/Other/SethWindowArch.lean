-- VENDORED from intake/raw/lattice_collab/pin/SethWindowArch.lean@76a6bb39 (whole file, sealed as it is; source sha256 9b742a5cf4f417c3b08cd33d7304f409ee79f028d01167e8329024095a53c0e0): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
-- rh-lean's own test (2026-11-08; Tom: "Yes, prove it", "Smooth windows"). The archimedean half of Seth Schultz's gate, on our
-- smooth windows: for a window `φ` of level `x` and Seth's wave `cos(t w)`, the archimedean term of `weilForm` on
-- `φ(w) cos(t w)` is `½ log(t/2π) ∫ φ²` up to `o(1)` as `t → ∞`, and with the prime half the whole Weil form
-- (`weilForm_wave_tendsto`). His exact box is not smooth and is not covered here; it is done in `SethWindow.lean`
-- (`arch_box_tendsto`, `weilForm_box_tendsto`) with Mathlib's convolution theorem and Fourier inversion. Uses the sealed
-- `RH.Thesis.LevyEnergy.arch_eq_levy`, `termK_eq_integral`, `RH.BerryKeating.Density.archKernel_sub_log_tendsto` and the
-- vendored helpers `archKernel_series`, `summable_termK`; Mathlib's Riemann–Lebesgue lemma and dominated convergence.
-- Intake only: not built, not in the DAG.
import Mathlib
import Vendor.Nov02.LevyEnergy
import Theorems.Thm_RH_Thesis_LevyEnergy_arch_eq_levy
import Theorems.Thm_RH_Thesis_LevyEnergy_termK_eq_integral
import Theorems.Thm_RH_BerryKeating_Density_archKernel_sub_log_tendsto

open MeasureTheory Filter Topology Set RH.Thesis
open scoped FourierTransform

namespace RH.Connections.SethWindowArch

/-- Seth's wave carried by our window `φ`. -/
noncomputable def wave (φ : ℝ → ℝ) (t : ℝ) : ℝ → ℝ := fun w => φ w * Real.cos (t * w)

/-- The oscillating part of the wave's autocorrelation. -/
noncomputable def osc (φ : ℝ → ℝ) (t u : ℝ) : ℝ := ∫ w, φ w * φ (w + u) * Real.cos (t * (2 * w + u))

variable {x : ℝ} {φ : ℝ → ℝ}

lemma wave_window (hφ : IsWindow x φ) (t : ℝ) : IsWindow x (wave φ t) where
  smooth := hφ.smooth.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  even := fun w => by simp only [wave, hφ.even w, mul_neg, Real.cos_neg]
  support := fun w hw => by simp only [wave, hφ.support w hw, zero_mul]

lemma cont (hφ : IsWindow x φ) : Continuous φ := hφ.smooth.continuous

lemma hcs (hφ : IsWindow x φ) : HasCompactSupport φ := RH.Thesis.CC.window_hasCompactSupport hφ

/-- A continuous function times `φ(w)` (`φ` a window) is integrable. -/
lemma integrable_phi_mul (hφ : IsWindow x φ) {h : ℝ → ℝ} (hh : Continuous h) :
    Integrable (fun w => φ w * h w) :=
  ((cont hφ).mul hh).integrable_of_hasCompactSupport ((hcs hφ).mul_right)

lemma integrable_abs_phi (hφ : IsWindow x φ) : Integrable (fun w => |φ w|) :=
  (cont hφ).abs.integrable_of_hasCompactSupport
    ((hcs hφ).comp_left (g := fun y : ℝ => |y|) abs_zero)

/-- **Riemann–Lebesgue, cosine form.** -/
theorem rl_cos {f : ℝ → ℝ} (hf : Integrable f) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t => ∫ v, f v * Real.cos (c * t * v)) atTop (𝓝 0) := by
  set F : ℝ → ℂ := fun v => (f v : ℂ) with hF
  have hRL := Real.zero_at_infty_fourier F
  have hlim : Tendsto (fun t : ℝ => c * t / (2 * Real.pi)) atTop atTop := by
    apply Tendsto.atTop_div_const (by positivity)
    exact Tendsto.const_mul_atTop hc tendsto_id
  have h2 := (Complex.continuous_re.tendsto 0).comp ((hRL.mono_left atTop_le_cocompact).comp hlim)
  simp only [Complex.zero_re] at h2
  refine h2.congr (fun t => ?_)
  simp only [Function.comp_apply]
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hint : Integrable (fun v : ℝ =>
      Complex.exp (↑(-2 * Real.pi * v * (c * t / (2 * Real.pi))) * Complex.I) • F v) := by
    have hFi : Integrable F := hf.ofReal
    have := hFi.bdd_mul (c := 1) (f := fun v : ℝ =>
        Complex.exp (↑(-2 * Real.pi * v * (c * t / (2 * Real.pi))) * Complex.I))
      (by fun_prop) (Filter.Eventually.of_forall fun v => by
        rw [Complex.norm_exp_ofReal_mul_I])
    simpa [smul_eq_mul] using this
  have h3 := integral_re hint
  simp only [RCLike.re_to_complex] at h3
  rw [← h3]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  simp only [hF, smul_eq_mul]
  rw [Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re]
  have : -2 * Real.pi * v * (c * t / (2 * Real.pi)) = -(c * t * v) := by
    field_simp
  rw [this, Real.cos_neg, mul_comm]

lemma cos_mul_cos_eq (a b : ℝ) : Real.cos a * Real.cos b = (Real.cos (b - a) + Real.cos (a + b)) / 2 := by
  rw [Real.cos_sub, Real.cos_add]; ring

/-- The wave's autocorrelation: `A_g(u) = cos(tu) A_φ(u)/2 + osc(u)/2`. -/
theorem autocorr_wave (hφ : IsWindow x φ) (t u : ℝ) :
    autocorr (wave φ t) u = Real.cos (t * u) / 2 * autocorr φ u + osc φ t u / 2 := by
  unfold autocorr wave osc
  have hpt : ∀ w, φ w * Real.cos (t * w) * (φ (w + u) * Real.cos (t * (w + u)))
      = Real.cos (t * u) / 2 * (φ w * φ (w + u)) + φ w * φ (w + u) * Real.cos (t * (2 * w + u)) / 2 := by
    intro w
    have e := cos_mul_cos_eq (t * w) (t * (w + u))
    rw [show t * (w + u) - t * w = t * u by ring, show t * w + t * (w + u) = t * (2 * w + u) by ring] at e
    calc φ w * Real.cos (t * w) * (φ (w + u) * Real.cos (t * (w + u)))
        = φ w * φ (w + u) * (Real.cos (t * w) * Real.cos (t * (w + u))) := by ring
      _ = _ := by rw [e]; ring
  simp_rw [hpt]
  have hI1 : Integrable (fun w => φ w * φ (w + u)) :=
    integrable_phi_mul hφ ((cont hφ).comp (continuous_id.add continuous_const))
  have hI2 : Integrable (fun w => φ w * φ (w + u) * Real.cos (t * (2 * w + u))) := by
    have := integrable_phi_mul hφ (h := fun w => φ (w + u) * Real.cos (t * (2 * w + u)))
      (((cont hφ).comp (continuous_id.add continuous_const)).mul (by fun_prop))
    simpa only [mul_assoc] using this
  rw [integral_add (hI1.const_mul _) (hI2.div_const _), integral_const_mul, integral_div]

/-- The oscillating part, recentred: `osc(u) = ∫ φ(v − u/2) φ(v + u/2) cos(2tv) dv`. -/
theorem osc_eq (t u : ℝ) :
    osc φ t u = ∫ v, φ (v - u / 2) * φ (v + u / 2) * Real.cos (2 * t * v) := by
  unfold osc
  rw [← integral_sub_right_eq_self (fun w => φ w * φ (w + u) * Real.cos (t * (2 * w + u))) (u / 2)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  simp only
  rw [show v - u / 2 + u = v + u / 2 by ring, show t * (2 * (v - u / 2) + u) = 2 * t * v by ring]

lemma integrable_shift_prod (hφ : IsWindow x φ) (a b : ℝ) :
    Integrable (fun v => φ (v - a) * φ (v + b)) := by
  have hc1 : Continuous (fun v => φ (v - a)) := (cont hφ).comp (continuous_id.sub continuous_const)
  have hc2 : Continuous (fun v => φ (v + b)) := (cont hφ).comp (continuous_id.add continuous_const)
  have hs : HasCompactSupport (fun v => φ (v - a)) := (hcs hφ).comp_homeomorph (Homeomorph.subRight a)
  exact (hc1.mul hc2).integrable_of_hasCompactSupport hs.mul_right

/-- For each `u`, the oscillating part dies at large height. -/
theorem osc_tendsto (hφ : IsWindow x φ) (u : ℝ) : Tendsto (fun t => osc φ t u) atTop (𝓝 0) := by
  have h := rl_cos (integrable_shift_prod hφ (u / 2) (u / 2)) (c := 2) (by norm_num)
  refine h.congr (fun t => ?_)
  rw [osc_eq]

/-- A Lipschitz constant for the window. -/
lemma exists_lip (hφ : IsWindow x φ) : ∃ K : NNReal, ∀ a b : ℝ, |φ a - φ b| ≤ K * |a - b| := by
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) (hcs hφ) hφ.smooth (by simp)
  refine ⟨K, fun a b => ?_⟩
  have := hK.dist_le_mul a b
  simpa [Real.dist_eq] using this

lemma autocorr_zero (φ : ℝ → ℝ) : autocorr φ 0 = ∫ w, φ w ^ 2 := by
  unfold autocorr; simp [sq]

/-- `|A_φ(0) − A_φ(u)| ≤ K |u| ∫ |φ|`. -/
theorem autocorr_lip (hφ : IsWindow x φ) {K : NNReal} (hK : ∀ a b : ℝ, |φ a - φ b| ≤ K * |a - b|) (u : ℝ) :
    |autocorr φ 0 - autocorr φ u| ≤ K * |u| * ∫ w, |φ w| := by
  have hI0 : Integrable (fun w => φ w * φ (w + 0)) := integrable_phi_mul hφ
    ((cont hφ).comp (continuous_id.add continuous_const))
  have hIu : Integrable (fun w => φ w * φ (w + u)) := integrable_phi_mul hφ
    ((cont hφ).comp (continuous_id.add continuous_const))
  have e : autocorr φ 0 - autocorr φ u = ∫ w, φ w * (φ (w + 0) - φ (w + u)) := by
    unfold autocorr
    rw [← integral_sub hI0 hIu]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only; ring
  rw [e, ← integral_const_mul, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((integrable_abs_phi hφ).const_mul _)
    (Filter.Eventually.of_forall fun w => ?_))
  rw [Real.norm_eq_abs, abs_mul]
  have := hK (w + 0) (w + u)
  rw [show w + 0 - (w + u) = -u by ring, abs_neg] at this
  calc |φ w| * |φ (w + 0) - φ (w + u)| ≤ |φ w| * (K * |u|) :=
        mul_le_mul_of_nonneg_left this (abs_nonneg _)
    _ = K * |u| * |φ w| := by ring

/-- `|osc(0) − osc(u)| ≤ K |u| ∫ |φ|`, uniformly in the height `t`. -/
theorem osc_lip (hφ : IsWindow x φ) {K : NNReal} (hK : ∀ a b : ℝ, |φ a - φ b| ≤ K * |a - b|) (t u : ℝ) :
    |osc φ t 0 - osc φ t u| ≤ K * |u| * ∫ w, |φ w| := by
  set a := u / 2 with ha
  have hc : Continuous (fun v : ℝ => Real.cos (2 * t * v)) := by fun_prop
  have hI0 : Integrable (fun v => φ (v - 0 / 2) * φ (v + 0 / 2) * Real.cos (2 * t * v)) :=
    (integrable_shift_prod hφ (0 / 2) (0 / 2)).mul_bdd (c := 1) hc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => by simpa using Real.abs_cos_le_one _)
  have hIu : Integrable (fun v => φ (v - u / 2) * φ (v + u / 2) * Real.cos (2 * t * v)) :=
    (integrable_shift_prod hφ (u / 2) (u / 2)).mul_bdd (c := 1) hc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => by simpa using Real.abs_cos_le_one _)
  rw [osc_eq, osc_eq, ← integral_sub hI0 hIu, ← Real.norm_eq_abs]
  have hIsh : Integrable (fun v => |φ (v - a)|) := by
    have := (integrable_abs_phi hφ).comp_sub_right a
    simpa using this
  have hbound : Integrable (fun v => K * |a| * |φ v| + K * |a| * |φ (v - a)|) :=
    ((integrable_abs_phi hφ).const_mul _).add (hIsh.const_mul _)
  refine (norm_integral_le_of_norm_le hbound (Filter.Eventually.of_forall fun v => ?_)).trans ?_
  · simp only [zero_div, sub_zero, add_zero]
    rw [← ha, ← sub_mul, Real.norm_eq_abs, abs_mul]
    have hcos := Real.abs_cos_le_one (2 * t * v)
    have e : φ v * φ v - φ (v - a) * φ (v + a) = φ v * (φ v - φ (v - a)) + φ (v - a) * (φ v - φ (v + a)) := by
      ring
    have h1 := hK v (v - a)
    have h2 := hK v (v + a)
    rw [show v - (v - a) = a by ring] at h1
    rw [show v - (v + a) = -a by ring, abs_neg] at h2
    have hsum : |φ v * φ v - φ (v - a) * φ (v + a)| ≤ K * |a| * |φ v| + K * |a| * |φ (v - a)| := by
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      nlinarith [abs_nonneg (φ v), abs_nonneg (φ (v - a)), abs_nonneg (φ v - φ (v - a)),
        abs_nonneg (φ v - φ (v + a))]
    calc |φ v * φ v - φ (v - a) * φ (v + a)| * |Real.cos (2 * t * v)|
        ≤ |φ v * φ v - φ (v - a) * φ (v + a)| * 1 :=
          mul_le_mul_of_nonneg_left hcos (abs_nonneg _)
      _ ≤ _ := by rw [mul_one]; exact hsum
  · rw [integral_add ((integrable_abs_phi hφ).const_mul _) (hIsh.const_mul _),
      integral_const_mul, integral_const_mul]
    have hsh : (∫ v, |φ (v - a)|) = ∫ v, |φ v| := integral_sub_right_eq_self (fun v => |φ v|) a
    rw [hsh, ha, abs_div, abs_two]
    apply le_of_eq; ring

/-! ### The remainder after the `k(t)` part -/

/-- The remainder `R_t(u) = cos(tu)(S − A_φ(u))/2 + (osc(0) − osc(u))/2`, `S = ∫ φ²`. -/
noncomputable def rem (φ : ℝ → ℝ) (t u : ℝ) : ℝ :=
  Real.cos (t * u) / 2 * ((∫ w, φ w ^ 2) - autocorr φ u) + (osc φ t 0 - osc φ t u) / 2

lemma sq_wave (hφ : IsWindow x φ) (t : ℝ) :
    (∫ w, wave φ t w ^ 2) = (∫ w, φ w ^ 2) / 2 + osc φ t 0 / 2 := by
  rw [← autocorr_zero, autocorr_wave hφ, autocorr_zero]
  simp
  ring

lemma key_pt (hφ : IsWindow x φ) (t u : ℝ) :
    (∫ w, wave φ t w ^ 2) - autocorr (wave φ t) u - (∫ w, φ w ^ 2) / 2 * (1 - Real.cos (t * u))
      = rem φ t u := by
  rw [sq_wave hφ, autocorr_wave hφ]
  unfold rem
  ring

lemma rem_bound (hφ : IsWindow x φ) {K : NNReal} (hK : ∀ a b : ℝ, |φ a - φ b| ≤ K * |a - b|) (t u : ℝ) :
    |rem φ t u| ≤ K * |u| * ∫ w, |φ w| := by
  unfold rem
  have h1 := autocorr_lip hφ hK u
  have h2 := osc_lip hφ hK t u
  rw [autocorr_zero] at h1
  have hc := Real.abs_cos_le_one (t * u)
  have hC : 0 ≤ (K : ℝ) * |u| * ∫ w, |φ w| :=
    mul_nonneg (mul_nonneg K.2 (abs_nonneg _)) (integral_nonneg fun w => abs_nonneg _)
  calc |Real.cos (t * u) / 2 * ((∫ w, φ w ^ 2) - autocorr φ u) + (osc φ t 0 - osc φ t u) / 2|
      ≤ |Real.cos (t * u) / 2 * ((∫ w, φ w ^ 2) - autocorr φ u)| + |(osc φ t 0 - osc φ t u) / 2| :=
        abs_add_le _ _
    _ = |Real.cos (t * u)| / 2 * |(∫ w, φ w ^ 2) - autocorr φ u| + |osc φ t 0 - osc φ t u| / 2 := by
        rw [abs_mul, abs_div, abs_div, abs_two]
    _ ≤ 1 / 2 * (K * |u| * ∫ w, |φ w|) + (K * |u| * ∫ w, |φ w|) / 2 := by
        gcongr
    _ = K * |u| * ∫ w, |φ w| := by ring

lemma autocorr_stronglyMeasurable (hφ : IsWindow x φ) :
    StronglyMeasurable (fun u => autocorr φ u) := by
  unfold autocorr
  have hc : Continuous (Function.uncurry fun (u w : ℝ) => φ w * φ (w + u)) := by
    have := cont hφ
    unfold Function.uncurry
    fun_prop
  exact hc.stronglyMeasurable.integral_prod_right

lemma osc_stronglyMeasurable (hφ : IsWindow x φ) (t : ℝ) :
    StronglyMeasurable (fun u => osc φ t u) := by
  unfold osc
  have hc : Continuous (Function.uncurry fun (u w : ℝ) => φ w * φ (w + u) * Real.cos (t * (2 * w + u))) := by
    have := cont hφ
    unfold Function.uncurry
    fun_prop
  exact hc.stronglyMeasurable.integral_prod_right

lemma rem_measurable (hφ : IsWindow x φ) (t : ℝ) :
    Measurable (fun u => rem φ t u) := by
  unfold rem
  have h1 := (autocorr_stronglyMeasurable hφ).measurable
  have h2 := (osc_stronglyMeasurable hφ t).measurable
  have hc : Measurable (fun u : ℝ => Real.cos (t * u) / 2) :=
    (by fun_prop : Continuous fun u : ℝ => Real.cos (t * u) / 2).measurable
  exact (hc.mul (measurable_const.sub h1)).add ((measurable_const.sub h2).div_const _)

/-- `u ≤ (2/b) e^{bu/2}` for `b > 0`. -/
lemma le_exp_half {b u : ℝ} (hb : 0 < b) : u ≤ 2 / b * Real.exp (b * u / 2) := by
  have h := Real.add_one_le_exp (b * u / 2)
  rw [div_mul_eq_mul_div, le_div_iff₀ hb]
  have : u * b = b * u := mul_comm u b
  linarith

/-! ### The `n`-th Lévy term -/

/-- `|2e^{−bu} y| ≤ C (4/b) e^{−(b/2)u}` when `|y| ≤ C u`, `u > 0`. -/
lemma e_mul_bound {b C u y : ℝ} (hb : 0 < b) (hC : 0 ≤ C) (hu : 0 < u) (hy : |y| ≤ C * |u|) :
    |2 * Real.exp (-b * u) * y| ≤ C * (4 / b) * Real.exp (-(b / 2) * u) := by
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.exp (-b * u)), abs_of_pos hu] at *
  have hle := le_exp_half (u := u) hb
  have he : Real.exp (-b * u) * Real.exp (b * u / 2) = Real.exp (-(b / 2) * u) := by
    rw [← Real.exp_add]; congr 1; ring
  calc 2 * Real.exp (-b * u) * |y| ≤ 2 * Real.exp (-b * u) * (C * u) :=
        mul_le_mul_of_nonneg_left hy (by positivity)
    _ ≤ 2 * Real.exp (-b * u) * (C * (2 / b * Real.exp (b * u / 2))) := by
        gcongr
    _ = C * (4 / b) * (Real.exp (-b * u) * Real.exp (b * u / 2)) := by ring
    _ = C * (4 / b) * Real.exp (-(b / 2) * u) := by rw [he]

lemma integrableOn_bound {b c : ℝ} (hb : 0 < b) :
    IntegrableOn (fun u => c * Real.exp (-(b / 2) * u)) (Ioi 0) :=
  (integrableOn_exp_mul_Ioi (a := -(b / 2)) (by linarith) 0).const_mul c

lemma integral_bound {b c : ℝ} (hb : 0 < b) :
    (∫ u in Ioi (0 : ℝ), c * Real.exp (-(b / 2) * u)) = c * (2 / b) := by
  rw [integral_const_mul, RH.Thesis.LevyEnergy.integral_exp_neg_Ioi (b / 2) (by linarith)]
  field_simp

section nth

variable (hφ : IsWindow x φ) {K : NNReal} (hK : ∀ a b : ℝ, |φ a - φ b| ≤ K * |a - b|)
include hφ hK

/-- The `n`-th piece `r_n(t) = ∫₀^∞ 2e^{−(2n+½)u} R_t(u) du`. -/
noncomputable def rn (φ : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), 2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u) * rem φ t u

omit hK in
lemma C_nonneg : 0 ≤ (K : ℝ) * ∫ w, |φ w| :=
  mul_nonneg K.2 (integral_nonneg fun w => abs_nonneg _)

lemma integrableOn_e_rem (n : ℕ) (t : ℝ) :
    IntegrableOn (fun u => 2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u) * rem φ t u) (Ioi 0) := by
  have hb : (0 : ℝ) < 2 * (n : ℝ) + 1 / 2 := by positivity
  refine Integrable.mono' (integrableOn_bound (c := K * (∫ w, |φ w|) * (4 / (2 * (n : ℝ) + 1 / 2))) hb)
    ((by fun_prop : Measurable fun u : ℝ => 2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u)).mul
      (rem_measurable hφ t)).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Filter.Eventually.of_forall fun u hu => ?_
  rw [Real.norm_eq_abs]
  have h := rem_bound hφ hK t u
  have := e_mul_bound (b := 2 * (n : ℝ) + 1 / 2) (C := K * ∫ w, |φ w|) (y := rem φ t u) hb
    (C_nonneg (φ := φ) (K := K) hφ) hu (by linarith)
  simpa [neg_add, neg_mul] using this

/-- `levyTerm g_t n = (S/2) termK n t + r_n(t)`. -/
theorem levyTerm_split (n : ℕ) (t : ℝ) :
    RH.Thesis.LevyEnergy.levyTerm (wave φ t) n =
      (∫ w, φ w ^ 2) / 2 * RH.Thesis.CC.termK n t + rn φ n t := by
  rw [RH.Thesis.LevyEnergy.termK_eq_integral n t]
  unfold RH.Thesis.LevyEnergy.levyTerm rn
  have hb : (0 : ℝ) < 2 * (n : ℝ) + 1 / 2 := by positivity
  have hexp : IntegrableOn (fun u : ℝ => 2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (a := -(2 * (n : ℝ) + 1 / 2)) (by linarith) 0).const_mul 2
  have hcos : IntegrableOn (fun u : ℝ => 2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u) * (1 - Real.cos (t * u)))
      (Ioi 0) := by
    have := Integrable.bdd_mul (c := 2) hexp
      (f := fun u : ℝ => 1 - Real.cos (t * u)) (by fun_prop) (Filter.Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs]
        have h1 := Real.neg_one_le_cos (t * u)
        have h2 := Real.cos_le_one (t * u)
        rw [abs_le]; constructor <;> linarith)
    exact this.congr (Filter.Eventually.of_forall fun u => by simp only; ring)
  have hpt : ∀ u, 2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u) *
      ((∫ w, wave φ t w ^ 2) - autocorr (wave φ t) u)
      = (∫ w, φ w ^ 2) / 2 * (2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u) * (1 - Real.cos (t * u)))
        + 2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u) * rem φ t u := by
    intro u
    have := key_pt hφ t u
    have e : (∫ w, wave φ t w ^ 2) - autocorr (wave φ t) u
        = (∫ w, φ w ^ 2) / 2 * (1 - Real.cos (t * u)) + rem φ t u := by linarith
    rw [e]; ring
  simp_rw [hpt]
  rw [integral_add (hcos.const_mul _) (integrableOn_e_rem hφ hK n t), integral_const_mul]

/-- `|r_n(t)| ≤ 8C/(2n+½)²`, uniformly in `t`. -/
theorem rn_bound (n : ℕ) (t : ℝ) :
    |rn φ n t| ≤ K * (∫ w, |φ w|) * (8 / (2 * (n : ℝ) + 1 / 2) ^ 2) := by
  have hb : (0 : ℝ) < 2 * (n : ℝ) + 1 / 2 := by positivity
  unfold rn
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    (integrableOn_bound (c := K * (∫ w, |φ w|) * (4 / (2 * (n : ℝ) + 1 / 2))) hb) ?_).trans ?_
  · rw [ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall fun u hu => ?_
    rw [Real.norm_eq_abs]
    have h := rem_bound hφ hK t u
    have := e_mul_bound (b := 2 * (n : ℝ) + 1 / 2) (C := K * ∫ w, |φ w|) (y := rem φ t u) hb
      (C_nonneg (φ := φ) (K := K) hφ) hu (by linarith)
    simpa [neg_add, neg_mul] using this
  · rw [integral_bound hb]
    apply le_of_eq
    field_simp
    ring

/-- Each `r_n(t) → 0` at large height (Riemann–Lebesgue on the first part, dominated convergence on the second). -/
theorem rn_tendsto (n : ℕ) : Tendsto (fun t => rn φ n t) atTop (𝓝 0) := by
  have hb : (0 : ℝ) < 2 * (n : ℝ) + 1 / 2 := by positivity
  set S := ∫ w, φ w ^ 2 with hS
  set C := (K : ℝ) * ∫ w, |φ w| with hCdef
  have hC : 0 ≤ C := C_nonneg (φ := φ) (K := K) hφ
  set bd : ℝ → ℝ := fun u => C * (4 / (2 * (n : ℝ) + 1 / 2)) * Real.exp (-((2 * (n : ℝ) + 1 / 2) / 2) * u)
    with hbd
  have hbdI : IntegrableOn bd (Ioi 0) := integrableOn_bound hb
  have hlipA : ∀ u, |S - autocorr φ u| ≤ C * |u| := fun u => by
    have := autocorr_lip hφ hK u; rw [autocorr_zero] at this; rw [hCdef]; linarith
  have hlipO : ∀ t u, |osc φ t 0 - osc φ t u| ≤ C * |u| := fun t u => by
    have := osc_lip hφ hK t u; rw [hCdef]; linarith
  -- the Riemann–Lebesgue part
  set f : ℝ → ℝ := Set.indicator (Ioi 0)
    (fun u => 2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u) * ((S - autocorr φ u) / 2)) with hf
  have hfI : Integrable f := by
    rw [hf, integrable_indicator_iff measurableSet_Ioi]
    refine Integrable.mono' hbdI
      ((by fun_prop : Measurable fun u : ℝ => 2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u)).mul
        ((measurable_const.sub (autocorr_stronglyMeasurable hφ).measurable).div_const _)).aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall fun u hu => ?_
    rw [Real.norm_eq_abs]
    refine e_mul_bound hb hC hu ?_
    rw [abs_div, abs_two]
    have := hlipA u
    have : 0 ≤ C * |u| := mul_nonneg hC (abs_nonneg _)
    linarith
  have hRL := rl_cos hfI (c := 1) one_pos
  -- the dominated part
  set P2 : ℝ → ℝ → ℝ := fun t u =>
    2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u) * ((osc φ t 0 - osc φ t u) / 2) with hP2
  have hP2meas : ∀ t, Measurable (P2 t) := fun t =>
    (by fun_prop : Measurable fun u : ℝ => 2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u)).mul
      ((measurable_const.sub (osc_stronglyMeasurable hφ t).measurable).div_const _)
  have hP2bd : ∀ t, ∀ u ∈ Ioi (0 : ℝ), ‖P2 t u‖ ≤ bd u := fun t u hu => by
    rw [Real.norm_eq_abs]
    refine e_mul_bound hb hC hu ?_
    rw [abs_div, abs_two]
    have := hlipO t u
    have : 0 ≤ C * |u| := mul_nonneg hC (abs_nonneg _)
    linarith
  have hDCT : Tendsto (fun t => ∫ u in Ioi (0 : ℝ), P2 t u) atTop (𝓝 (∫ u in Ioi (0 : ℝ), (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence bd
      (Filter.Eventually.of_forall fun t => (hP2meas t).aestronglyMeasurable) ?_ hbdI ?_
    · refine Filter.Eventually.of_forall fun t => ?_
      rw [ae_restrict_iff' measurableSet_Ioi]
      exact Filter.Eventually.of_forall (hP2bd t)
    · refine Filter.Eventually.of_forall fun u => ?_
      have h := (((osc_tendsto hφ 0).sub (osc_tendsto hφ u)).div_const 2).const_mul
        (2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u))
      simpa [hP2] using h
  rw [integral_zero] at hDCT
  have hP2I : ∀ t, IntegrableOn (P2 t) (Ioi 0) := fun t =>
    Integrable.mono' hbdI (hP2meas t).aestronglyMeasurable
      (by rw [ae_restrict_iff' measurableSet_Ioi]; exact Filter.Eventually.of_forall (hP2bd t))
  -- assemble
  have hsplit : ∀ t, rn φ n t = (∫ v, f v * Real.cos (1 * t * v)) + ∫ u in Ioi (0 : ℝ), P2 t u := by
    intro t
    have hfc : (∫ v, f v * Real.cos (1 * t * v)) = ∫ u in Ioi (0 : ℝ),
        2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u) * ((S - autocorr φ u) / 2) * Real.cos (t * u) := by
      rw [← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
      by_cases hv : v ∈ Ioi (0 : ℝ)
      · simp only [hf, Set.indicator_of_mem hv, one_mul]
      · simp only [hf, Set.indicator_of_notMem hv, zero_mul]
    have hP1I : IntegrableOn (fun u => 2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u) *
        ((S - autocorr φ u) / 2) * Real.cos (t * u)) (Ioi 0) := by
      have := (hfI.mul_bdd (c := 1) (g := fun v : ℝ => Real.cos (1 * t * v))
        (by fun_prop) (Filter.Eventually.of_forall fun v => by
          rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _))
      have h2 := this.integrableOn (s := Ioi 0)
      refine h2.congr_fun (fun v hv => ?_) measurableSet_Ioi
      simp only [hf, Set.indicator_of_mem hv, one_mul]
    rw [hfc]
    unfold rn
    rw [← integral_add hP1I (hP2I t)]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    simp only [hP2, rem]
    ring
  have hsum := hRL.add hDCT
  rw [add_zero] at hsum
  exact hsum.congr (fun t => (hsplit t).symm)

end nth

/-! ### The archimedean half -/

/-- The summable dominating sequence. -/
lemma summable_bound (C : ℝ) : Summable (fun n : ℕ => C * (8 / (2 * (n : ℝ) + 1 / 2) ^ 2)) := by
  have h := (Real.summable_one_div_nat_add_rpow (1 / 4) 2).mpr (by norm_num)
  refine (h.mul_left (2 * C)).congr (fun n => ?_)
  have hp : (0 : ℝ) < (n : ℝ) + 1 / 4 := by positivity
  rw [abs_of_pos hp, Real.rpow_two]
  field_simp
  ring

/-- **The archimedean half, on our smooth windows.** For a window `φ` of level `x` carrying Seth's wave `cos(t w)`, the
archimedean term of the Weil form is `½ log(t/2π) ∫ φ²` up to `o(1)` as `t → ∞`. -/
theorem arch_wave_tendsto (hφ : IsWindow x φ) :
    Tendsto (fun t => (1 / Real.pi) * (∫ τ in Ioi (0 : ℝ), cosTransform (wave φ t) τ ^ 2 * archKernel τ)
      - (∫ w, φ w ^ 2) / 2 * Real.log (t / (2 * Real.pi))) atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ := exists_lip hφ
  set S := ∫ w, φ w ^ 2 with hS
  set C := (K : ℝ) * ∫ w, |φ w| with hCdef
  -- the tail of the Lévy sum
  have hrn_sum : ∀ t, Summable (fun n : ℕ => rn φ n t) := fun t =>
    Summable.of_norm_bounded (summable_bound C) (fun n => by
      rw [Real.norm_eq_abs]; exact rn_bound hφ hK n t)
  have hT : Tendsto (fun t => ∑' n : ℕ, rn φ n t) atTop (𝓝 (∑' _ : ℕ, (0 : ℝ))) :=
    tendsto_tsum_of_dominated_convergence (summable_bound C) (fun n => rn_tendsto hφ hK n)
      (Filter.Eventually.of_forall fun t n => by rw [Real.norm_eq_abs]; exact rn_bound hφ hK n t)
  rw [tsum_zero] at hT
  -- the identity: arch − (S/2) k(t) = k(0) osc(t,0)/2 + Σ r_n(t)
  have hid : ∀ t, (1 / Real.pi) * (∫ τ in Ioi (0 : ℝ), cosTransform (wave φ t) τ ^ 2 * archKernel τ)
      - S / 2 * archKernel t = archKernel 0 * (osc φ t 0 / 2) + ∑' n : ℕ, rn φ n t := by
    intro t
    rw [RH.Thesis.LevyEnergy.arch_eq_levy (wave_window hφ t), sq_wave hφ]
    unfold RH.Thesis.LevyEnergy.levyEnergy
    simp_rw [levyTerm_split hφ hK]
    rw [Summable.tsum_add ((RH.Thesis.LevyEnergy.summable_termK t).mul_left _) (hrn_sum t), tsum_mul_left,
      RH.Thesis.LevyEnergy.archKernel_series t]
    ring
  have hosc := (osc_tendsto hφ 0).div_const 2 |>.const_mul (archKernel 0)
  simp only [zero_div, mul_zero] at hosc
  have hk := (RH.BerryKeating.Density.archKernel_sub_log_tendsto).const_mul (S / 2)
  rw [mul_zero] at hk
  have htot := (hosc.add hT).add hk
  rw [add_zero, add_zero] at htot
  refine htot.congr (fun t => ?_)
  have := hid t
  linarith

/-! ### Both halves: the Weil form on his wave -/

/-- Seth's gate with our window's taper: `G_φ(x, t) = Σ_{n ≤ x} Λ(n) n^{-1/2} A_φ(log n) cos(t log n)`. For the box of width
`log x` normalised to `∫ φ² = 1` the taper `A_φ(log n)` is his `1 − log n / log x` (`SethWindow.autocorr_boxWave`). -/
noncomputable def gate (x : ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) *
    autocorr φ (Real.log (n : ℝ)) * Real.cos (t * Real.log (n : ℝ))

/-- **The prime half, on a smooth window.** Twice our prime comb on `φ(w) cos(t w)` is the gate plus oscillating terms. -/
theorem two_primeComb_wave (hφ : IsWindow x φ) (t : ℝ) :
    2 * primeComb x (wave φ t) = gate x φ t +
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) *
        osc φ t (Real.log (n : ℝ)) := by
  unfold primeComb gate
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [autocorr_wave hφ]
  ring

/-- The pole moment of `φ(w) cos(t w)` dies at large height. -/
theorem poleMoment_wave_tendsto (hφ : IsWindow x φ) :
    Tendsto (fun t => poleMoment (wave φ t)) atTop (𝓝 0) := by
  have hI : Integrable (fun w => φ w * Real.exp (-w / 2)) := integrable_phi_mul hφ (by fun_prop)
  have h := rl_cos hI (c := 1) one_pos
  refine h.congr (fun t => ?_)
  unfold poleMoment wave
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  simp only [one_mul]
  ring

/-- **Seth's gate is our Weil form on his wave.** For every window `φ` of level `x`,
`weilForm x (φ · cos(t ·)) = ½ log(t/2π) ∫ φ² − G_φ(x, t) + o(1)` as `t → ∞`. -/
theorem weilForm_wave_tendsto (hφ : IsWindow x φ) :
    Tendsto (fun t => weilForm x (wave φ t)
      - ((∫ w, φ w ^ 2) / 2 * Real.log (t / (2 * Real.pi)) - gate x φ t)) atTop (𝓝 0) := by
  have hA := arch_wave_tendsto hφ
  have hM := ((poleMoment_wave_tendsto hφ).pow 2).const_mul 2
  have hO : Tendsto (fun t => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n /
      Real.sqrt (n : ℝ) * osc φ t (Real.log (n : ℝ))) atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.Icc 1 ⌊x⌋₊)
      (fun n _ => (osc_tendsto hφ (Real.log (n : ℝ))).const_mul
        (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)))
    simpa using this
  have htot := (hM.add hA).sub hO
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
    sub_zero] at htot
  refine htot.congr (fun t => ?_)
  have h2 := two_primeComb_wave hφ t
  unfold weilForm
  linarith

end RH.Connections.SethWindowArch

#print axioms RH.Connections.SethWindowArch.arch_wave_tendsto
#print axioms RH.Connections.SethWindowArch.two_primeComb_wave
#print axioms RH.Connections.SethWindowArch.weilForm_wave_tendsto
