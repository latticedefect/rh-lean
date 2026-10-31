import Definitions.Def_RH_Thesis_WeilForm
import Theorems.Thm_RH_Ostmann_sharp_digamma_strip
import Theorems.Thm_RH_Thesis_Golden_archKernel_mono
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Data.Real.ConjExponents
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The base case (2026-10-31; Tom: "just prove in lean")

Photon-free positivity holds at every level `1 < x ≤ x₀` for some `x₀ > 1` (`photonFree_base`).
Route: Plancherel in the window normalisation `∫₀^∞ ĝ² = π ∫ g²` (`plancherel_window`, from Mathlib's
`HasCompactSupport.toSchwartzMap` + `SchwartzMap.integral_norm_sq_fourier`); the photon-free squeeze
`ĝ(τ) = ∫ g (cos τw − cosh(w/2))` (`cosTransform_photonFree`) with `|cos τw − cosh(w/2)| ≤ (T²/2 + ¼) a²`
(`cos_sub_cosh_le`) and Cauchy–Schwarz `(∫|g|)² ≤ log x ∫ g²` (`sq_integral_abs_le`) make the low band `[0, T]`
carry `O(a⁵)` of the mass; `k` is increasing (`archKernel_mono`, sealed) and `k(T) > 0` for some `T`
(`exists_archKernel_pos`, from the sealed `sharp_digamma_strip`); below `x = 2` the prime comb is empty.
Intake (not built).
-/

open RH.Thesis MeasureTheory Real

namespace RH.Thesis.Base

lemma window_hasCompactSupport {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) : HasCompactSupport g := by
  apply HasCompactSupport.intro (isCompact_Icc (a := -(Real.log x / 2)) (b := Real.log x / 2))
  intro w hw
  apply hg.support
  simp only [Set.mem_Icc, not_and_or, not_le] at hw
  rcases hw with h | h
  · linarith [neg_le_abs w]
  · linarith [le_abs_self w]

lemma integrable_mul_cont {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun w => g w * f w) :=
  (hg.smooth.continuous.mul hf).integrable_of_hasCompactSupport ((window_hasCompactSupport hg).mul_right)

lemma poleMoment_eq_cosh {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    poleMoment g = ∫ w, g w * Real.cosh (w / 2) := by
  have h1 : poleMoment g = ∫ w, g w * Real.exp (w / 2) := by
    unfold poleMoment
    rw [← integral_neg_eq_self]
    congr 1; funext w
    rw [hg.even]; congr 1; congr 1; ring
  have hA := integrable_mul_cont hg (f := fun w => Real.exp (-w / 2)) (by fun_prop)
  have hB := integrable_mul_cont hg (f := fun w => Real.exp (w / 2)) (by fun_prop)
  have : 2 * poleMoment g = ∫ w, g w * (2 * Real.cosh (w / 2)) := by
    have e : 2 * poleMoment g = (∫ w, g w * Real.exp (-w / 2)) + ∫ w, g w * Real.exp (w / 2) := by
      rw [two_mul]; nth_rewrite 2 [h1]; rfl
    rw [e, ← integral_add hA hB]
    congr 1; funext w
    rw [Real.cosh_eq]; ring_nf
  have e2 : ∫ w, g w * (2 * Real.cosh (w / 2)) = 2 * ∫ w, g w * Real.cosh (w / 2) := by
    rw [← integral_const_mul]; congr 1; funext w; ring
  linarith

theorem cosTransform_photonFree {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (hM : poleMoment g = 0) (τ : ℝ) :
    cosTransform g τ = ∫ w, g w * (Real.cos (τ * w) - Real.cosh (w / 2)) := by
  have hc := integrable_mul_cont hg (f := fun w => Real.cos (τ * w)) (by fun_prop)
  have hh := integrable_mul_cont hg (f := fun w => Real.cosh (w / 2)) (by fun_prop)
  have : ∫ w, g w * (Real.cos (τ * w) - Real.cosh (w / 2))
      = (∫ w, g w * Real.cos (τ * w)) - ∫ w, g w * Real.cosh (w / 2) := by
    rw [← integral_sub hc hh]; congr 1; funext w; ring
  rw [this, ← poleMoment_eq_cosh hg, hM, sub_zero]
  rfl

theorem abs_cosTransform_le_of_photonFree {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (hM : poleMoment g = 0)
    (τ B : ℝ) (hB : ∀ w, |w| ≤ Real.log x / 2 → |Real.cos (τ * w) - Real.cosh (w / 2)| ≤ B) :
    |cosTransform g τ| ≤ B * ∫ w, |g w| := by
  rw [cosTransform_photonFree hg hM τ]
  have hI : Integrable (fun w => g w * (Real.cos (τ * w) - Real.cosh (w / 2))) :=
    integrable_mul_cont hg (by fun_prop)
  have hgI : Integrable g := hg.smooth.continuous.integrable_of_hasCompactSupport (window_hasCompactSupport hg)
  calc |∫ w, g w * (Real.cos (τ * w) - Real.cosh (w / 2))|
      ≤ ∫ w, |g w * (Real.cos (τ * w) - Real.cosh (w / 2))| := abs_integral_le_integral_abs
    _ ≤ ∫ w, B * |g w| := by
        apply integral_mono hI.abs (hgI.abs.const_mul B)
        intro w
        simp only
        rw [abs_mul, mul_comm B]
        by_cases hw : Real.log x / 2 < |w|
        · rw [hg.support w hw]; simp
        · rw [not_lt] at hw
          exact mul_le_mul_of_nonneg_left (hB w hw) (abs_nonneg _)
    _ = B * ∫ w, |g w| := integral_const_mul _ _

lemma integral_sin_window {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (c : ℝ) :
    ∫ w, g w * Real.sin (c * w) = 0 := by
  have h : ∫ w, g w * Real.sin (c * w) = ∫ w, -(g w * Real.sin (c * w)) := by
    conv_lhs => rw [← integral_neg_eq_self]
    congr 1; funext w
    rw [hg.even, mul_neg, Real.sin_neg, mul_neg]
  rw [integral_neg] at h
  linarith

lemma fourier_window {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (ξ : ℝ) :
    FourierTransform.fourier (fun w => (g w : ℂ)) ξ = ((cosTransform g (2 * π * ξ) : ℝ) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hfun : (fun v : ℝ => Complex.exp (↑(-2 * π * v * ξ) * Complex.I) • (g v : ℂ))
      = fun v => ((g v * Real.cos (2 * π * ξ * v) : ℝ) : ℂ)
          + ((-(g v * Real.sin (2 * π * ξ * v)) : ℝ) : ℂ) * Complex.I := by
    funext v
    rw [smul_eq_mul, Complex.exp_mul_I]
    push_cast
    rw [show (-2 * (π : ℂ) * v * ξ) = -(2 * π * ξ * v) by ring, Complex.cos_neg, Complex.sin_neg]
    ring
  rw [hfun, integral_add, integral_mul_const, integral_complex_ofReal, integral_complex_ofReal,
    integral_neg, integral_sin_window hg]
  · simp [cosTransform]
  · exact (integrable_mul_cont hg (f := fun v => Real.cos (2 * π * ξ * v)) (by fun_prop)).ofReal
  · exact ((integrable_mul_cont hg (f := fun v => Real.sin (2 * π * ξ * v)) (by fun_prop)).neg.ofReal).mul_const _

lemma cosTransform_abs (g : ℝ → ℝ) (τ : ℝ) : cosTransform g |τ| = cosTransform g τ := by
  rcases abs_choice τ with h | h <;> rw [h]
  unfold cosTransform
  congr 1; funext w
  rw [neg_mul, Real.cos_neg]

/-- The window as a Schwartz function and its Fourier square in our normalisation. -/
lemma fourier_sq_window {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    (∃ S : SchwartzMap ℝ ℂ, ⇑S = fun w => (g w : ℂ)) ∧
    (fun ξ : ℝ => ‖FourierTransform.fourier (fun w => (g w : ℂ)) ξ‖ ^ 2)
      = fun ξ => cosTransform g (2 * π * ξ) ^ 2 := by
  have hcs : HasCompactSupport (fun w => (g w : ℂ)) :=
    (window_hasCompactSupport hg).comp_left Complex.ofReal_zero
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun w => (g w : ℂ)) := Complex.ofRealCLM.contDiff.comp hg.smooth
  refine ⟨⟨hcs.toSchwartzMap hsm, rfl⟩, ?_⟩
  funext ξ
  rw [fourier_window hg, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- `ĝ²` is integrable. -/
lemma integrable_cosTransform_sq {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    Integrable (fun τ => cosTransform g τ ^ 2) := by
  obtain ⟨⟨S, hS⟩, hL⟩ := fourier_sq_window hg
  have hF : Integrable (fun ξ => ‖FourierTransform.fourier S ξ‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (FourierTransform.fourier S).continuous.aestronglyMeasurable).mp
      ((FourierTransform.fourier S).memLp 2)
  rw [SchwartzMap.fourier_coe, hS, hL] at hF
  have h2 := hF.comp_mul_left' (R := (2 * π)⁻¹) (by positivity)
  refine h2.congr (Filter.Eventually.of_forall fun τ => ?_)
  simp only
  congr 2
  field_simp

/-- **Plancherel in the window normalisation**: `∫₀^∞ ĝ(τ)² dτ = π ∫ g²`. -/
theorem plancherel_window {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 = π * ∫ w, g w ^ 2 := by
  obtain ⟨⟨S, hS⟩, hL⟩ := fourier_sq_window hg
  have hP := SchwartzMap.integral_norm_sq_fourier S
  rw [SchwartzMap.fourier_coe, hS] at hP
  have hR : (fun w : ℝ => ‖(g w : ℂ)‖ ^ 2) = fun w => g w ^ 2 := by
    funext w; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hL, hR, Measure.integral_comp_mul_left (fun τ => cosTransform g τ ^ 2) (2 * π)] at hP
  have h2 : ∫ τ, cosTransform g τ ^ 2 = 2 * ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 := by
    rw [← integral_comp_abs]
    simp_rw [cosTransform_abs]
  rw [h2, smul_eq_mul, abs_of_pos (by positivity)] at hP
  field_simp at hP
  linarith [hP, Real.pi_pos]

/-- Cauchy–Schwarz on the support: `(∫|g|)² ≤ log x · ∫ g²`. -/
lemma sq_integral_abs_le {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (hx : 1 < x) :
    (∫ w, |g w|) ^ 2 ≤ Real.log x * ∫ w, g w ^ 2 := by
  set a := Real.log x / 2 with ha
  have ha0 : 0 ≤ a := by have := Real.log_pos hx; positivity
  set S := Set.Icc (-a) a
  set h : ℝ → ℝ := S.indicator (fun _ => (1 : ℝ))
  have hcont : Continuous (fun w => |g w|) := hg.smooth.continuous.abs
  have hcs : HasCompactSupport (fun w => |g w|) := by
    show HasCompactSupport ((fun t : ℝ => |t|) ∘ g)
    exact (window_hasCompactSupport hg).comp_left abs_zero
  have hgm : MemLp (fun w => |g w|) (ENNReal.ofReal 2) volume := hcont.memLp_of_hasCompactSupport hcs
  have hhm : MemLp h (ENNReal.ofReal 2) volume :=
    memLp_indicator_const _ measurableSet_Icc (1 : ℝ) (Or.inr (by simp))
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall (fun w => abs_nonneg (g w)))
    (Filter.Eventually.of_forall (fun w => Set.indicator_nonneg (fun _ _ => zero_le_one) w)) hgm hhm
  have e1 : (fun w => |g w| * h w) = fun w => |g w| := by
    funext w
    by_cases hw : w ∈ S
    · simp [h, hw]
    · have : a < |w| := by
        simp only [S, Set.mem_Icc, not_and_or, not_le] at hw
        rcases hw with h1 | h1
        · linarith [neg_abs_le w]
        · linarith [le_abs_self w]
      simp [h, hw, hg.support w this]
  have e2 : (fun w => |g w| ^ (2 : ℝ)) = fun w => g w ^ 2 := by
    funext w; rw [Real.rpow_two, sq_abs]
  have e3 : ∫ w, h w ^ (2 : ℝ) = Real.log x := by
    have : (fun w => h w ^ (2 : ℝ)) = h := by
      funext w; by_cases hw : w ∈ S <;> simp [h, hw]
    rw [this, integral_indicator_const _ measurableSet_Icc]
    simp
    rw [max_eq_left (by linarith), ha]
    ring
  rw [e1, e2, e3] at hH
  have hG : 0 ≤ ∫ w, g w ^ 2 := integral_nonneg (fun w => sq_nonneg _)
  have hL : 0 ≤ Real.log x := (Real.log_pos hx).le
  have hI : 0 ≤ ∫ w, |g w| := integral_nonneg (fun w => abs_nonneg _)
  calc (∫ w, |g w|) ^ 2 ≤ ((∫ w, g w ^ 2) ^ (1 / (2:ℝ)) * Real.log x ^ (1 / (2:ℝ))) ^ 2 :=
        pow_le_pow_left₀ hI hH 2
    _ = Real.log x * ∫ w, g w ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast (Real.log x ^ _), ← Real.rpow_mul hG,
          ← Real.rpow_mul hL]
        norm_num
        ring

lemma cos_sub_cosh_le {a T τ w : ℝ} (ha1 : a ≤ 1) (hτ : 0 ≤ τ) (hτT : τ ≤ T) (hw : |w| ≤ a) :
    |Real.cos (τ * w) - Real.cosh (w / 2)| ≤ (T ^ 2 / 2 + 1 / 4) * a ^ 2 := by
  have hw2 : w ^ 2 ≤ a ^ 2 := by
    rw [← sq_abs w]; exact pow_le_pow_left₀ (abs_nonneg w) hw 2
  have hτ2 : τ ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hτ hτT 2
  have hc1 : 1 - (τ * w) ^ 2 / 2 ≤ Real.cos (τ * w) := Real.one_sub_sq_div_two_le_cos
  have hc2 : Real.cos (τ * w) ≤ 1 := Real.cos_le_one _
  have hh1 : 1 ≤ Real.cosh (w / 2) := Real.one_le_cosh _
  have hh2 : Real.cosh (w / 2) ≤ Real.exp ((w / 2) ^ 2 / 2) := Real.cosh_le_exp_half_sq _
  have hsmall : |(w / 2) ^ 2 / 2| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    have : |w| ≤ 1 := hw.trans ha1
    have : w ^ 2 ≤ 1 := by rw [← sq_abs w]; nlinarith [abs_nonneg w]
    nlinarith
  have he := Real.abs_exp_sub_one_le hsmall
  rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ (w / 2) ^ 2 / 2)] at he
  have hexp : Real.exp ((w / 2) ^ 2 / 2) - 1 ≤ 2 * ((w / 2) ^ 2 / 2) := (le_abs_self _).trans he
  rw [abs_of_nonpos (by linarith)]
  have : (τ * w) ^ 2 ≤ T ^ 2 * a ^ 2 := by
    rw [mul_pow]; exact mul_le_mul hτ2 hw2 (sq_nonneg _) (sq_nonneg _)
  nlinarith

lemma exists_archKernel_pos : ∃ T : ℝ, 0 < T ∧ 0 < archKernel T := by
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp 70 := ⟨_, rfl⟩
  have hE0 : 0 < E := hE ▸ Real.exp_pos 70
  refine ⟨2 * E, by positivity, ?_⟩
  set z : ℂ := 1 / 4 + ((2 * E : ℝ) : ℂ) / 2 * Complex.I with hz
  have hre : z.re = 1 / 4 := by simp [hz]
  have him : z.im = E := by simp [hz]
  have hS := RH.Ostmann.sharp_digamma_strip z (by rw [hre]; norm_num) (by rw [hre]; norm_num)
  have hre_le := (Complex.abs_re_le_norm (Complex.digamma z - (Real.log (|z.im| + 2) : ℂ))).trans hS
  rw [Complex.sub_re, Complex.ofReal_re, him, abs_of_pos hE0] at hre_le
  have hγ : |Real.eulerMascheroniConstant| ≤ 1 := by
    rw [abs_of_pos (by linarith [Real.one_half_lt_eulerMascheroniConstant])]
    linarith [Real.eulerMascheroniConstant_lt_two_thirds]
  have hlog : (70 : ℝ) ≤ Real.log (E + 2) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith
  have hpi : Real.log Real.pi < 2 := by
    rw [Real.log_lt_iff_lt_exp Real.pi_pos]
    have h1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have : (4 : ℝ) < Real.exp 2 := by
      rw [show (2:ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    linarith [Real.pi_lt_d2]
  unfold archKernel
  have : (Complex.digamma (1 / 4 + ((2 * E : ℝ) : ℂ) / 2 * Complex.I)).re = (Complex.digamma z).re := rfl
  push_cast at this ⊢
  rw [this]
  have h2 := neg_abs_le ((Complex.digamma z).re - Real.log (E + 2))
  linarith

/-- **The archimedean term is nonnegative on photon-free windows at small levels.** -/
theorem arch_nonneg_of_small {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (hx : 1 < x) (hM : poleMoment g = 0)
    {T : ℝ} (hT : 0 < T) (hkT : 0 < archKernel T) (ha1 : Real.log x / 2 ≤ 1)
    (hsmall : (archKernel T - archKernel 0) * T * ((T ^ 2 / 2 + 1 / 4) * (Real.log x / 2) ^ 2) ^ 2
      * Real.log x ≤ archKernel T * π) :
    0 ≤ ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ := by
  by_cases hI : IntegrableOn (fun τ => cosTransform g τ ^ 2 * archKernel τ) (Set.Ioi 0)
  swap
  · rw [integral_undef hI]
  set G := ∫ w, g w ^ 2 with hGdef
  set B := (T ^ 2 / 2 + 1 / 4) * (Real.log x / 2) ^ 2 with hBdef
  have hG : 0 ≤ G := integral_nonneg (fun w => sq_nonneg _)
  have hsq := integrable_cosTransform_sq hg
  -- the low band
  have hlow : ∀ τ ∈ Set.Ioc (0 : ℝ) T, cosTransform g τ ^ 2 ≤ B ^ 2 * (Real.log x * G) := by
    intro τ hτ
    have hb := abs_cosTransform_le_of_photonFree hg hM τ B
      (fun w hw => cos_sub_cosh_le ha1 hτ.1.le hτ.2 hw)
    have hB0 : 0 ≤ B := by positivity
    have hC0 : 0 ≤ ∫ w, |g w| := integral_nonneg (fun w => abs_nonneg _)
    calc cosTransform g τ ^ 2 = |cosTransform g τ| ^ 2 := (sq_abs _).symm
      _ ≤ (B * ∫ w, |g w|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
      _ = B ^ 2 * (∫ w, |g w|) ^ 2 := by ring
      _ ≤ B ^ 2 * (Real.log x * G) :=
          mul_le_mul_of_nonneg_left (sq_integral_abs_le hg hx) (sq_nonneg _)
  set I₁ := ∫ τ in Set.Ioc (0 : ℝ) T, cosTransform g τ ^ 2 with hI₁
  have hI₁le : I₁ ≤ T * (B ^ 2 * (Real.log x * G)) := by
    have := setIntegral_mono_on hsq.integrableOn (integrableOn_const (by simp))
      measurableSet_Ioc hlow
    rw [setIntegral_const] at this
    simpa [Real.volume_Ioc, hT.le] using this
  have hI₁0 : 0 ≤ I₁ := setIntegral_nonneg measurableSet_Ioc (fun τ _ => sq_nonneg _)
  -- split at T
  have hU : Set.Ioi (0 : ℝ) = Set.Ioc 0 T ∪ Set.Ioi T := (Set.Ioc_union_Ioi_eq_Ioi hT.le).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) T) (Set.Ioi T) := Set.Ioc_disjoint_Ioi le_rfl
  have hsplit_k : ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ
      = (∫ τ in Set.Ioc (0 : ℝ) T, cosTransform g τ ^ 2 * archKernel τ)
        + ∫ τ in Set.Ioi T, cosTransform g τ ^ 2 * archKernel τ := by
    rw [hU] at hI ⊢
    exact setIntegral_union hdisj measurableSet_Ioi (hI.mono_set Set.subset_union_left)
      (hI.mono_set Set.subset_union_right)
  have hsplit : π * G = I₁ + ∫ τ in Set.Ioi T, cosTransform g τ ^ 2 := by
    rw [← plancherel_window hg, hU]
    exact setIntegral_union hdisj measurableSet_Ioi hsq.integrableOn hsq.integrableOn
  -- the two bands
  have hk1 : archKernel 0 * I₁ ≤ ∫ τ in Set.Ioc (0 : ℝ) T, cosTransform g τ ^ 2 * archKernel τ := by
    rw [hI₁, ← integral_const_mul]
    apply setIntegral_mono_on (hsq.integrableOn.const_mul _)
      (hI.mono_set (hU ▸ Set.subset_union_left)) measurableSet_Ioc
    intro τ hτ
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (RH.Thesis.Golden.archKernel_mono le_rfl hτ.1.le) (sq_nonneg _)
  have hk2 : archKernel T * ∫ τ in Set.Ioi T, cosTransform g τ ^ 2
      ≤ ∫ τ in Set.Ioi T, cosTransform g τ ^ 2 * archKernel τ := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on (hsq.integrableOn.const_mul _)
      (hI.mono_set (hU ▸ Set.subset_union_right)) measurableSet_Ioi
    intro τ hτ
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (RH.Thesis.Golden.archKernel_mono hT.le (le_of_lt hτ)) (sq_nonneg _)
  have hD : 0 ≤ archKernel T - archKernel 0 := sub_nonneg.mpr (RH.Thesis.Golden.archKernel_mono le_rfl hT.le)
  rw [hsplit_k]
  have key : (archKernel T - archKernel 0) * I₁ ≤ archKernel T * π * G := by
    calc (archKernel T - archKernel 0) * I₁
        ≤ (archKernel T - archKernel 0) * (T * (B ^ 2 * (Real.log x * G))) :=
          mul_le_mul_of_nonneg_left hI₁le hD
      _ = ((archKernel T - archKernel 0) * T * B ^ 2 * Real.log x) * G := by ring
      _ ≤ (archKernel T * π) * G := mul_le_mul_of_nonneg_right hsmall hG
  nlinarith [hk1, hk2, hsplit, key]

lemma primeComb_eq_zero_of_lt_two {x : ℝ} (hx : 1 < x) (hx2 : x < 2) (g : ℝ → ℝ) : primeComb x g = 0 := by
  have hf : ⌊x⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (by linarith)]; norm_num; constructor <;> linarith
  simp [primeComb, hf, ArithmeticFunction.vonMangoldt_apply_one]

/-- **The base case: photon-free positivity at every level `1 < x ≤ x₀`.** -/
theorem photonFree_base : ∃ x₀ : ℝ, 1 < x₀ ∧ ∀ x : ℝ, 1 < x → x ≤ x₀ →
    ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → 0 ≤ weilForm x g := by
  obtain ⟨T, hT, hkT⟩ := exists_archKernel_pos
  set D := archKernel T - archKernel 0
  have hD : 0 ≤ D := sub_nonneg.mpr (RH.Thesis.Golden.archKernel_mono le_rfl hT.le)
  set K := (D + 1) * T * (T ^ 2 / 2 + 1 / 4) ^ 2 with hK
  have hK0 : 0 < K := by positivity
  set a₀ := min (1 / 4) (archKernel T * π / (2 * K)) with ha₀
  have ha₀pos : 0 < a₀ := lt_min (by norm_num) (by positivity)
  have ha₀4 : a₀ ≤ 1 / 4 := min_le_left _ _
  have ha₀K : a₀ ≤ archKernel T * π / (2 * K) := min_le_right _ _
  refine ⟨Real.exp (2 * a₀), by rw [Real.one_lt_exp_iff]; linarith, ?_⟩
  intro x hx hxx₀ g hg hM
  have hlogx : Real.log x ≤ 2 * a₀ := by
    rw [← Real.log_exp (2 * a₀)]; exact Real.log_le_log (by linarith) hxx₀
  have hlog0 : 0 < Real.log x := Real.log_pos hx
  set a := Real.log x / 2 with ha
  have ha0 : 0 < a := by positivity
  have haa₀ : a ≤ a₀ := by rw [ha]; linarith
  have ha1 : a ≤ 1 := by linarith
  have hx2 : x < 2 := by
    have h1 : x ≤ Real.exp (1 / 2) := hxx₀.trans (Real.exp_le_exp.mpr (by linarith))
    have h2 : Real.exp (1 / 2) < 2 := by
      have := Real.exp_one_lt_d9
      have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_pos (1 / 2)]
    linarith
  have hsmall : D * T * ((T ^ 2 / 2 + 1 / 4) * a ^ 2) ^ 2 * Real.log x ≤ archKernel T * π := by
    have ha4 : a ^ 4 ≤ a := by
      have : a ^ 3 ≤ 1 := pow_le_one₀ ha0.le ha1
      nlinarith
    have hlx : Real.log x = 2 * a := by rw [ha]; ring
    calc D * T * ((T ^ 2 / 2 + 1 / 4) * a ^ 2) ^ 2 * Real.log x
        = 2 * (D * T * (T ^ 2 / 2 + 1 / 4) ^ 2) * (a ^ 4 * a) := by rw [hlx]; ring
      _ ≤ 2 * K * (a * a₀) := by
          apply mul_le_mul _ (mul_le_mul ha4 haa₀ ha0.le ha0.le) (by positivity) (by positivity)
          have : D * T * (T ^ 2 / 2 + 1 / 4) ^ 2 ≤ K := by
            rw [hK]; apply mul_le_mul_of_nonneg_right _ (by positivity)
            apply mul_le_mul_of_nonneg_right _ hT.le; linarith
          linarith
      _ ≤ 2 * K * a₀ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          nlinarith
      _ ≤ archKernel T * π := by
          rw [le_div_iff₀ (by positivity)] at ha₀K; linarith
  have harch := arch_nonneg_of_small hg hx hM hT hkT ha1 hsmall
  unfold weilForm
  rw [hM, primeComb_eq_zero_of_lt_two hx hx2]
  have : 0 ≤ (1 / π) * ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ :=
    mul_nonneg (by positivity) harch
  linarith

end RH.Thesis.Base
