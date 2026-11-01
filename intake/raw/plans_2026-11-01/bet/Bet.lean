import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Definitions.Def_RH_WeilParity_Sectors
import Definitions.Def_RH_WeilParity_Weil
import Definitions.Def_RH_WeilParity_Conv
import Definitions.Def_RH_WeilParity_ArchIntegrable
import Definitions.Def_RH_Thesis_WeilForm
import Definitions.Def_RH_Thesis_PhotonFree
import Definitions.Def_RH_Thesis_CC
import Theorems.Thm_RH_ConnectLeeYang_weil_conv_eq_weilForm
import Theorems.Thm_RH_Thesis_Base_window_hasCompactSupport
import Theorems.Thm_RH_Thesis_CC_integrable_cosTransform_sq
import Theorems.Thm_RH_Thesis_CC_fourier_window
import Theorems.Thm_RH_Thesis_CC_plancherel_window
import Theorems.Thm_RH_Thesis_CC_archKernel_zero_gt2
import Theorems.Thm_RH_Thesis_CC_archKernel_ge_partial
import Theorems.Thm_RH_Thesis_CC_termK_nonneg
import Vendor.Nov01.WeilBridge
import Vendor.Nov01.ConnectWeil

/-!
# Bet (intake): split the Weil form by frequency -- S1 (UV dominance), S2 (uncertainty), S3 (IR compensation)

Tom: "why don't you test your bet in lean and see".  See `BET_NOTES.md` for the verdict.

Sections: 0 verbatim Door 2 Fourier identity; A frequency split; B S1 (pointwise UV dominance, explicit T(x));
C S3 as stated is equivalent to photon-free positivity; D the S1+S2 => photon-free reduction (conditional on a
leakage constant); E S2 is false at the required strength (every fixed photon-free window violates it for large T);
F existence of a nonzero photon-free window.
-/

namespace RH.Bet.D2

open MeasureTheory RH.Thesis RH.WeilParity
open scoped FourierTransform Convolution

/-! ## Section 0: Door 2's Fourier identity, copied verbatim (intake files cannot import each other) -/

open scoped ArithmeticFunction in
/-- `P_x(τ) = Σ_{n ≤ x} Λ(n) n^{-1/2} cos(τ log n)`: the cosine transform of the prime comb. -/
noncomputable def primeSym (x τ : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n) / Real.sqrt (n : ℝ) * Real.cos (τ * Real.log (n : ℝ))

/-- The Weil kernel at level `x` on the photon-free sector: `k(τ) − 2 P_x(τ)`. -/
noncomputable def weilKernel (x τ : ℝ) : ℝ := archKernel τ - 2 * primeSym x τ

/-! Fourier inversion for the autocorrelation of a window (filled). -/

theorem ft_conv {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (ξ : ℝ) :
    𝓕 (fun u : ℝ => ((RH.WeilParity.conv g g u : ℝ) : ℂ)) ξ
      = (((RH.Thesis.cosTransform g (2 * Real.pi * ξ)) ^ 2 : ℝ) : ℂ) := by
  have hgi : Integrable g := hg.smooth.continuous.integrable_of_hasCompactSupport
    (RH.Thesis.Base.window_hasCompactSupport hg)
  have hG : Integrable (fun u : ℝ => (g u : ℂ)) := hgi.ofReal
  have hconv : (fun u : ℝ => ((RH.WeilParity.conv g g u : ℝ) : ℂ))
      = (fun u : ℝ => (g u : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun u : ℝ => (g u : ℂ)) := by
    funext u
    rw [convolution_mul, RH.ConnectLeeYang.conv_eq_integral_sub hg.even,
      show ((∫ t, g t * g (u - t) : ℝ) : ℂ) = ∫ t, ((g t * g (u - t) : ℝ) : ℂ) from
        (integral_ofReal).symm]
    simp
  rw [hconv, Real.fourier_mul_convolution_eq hG hG, RH.Thesis.Base.fourier_window hg]
  simp [sq]


theorem cosTransform_continuous_aux {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    Continuous (RH.Thesis.cosTransform g) := RH.ConnectWeil.cosTransform_continuous hg

theorem autocorr_inv {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (t : ℝ) :
    RH.WeilParity.conv g g t = (1 / (2 * Real.pi)) * ∫ r : ℝ, RH.Thesis.cosTransform g r ^ 2 * Real.cos (r * t) := by
  have hfc : Continuous (RH.WeilParity.conv g g) := RH.ConnectLeeYang.conv_continuous' hg
  have hfi : Integrable (RH.WeilParity.conv g g) :=
    hfc.integrable_of_hasCompactSupport (RH.ConnectLeeYang.conv_hasCompactSupport' hg)
  have hc2 : Integrable (fun r => RH.Thesis.cosTransform g r ^ 2) :=
    RH.Thesis.CC.integrable_cosTransform_sq hg
  have hFi : Integrable (fun u : ℝ => ((RH.WeilParity.conv g g u : ℝ) : ℂ)) := hfi.ofReal
  have hFc : Continuous (fun u : ℝ => ((RH.WeilParity.conv g g u : ℝ) : ℂ)) := Complex.continuous_ofReal.comp hfc
  have hFT : Integrable (𝓕 (fun u : ℝ => ((RH.WeilParity.conv g g u : ℝ) : ℂ))) := by
    have : (𝓕 (fun u : ℝ => ((RH.WeilParity.conv g g u : ℝ) : ℂ))) =
        fun ξ => (((RH.Thesis.cosTransform g (2 * Real.pi * ξ)) ^ 2 : ℝ) : ℂ) := funext (ft_conv hg)
    rw [this]
    exact (hc2.comp_mul_left' (by positivity : (2 * Real.pi) ≠ 0)).ofReal
  have hinv := hFc.fourierInv_fourier_eq hFi hFT
  have h0 := congrFun hinv t
  rw [Real.fourierInv_eq'] at h0
  have h1 := congrArg Complex.re h0
  have hFTe : ∀ ξ, 𝓕 (fun u : ℝ => ((RH.WeilParity.conv g g u : ℝ) : ℂ)) ξ
      = (((RH.Thesis.cosTransform g (2 * Real.pi * ξ)) ^ 2 : ℝ) : ℂ) := ft_conv hg
  simp only [hFTe] at h1
  have hc2' : Integrable (fun ξ : ℝ => RH.Thesis.cosTransform g (2 * Real.pi * ξ) ^ 2) :=
    hc2.comp_mul_left' (by positivity : (2 * Real.pi) ≠ 0)
  have hcosc : Continuous (RH.Thesis.cosTransform g) := RH.Bet.D2.cosTransform_continuous_aux hg
  have key : ∀ v : ℝ, (Complex.exp (↑(2 * Real.pi * inner ℝ v t) * Complex.I) •
      (((RH.Thesis.cosTransform g (2 * Real.pi * v)) ^ 2 : ℝ) : ℂ)).re
      = Real.cos (2 * Real.pi * v * t) * RH.Thesis.cosTransform g (2 * Real.pi * v) ^ 2 := by
    intro v
    have : inner ℝ v t = v * t := by simp [mul_comm]
    rw [this, smul_eq_mul, Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re]
    ring_nf
  have hint2 : Integrable (fun v : ℝ => Complex.exp (↑(2 * Real.pi * inner ℝ v t) * Complex.I) •
      (((RH.Thesis.cosTransform g (2 * Real.pi * v)) ^ 2 : ℝ) : ℂ)) := by
    refine Integrable.mono' hc2' ?_ ?_
    · refine Continuous.aestronglyMeasurable ?_
      have := (hcosc.comp (continuous_const.mul continuous_id : Continuous fun v : ℝ => 2 * Real.pi * v))
      fun_prop
    · refine Filter.Eventually.of_forall fun v => ?_
      rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg _)]
  have h2 : (∫ (v : ℝ), Complex.exp (↑(2 * Real.pi * inner ℝ v t) * Complex.I) •
      (((RH.Thesis.cosTransform g (2 * Real.pi * v)) ^ 2 : ℝ) : ℂ)).re
      = ∫ v : ℝ, Real.cos (2 * Real.pi * v * t) * RH.Thesis.cosTransform g (2 * Real.pi * v) ^ 2 := by
    have := integral_re hint2
    simp only [RCLike.re_to_complex] at this
    rw [← this]
    exact integral_congr_ae (Filter.Eventually.of_forall key)
  rw [h2, Complex.ofReal_re] at h1
  rw [← h1]
  have h3 := Measure.integral_comp_mul_left (fun r : ℝ => Real.cos (r * t) * RH.Thesis.cosTransform g r ^ 2)
    (2 * Real.pi)
  have h3' : ∫ v : ℝ, Real.cos (2 * Real.pi * v * t) * RH.Thesis.cosTransform g (2 * Real.pi * v) ^ 2
      = |(2 * Real.pi)⁻¹| • ∫ r : ℝ, Real.cos (r * t) * RH.Thesis.cosTransform g r ^ 2 := h3
  rw [h3', abs_of_pos (by positivity : (0:ℝ) < (2 * Real.pi)⁻¹), smul_eq_mul, one_div]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
  simp only
  ring


theorem autocorr_fourier_proof {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (t : ℝ) :
    autocorr g t = (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ), RH.Thesis.cosTransform g τ ^ 2 * Real.cos (τ * t) := by
  have hc2 : Integrable (fun r => RH.Thesis.cosTransform g r ^ 2) :=
    RH.Thesis.CC.integrable_cosTransform_sq hg
  have hcosc : Continuous (RH.Thesis.cosTransform g) := RH.ConnectWeil.cosTransform_continuous hg
  have hF : Integrable (fun r : ℝ => RH.Thesis.cosTransform g r ^ 2 * Real.cos (r * t)) := by
    refine Integrable.mono' hc2 ?_ ?_
    · exact (by fun_prop : Continuous fun r : ℝ => RH.Thesis.cosTransform g r ^ 2 * Real.cos (r * t)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun r => ?_
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _)
  have hev : ∀ r : ℝ, RH.Thesis.cosTransform g (-r) ^ 2 * Real.cos (-r * t)
      = RH.Thesis.cosTransform g r ^ 2 * Real.cos (r * t) := by
    intro r
    rw [RH.ConnectLeeYang.cosTransform_neg, neg_mul, Real.cos_neg]
  rw [← RH.ConnectLeeYang.conv_eq_autocorr hg.even, autocorr_inv hg,
    RH.ConnectLeeYang.integral_even_eq_two_mul hF hev]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  exact integral_congr_ae (Filter.Eventually.of_forall fun r => by simp only [mul_comm t r])


/-- Fourier inversion of the autocorrelation of a window: `A_g(t) = (1/π) ∫₀^∞ ĝ(τ)² cos(τt) dτ`.
(Filled. The sealed golden-kernel lemmas take it as a hypothesis `hinv`.) -/
theorem autocorr_fourier {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (t : ℝ) :
    autocorr g t = (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ), RH.Thesis.cosTransform g τ ^ 2 * Real.cos (τ * t) :=
  autocorr_fourier_proof hg t

theorem integrable_sq_cos {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (t : ℝ) :
    Integrable (fun r : ℝ => RH.Thesis.cosTransform g r ^ 2 * Real.cos (r * t)) := by
  have hc2 : Integrable (fun r => RH.Thesis.cosTransform g r ^ 2) :=
    RH.Thesis.CC.integrable_cosTransform_sq hg
  have hcosc : Continuous (RH.Thesis.cosTransform g) := RH.ConnectWeil.cosTransform_continuous hg
  refine Integrable.mono' hc2 ?_ ?_
  · exact (by fun_prop : Continuous fun r : ℝ => RH.Thesis.cosTransform g r ^ 2 * Real.cos (r * t)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun r => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _)

/-- The prime comb in Fourier form. -/
theorem primeComb_fourier {x y : ℝ} {g : ℝ → ℝ} (hg : IsWindow y g) :
    primeComb x g = (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ), RH.Thesis.cosTransform g τ ^ 2 * primeSym x τ := by
  unfold primeComb primeSym
  have h1 : ∀ τ : ℝ, RH.Thesis.cosTransform g τ ^ 2 * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      (ArithmeticFunction.vonMangoldt n) / Real.sqrt (n : ℝ) * Real.cos (τ * Real.log (n : ℝ))
      = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n) / Real.sqrt (n : ℝ) *
          (RH.Thesis.cosTransform g τ ^ 2 * Real.cos (τ * Real.log (n : ℝ))) := by
    intro τ
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => by ring
  simp_rw [h1]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, autocorr_fourier hg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => by ring
  · intro n _
    exact ((integrable_sq_cos hg (Real.log n)).integrableOn).const_mul _

/-- **Photon-free form as one Fourier integral**: `W_x(g) = (1/π) ∫₀^∞ ĝ(τ)² (k(τ) − 2 P_x(τ)) dτ`
for a window of level `x` with zero pole moment. -/
theorem weilForm_fourier {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (hpole : poleMoment g = 0) :
    weilForm x g = (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ), RH.Thesis.cosTransform g τ ^ 2 * weilKernel x τ := by
  have hA : IntegrableOn (fun τ : ℝ => RH.Thesis.cosTransform g τ ^ 2 * archKernel τ) (Set.Ioi 0) := by
    have := RH.ConnectWeil.archInt_all (ι := Unit) (y := x) (φ := fun _ => g) (fun _ => hg) () ()
    simpa only [sq] using this
  have hP : IntegrableOn (fun τ : ℝ => RH.Thesis.cosTransform g τ ^ 2 * (2 * primeSym x τ)) (Set.Ioi 0) := by
    have h2 : IntegrableOn (fun τ : ℝ => RH.Thesis.cosTransform g τ ^ 2 * primeSym x τ) (Set.Ioi 0) := by
      unfold primeSym
      have h1 : ∀ τ : ℝ, RH.Thesis.cosTransform g τ ^ 2 * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          (ArithmeticFunction.vonMangoldt n) / Real.sqrt (n : ℝ) * Real.cos (τ * Real.log (n : ℝ))
          = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n) / Real.sqrt (n : ℝ) *
              (RH.Thesis.cosTransform g τ ^ 2 * Real.cos (τ * Real.log (n : ℝ))) := by
        intro τ
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => by ring
      simp_rw [h1]
      exact integrable_finsetSum _ fun n _ => ((integrable_sq_cos hg (Real.log n)).integrableOn).const_mul _
    exact IntegrableOn.congr_fun (h2.const_mul 2) (fun τ _ => by ring) measurableSet_Ioi
  have hsub : ∫ τ in Set.Ioi (0 : ℝ), RH.Thesis.cosTransform g τ ^ 2 * weilKernel x τ
      = (∫ τ in Set.Ioi (0 : ℝ), RH.Thesis.cosTransform g τ ^ 2 * archKernel τ)
        - 2 * ∫ τ in Set.Ioi (0 : ℝ), RH.Thesis.cosTransform g τ ^ 2 * primeSym x τ := by
    unfold weilKernel
    simp_rw [mul_sub]
    rw [integral_sub hA hP]
    congr 1
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
    simp only
    ring
  rw [hsub]
  unfold weilForm
  rw [hpole, primeComb_fourier hg]
  ring
end RH.Bet.D2


namespace RH.Bet

open MeasureTheory RH.Thesis RH.Bet.D2
open scoped ArithmeticFunction

/-! ## Section A: the frequency split -/

theorem integrableOn_sq_primeSym {y : ℝ} {g : ℝ → ℝ} (hg : IsWindow y g) (x : ℝ) :
    IntegrableOn (fun τ : ℝ => cosTransform g τ ^ 2 * primeSym x τ) (Set.Ioi 0) := by
  unfold primeSym
  have h1 : ∀ τ : ℝ, cosTransform g τ ^ 2 * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      (ArithmeticFunction.vonMangoldt n) / Real.sqrt (n : ℝ) * Real.cos (τ * Real.log (n : ℝ))
      = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n) / Real.sqrt (n : ℝ) *
          (cosTransform g τ ^ 2 * Real.cos (τ * Real.log (n : ℝ))) := by
    intro τ
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => by ring
  simp_rw [h1]
  exact integrable_finsetSum _ fun n _ =>
    ((integrable_sq_cos hg (Real.log n)).integrableOn).const_mul _

theorem integrableOn_sq_arch {y : ℝ} {g : ℝ → ℝ} (hg : IsWindow y g) :
    IntegrableOn (fun τ : ℝ => cosTransform g τ ^ 2 * archKernel τ) (Set.Ioi 0) := by
  have := RH.ConnectWeil.archInt_all (ι := Unit) (y := y) (φ := fun _ => g) (fun _ => hg) () ()
  simpa only [sq] using this

theorem integrableOn_sq_weilKernel {y : ℝ} {g : ℝ → ℝ} (hg : IsWindow y g) (x : ℝ) :
    IntegrableOn (fun τ : ℝ => cosTransform g τ ^ 2 * weilKernel x τ) (Set.Ioi 0) := by
  have h := (integrableOn_sq_arch hg).sub ((integrableOn_sq_primeSym hg x).const_mul 2)
  refine h.congr_fun (fun τ _ => ?_) measurableSet_Ioi
  simp only [Pi.sub_apply, weilKernel]; ring

/-- The infrared part `(1/π) ∫_{(0,T]} ĝ² (k − 2 P_x)`. -/
noncomputable def IR (x T : ℝ) (g : ℝ → ℝ) : ℝ :=
  (1 / Real.pi) * ∫ τ in Set.Ioc (0 : ℝ) T, cosTransform g τ ^ 2 * weilKernel x τ

/-- The ultraviolet part `(1/π) ∫_{(T,∞)} ĝ² (k − 2 P_x)`. -/
noncomputable def UV (x T : ℝ) (g : ℝ → ℝ) : ℝ :=
  (1 / Real.pi) * ∫ τ in Set.Ioi T, cosTransform g τ ^ 2 * weilKernel x τ

/-- **The frequency-split identity**: `W_x(g) = IR_T(g) + UV_T(g)` for every cut `T ≥ 0`. -/
theorem weilForm_split {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (hpole : poleMoment g = 0)
    {T : ℝ} (hT : 0 ≤ T) : weilForm x g = IR x T g + UV x T g := by
  have hint := integrableOn_sq_weilKernel hg x
  rw [weilForm_fourier hg hpole]
  unfold IR UV
  rw [← mul_add, ← setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi hT)),
    Set.Ioc_union_Ioi_eq_Ioi hT]

/-! ## Section B: S1, pointwise UV dominance with explicit threshold -/

/-- `S(x) = Σ_{n ≤ x} Λ(n)/√n`. -/
noncomputable def Sx (x : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / Real.sqrt (n : ℝ)

theorem Sx_nonneg (x : ℝ) : 0 ≤ Sx x :=
  Finset.sum_nonneg fun n _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)

theorem abs_primeSym_le (x τ : ℝ) : |primeSym x τ| ≤ Sx x := by
  unfold primeSym Sx
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  have h0 : 0 ≤ Λ n / Real.sqrt (n : ℝ) :=
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)
  rw [abs_mul, abs_of_nonneg h0]
  exact mul_le_of_le_one_right h0 (Real.abs_cos_le_one _)

theorem lorentz_ge {a s : ℝ} (ha : 0 < a) (h : a ≤ s) : 1 / (2 * a) ≤ 1 / a - a / (a ^ 2 + s ^ 2) := by
  have h1 : a / (a ^ 2 + s ^ 2) ≤ 1 / (2 * a) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h2 : 1 / a = 1 / (2 * a) + 1 / (2 * a) := by field_simp; ring
  linarith

theorem termK_ge_half {n : ℕ} {τ : ℝ} (h : (n : ℝ) + 1 / 4 ≤ τ / 2) :
    1 / (2 * ((n : ℝ) + 1)) ≤ RH.Thesis.CC.termK n τ := by
  unfold RH.Thesis.CC.termK
  have ha : (0 : ℝ) < (n : ℝ) + 1 / 4 := by positivity
  have h3 := lorentz_ge ha h
  have h2 : 1 / (2 * ((n : ℝ) + 1)) ≤ 1 / (2 * ((n : ℝ) + 1 / 4)) := by
    apply one_div_le_one_div_of_le (by positivity); linarith
  linarith

/-- **A lower bound for the archimedean kernel**: `k(τ) ≥ −5.39 + ½ log(τ/2)` for `τ > 0`.
(The true growth is `log(τ/2π)`; the factor ½ is the price of a cheap Lorentzian estimate.) -/
theorem archKernel_ge_log {τ : ℝ} (hτ : 0 < τ) :
    -5.39 + (1 / 2) * Real.log (τ / 2) ≤ archKernel τ := by
  set N : ℕ := ⌊τ / 2⌋₊ with hN
  have hNle : (N : ℝ) ≤ τ / 2 := Nat.floor_le (by positivity)
  have hNlt : τ / 2 < (N : ℝ) + 1 := Nat.lt_floor_add_one _
  have h1 : ∀ n ∈ Finset.range N, 1 / (2 * ((n : ℝ) + 1)) ≤ RH.Thesis.CC.termK n τ := by
    intro n hn
    have : n + 1 ≤ N := Finset.mem_range.mp hn
    have : (n : ℝ) + 1 ≤ N := by exact_mod_cast this
    exact termK_ge_half (by linarith)
  have hharm : Real.log ((N : ℝ) + 1) ≤ ∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 1) := by
    have := log_add_one_le_harmonic N
    have e : ((harmonic N : ℚ) : ℝ) = ∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 1) := by
      simp [harmonic]
    push_cast at this
    rw [e] at this
    exact this
  have hsum : (1 / 2) * Real.log ((N : ℝ) + 1) ≤ ∑ n ∈ Finset.range N, RH.Thesis.CC.termK n τ := by
    calc (1 / 2) * Real.log ((N : ℝ) + 1) ≤ (1 / 2) * ∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 1) := by
          gcongr
      _ = ∑ n ∈ Finset.range N, 1 / (2 * ((n : ℝ) + 1)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          field_simp
      _ ≤ _ := Finset.sum_le_sum h1
  have hlog : Real.log (τ / 2) ≤ Real.log ((N : ℝ) + 1) :=
    Real.log_le_log (by positivity) hNlt.le
  have hpart := RH.Thesis.CC.archKernel_ge_partial τ N
  have h0 := RH.Thesis.CC.archKernel_zero_gt2
  linarith

theorem archKernel_ge_zero_val {τ : ℝ} (hτ : 0 ≤ τ) : -5.39 < archKernel τ := by
  have h := RH.Thesis.CC.archKernel_ge_partial τ 0
  have h0 := RH.Thesis.CC.archKernel_zero_gt2
  simp at h
  linarith

/-- The Weil kernel is bounded below by `-(5.39 + 2 S(x))` on all of `τ ≥ 0` (infrared floor). -/
theorem weilKernel_ge_floor (x : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) : -(5.39 + 2 * Sx x) ≤ weilKernel x τ := by
  have h1 := archKernel_ge_zero_val hτ
  have h2 := (abs_le.mp (abs_primeSym_le x τ)).2
  unfold weilKernel; linarith

/-- The lower bound `m_x(T)` for the Weil kernel on `τ ≥ T`. -/
noncomputable def mLow (x T : ℝ) : ℝ := -5.39 - 2 * Sx x + (1 / 2) * Real.log (T / 2)

theorem weilKernel_ge_mLow (x : ℝ) {T τ : ℝ} (hT : 0 < T) (hτ : T ≤ τ) : mLow x T ≤ weilKernel x τ := by
  have h1 := archKernel_ge_log (lt_of_lt_of_le hT hτ)
  have h2 := (abs_le.mp (abs_primeSym_le x τ)).2
  have h3 : Real.log (T / 2) ≤ Real.log (τ / 2) := Real.log_le_log (by positivity) (by linarith)
  unfold weilKernel mLow; linarith

/-- **The explicit UV threshold**: `T(x) = 2 exp(10.78 + 4 S(x))`, `S(x) = Σ_{n≤x} Λ(n)/√n`. -/
noncomputable def Tcut (x : ℝ) : ℝ := 2 * Real.exp (10.78 + 4 * Sx x)

theorem Tcut_pos (x : ℝ) : 0 < Tcut x := by unfold Tcut; positivity

theorem mLow_Tcut (x : ℝ) : mLow x (Tcut x) = 0 := by
  unfold mLow Tcut
  rw [show 2 * Real.exp (10.78 + 4 * Sx x) / 2 = Real.exp (10.78 + 4 * Sx x) by ring, Real.log_exp]
  ring

/-- **S1 (UV dominance)**: for `τ ≥ T(x)`, `k(τ) ≥ 2 P_x(τ)` pointwise; in fact
`k(τ) − 2P_x(τ) ≥ ½ log(τ/T(x))`. -/
theorem S1_uv_dominance (x : ℝ) {τ : ℝ} (hτ : Tcut x ≤ τ) : 2 * primeSym x τ ≤ archKernel τ := by
  have h := weilKernel_ge_mLow x (Tcut_pos x) hτ
  rw [mLow_Tcut] at h
  unfold weilKernel at h; linarith

theorem S1_weilKernel_nonneg (x : ℝ) {τ : ℝ} (hτ : Tcut x ≤ τ) : 0 ≤ weilKernel x τ := by
  have := S1_uv_dominance x hτ
  unfold weilKernel; linarith

/-- Crude size of the threshold: `S(x) ≤ 2 √x log x` (so `T(x) ≤ 2 exp(10.78 + 8 √x log x)`). -/
theorem sum_inv_sqrt_le (N : ℕ) : ∑ n ∈ Finset.range N, 1 / Real.sqrt ((n : ℝ) + 1) ≤ 2 * Real.sqrt N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have h1 : 1 / Real.sqrt ((N : ℝ) + 1) ≤ 2 * (Real.sqrt ((N + 1 : ℕ) : ℝ) - Real.sqrt N) := by
      push_cast
      have hs : 0 < Real.sqrt ((N : ℝ) + 1) := Real.sqrt_pos.mpr (by linarith)
      have hs2 : Real.sqrt ((N : ℝ) + 1) ^ 2 = (N : ℝ) + 1 := Real.sq_sqrt (by linarith)
      have hs3 : Real.sqrt (N : ℝ) ^ 2 = N := Real.sq_sqrt hN
      have hs4 : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
      rw [div_le_iff₀ hs]
      nlinarith [sq_nonneg (Real.sqrt ((N : ℝ) + 1) - Real.sqrt (N : ℝ) - 1 / (2 * Real.sqrt ((N : ℝ) + 1))), mul_nonneg hs.le hs4,
        sq_nonneg (Real.sqrt ((N : ℝ) + 1) - Real.sqrt N)]
    linarith


/-! ## Section C: S3, as stated, is photon-free positivity -/

/-- The positive part `(k − 2P_x)₊` of the Weil kernel. -/
noncomputable def Kpos (x τ : ℝ) : ℝ := max (weilKernel x τ) 0

/-- The negative part `(2P_x − k)₊` of the Weil kernel (S3's left-hand integrand). -/
noncomputable def Kneg (x τ : ℝ) : ℝ := max (2 * primeSym x τ - archKernel τ) 0

theorem Kneg_eq (x τ : ℝ) : Kneg x τ = max (-(weilKernel x τ)) 0 := by
  unfold Kneg weilKernel; congr 1; ring

theorem Kpos_nonneg (x τ : ℝ) : 0 ≤ Kpos x τ := le_max_right _ _
theorem Kneg_nonneg (x τ : ℝ) : 0 ≤ Kneg x τ := le_max_right _ _

theorem Kneg_eq_zero_of_ge (x : ℝ) {τ : ℝ} (hτ : Tcut x ≤ τ) : Kneg x τ = 0 := by
  rw [Kneg_eq]
  have := S1_weilKernel_nonneg x hτ
  exact max_eq_right (by linarith)

theorem sq_mul_posneg (a K : ℝ) : a * K = a * max K 0 - a * max (-K) 0 := by
  rw [← mul_sub, max_zero_sub_max_neg_zero_eq_self]

theorem integrableOn_sqKpos {y : ℝ} {g : ℝ → ℝ} (hg : IsWindow y g) (x : ℝ) {s : Set ℝ}
    (hs : s ⊆ Set.Ioi 0) (hms : MeasurableSet s) :
    IntegrableOn (fun τ => cosTransform g τ ^ 2 * Kpos x τ) s := by
  have h : IntegrableOn (fun τ => max (cosTransform g τ ^ 2 * weilKernel x τ) 0) s :=
    ((integrableOn_sq_weilKernel hg x).mono_set hs).pos_part
  refine h.congr_fun (fun τ _ => ?_) hms
  simp only [Kpos]
  rw [mul_max_of_nonneg _ _ (sq_nonneg _), mul_zero]

theorem integrableOn_sqKneg {y : ℝ} {g : ℝ → ℝ} (hg : IsWindow y g) (x : ℝ) {s : Set ℝ}
    (hs : s ⊆ Set.Ioi 0) (hms : MeasurableSet s) :
    IntegrableOn (fun τ => cosTransform g τ ^ 2 * Kneg x τ) s := by
  have h : IntegrableOn (fun τ => max (-(cosTransform g τ ^ 2 * weilKernel x τ)) 0) s :=
    ((integrableOn_sq_weilKernel hg x).mono_set hs).neg_part
  refine h.congr_fun (fun τ _ => ?_) hms
  simp only [Kneg_eq]
  rw [mul_max_of_nonneg _ _ (sq_nonneg _), mul_zero, mul_neg]

theorem setIntegral_posneg {y : ℝ} {g : ℝ → ℝ} (hg : IsWindow y g) (x : ℝ) {s : Set ℝ}
    (hs : s ⊆ Set.Ioi 0) (hms : MeasurableSet s) :
    ∫ τ in s, cosTransform g τ ^ 2 * weilKernel x τ
      = (∫ τ in s, cosTransform g τ ^ 2 * Kpos x τ) - ∫ τ in s, cosTransform g τ ^ 2 * Kneg x τ := by
  rw [← integral_sub (integrableOn_sqKpos hg x hs hms) (integrableOn_sqKneg hg x hs hms)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
  simp only [Kpos, Kneg_eq]
  exact sq_mul_posneg _ _

/-- Photon-free positivity at the single level `x`. -/
def PFAt (x : ℝ) : Prop :=
  ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → 0 ≤ weilForm x g

/-- **S3 (IR compensation), as stated**: `∫_{(0,T]} ĝ²(2P_x − k)₊ ≤ ∫_{(0,∞)} ĝ²(k − 2P_x)₊`
on photon-free windows of level `x`.  (Right-hand side over the whole ray: the positive part of the integrand,
infrared and ultraviolet together.) -/
def S3 (x T : ℝ) : Prop :=
  ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
    ∫ τ in Set.Ioc (0 : ℝ) T, cosTransform g τ ^ 2 * Kneg x τ
      ≤ ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * Kpos x τ

/-- `W_x(g) = (1/π)(∫ ĝ² K₊ − ∫ ĝ² K₋)` over the whole ray. -/
theorem weilForm_posneg {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (hpole : poleMoment g = 0) :
    weilForm x g = (1 / Real.pi) * ((∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * Kpos x τ)
      - ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * Kneg x τ) := by
  rw [weilForm_fourier hg hpole, setIntegral_posneg hg x (subset_refl _) measurableSet_Ioi]

/-- Photon-free positivity at level `x` is equivalent to `∫_{(0,∞)} ĝ² K₋ ≤ ∫_{(0,∞)} ĝ² K₊` for all windows. -/
theorem pfAt_iff_full (x : ℝ) : PFAt x ↔ ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
    ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * Kneg x τ
      ≤ ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * Kpos x τ := by
  constructor
  · intro h g hg hp
    have := h g hg hp
    rw [weilForm_posneg hg hp] at this
    have hpi : 0 < 1 / Real.pi := by positivity
    have := nonneg_of_mul_nonneg_right this hpi
    linarith
  · intro h g hg hp
    rw [weilForm_posneg hg hp]
    have := h g hg hp
    exact mul_nonneg (by positivity) (by linarith)

/-- **Photon-free positivity implies S3 at every cut `T ≥ 0`.** -/
theorem S3_of_pfAt {x : ℝ} (h : PFAt x) {T : ℝ} (_hT : 0 ≤ T) : S3 x T := by
  intro g hg hp
  have h1 := (pfAt_iff_full x).mp h g hg hp
  refine le_trans ?_ h1
  refine setIntegral_mono_set (integrableOn_sqKneg hg x (subset_refl _) measurableSet_Ioi) ?_ ?_
  · exact Filter.Eventually.of_forall fun τ => mul_nonneg (sq_nonneg _) (Kneg_nonneg x τ)
  · exact Filter.Eventually.of_forall (Set.Ioc_subset_Ioi_self : Set.Ioc (0:ℝ) T ⊆ Set.Ioi 0)

/-- **S3 at a cut `T ≥ T(x)` implies photon-free positivity at level `x`.**  (Uses S1: the negative part of the
kernel vanishes above `T(x)`, so the left-hand side of S3 is the whole negative energy.) -/
theorem pfAt_of_S3 {x T : ℝ} (hT : Tcut x ≤ T) (h : S3 x T) : PFAt x := by
  rw [pfAt_iff_full]
  intro g hg hp
  refine le_trans (le_of_eq ?_) (h g hg hp)
  have hT0 : 0 ≤ T := le_trans (Tcut_pos x).le hT
  have hint := integrableOn_sqKneg hg x (subset_refl _) (measurableSet_Ioi : MeasurableSet (Set.Ioi (0:ℝ)))
  rw [← Set.Ioc_union_Ioi_eq_Ioi hT0, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi hT0))]
  have : ∫ τ in Set.Ioi T, cosTransform g τ ^ 2 * Kneg x τ = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun τ hτ => by
      rw [Kneg_eq_zero_of_ge x (le_trans hT (le_of_lt hτ)), mul_zero]
  rw [this, add_zero]

/-- **S3 is exactly photon-free positivity** (at any cut `T ≥ T(x)`): the compensation inequality is the
whole problem, with nothing removed by the frequency split. -/
theorem S3_iff_pfAt {x T : ℝ} (hT : Tcut x ≤ T) : S3 x T ↔ PFAt x :=
  ⟨pfAt_of_S3 hT, fun h => S3_of_pfAt h (le_trans (Tcut_pos x).le hT)⟩

/-- Globally: `PhotonFreePositivity ↔ ∀ x > 1, S3 x (T(x))`. -/
theorem photonFree_iff_S3 : RH.Thesis.PhotonFree.PhotonFreePositivity ↔ ∀ x : ℝ, 1 < x → S3 x (Tcut x) :=
  ⟨fun h x hx => S3_of_pfAt (fun g hg hp => h x hx g hg hp) (Tcut_pos x).le,
   fun h x hx g hg hp => pfAt_of_S3 le_rfl (h x hx) g hg hp⟩

/-- The *local* form of S3 (right-hand side also restricted to `(0,T]`) is `IR_T ≥ 0`, which is *sufficient*
for photon-free positivity once `T ≥ T(x)` (UV is nonnegative by S1), and a priori strictly stronger. -/
theorem IR_nonneg_iff_local {x T : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    0 ≤ IR x T g ↔ ∫ τ in Set.Ioc (0 : ℝ) T, cosTransform g τ ^ 2 * Kneg x τ
      ≤ ∫ τ in Set.Ioc (0 : ℝ) T, cosTransform g τ ^ 2 * Kpos x τ := by
  unfold IR
  rw [setIntegral_posneg hg x Set.Ioc_subset_Ioi_self measurableSet_Ioc]
  constructor
  · intro h
    have := nonneg_of_mul_nonneg_right h (by positivity : 0 < 1 / Real.pi)
    linarith
  · intro h; exact mul_nonneg (by positivity) (by linarith)

theorem UV_nonneg {x T : ℝ} {g : ℝ → ℝ} (hT : Tcut x ≤ T) : 0 ≤ UV x T g := by
  unfold UV
  refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun τ hτ => ?_)
  exact mul_nonneg (sq_nonneg _) (S1_weilKernel_nonneg x (le_trans hT (le_of_lt hτ)))

theorem pfAt_of_IR_nonneg {x T : ℝ} (hT : Tcut x ≤ T)
    (h : ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → 0 ≤ IR x T g) : PFAt x := by
  intro g hg hp
  rw [weilForm_split hg hp (le_trans (Tcut_pos x).le hT)]
  exact add_nonneg (h g hg hp) (UV_nonneg hT)

/-! ## Section D: S1 + S2 (with a leakage constant) implies photon-free positivity -/

/-- High-frequency energy `U_T(g) = ∫_{(T,∞)} ĝ²`. -/
noncomputable def Uen (T : ℝ) (g : ℝ → ℝ) : ℝ := ∫ τ in Set.Ioi T, cosTransform g τ ^ 2

/-- Low-frequency energy `L_T(g) = ∫_{(0,T]} ĝ²`. -/
noncomputable def Len (T : ℝ) (g : ℝ → ℝ) : ℝ := ∫ τ in Set.Ioc (0 : ℝ) T, cosTransform g τ ^ 2

/-- The infrared floor constant `κ(x) = 5.39 + 2 S(x)`. -/
noncomputable def kappa (x : ℝ) : ℝ := 5.39 + 2 * Sx x

theorem kappa_pos (x : ℝ) : 0 < kappa x := by unfold kappa; linarith [Sx_nonneg x]

theorem Uen_nonneg (T : ℝ) (g : ℝ → ℝ) : 0 ≤ Uen T g :=
  setIntegral_nonneg measurableSet_Ioi fun _ _ => sq_nonneg _
theorem Len_nonneg (T : ℝ) (g : ℝ → ℝ) : 0 ≤ Len T g :=
  setIntegral_nonneg measurableSet_Ioc fun _ _ => sq_nonneg _

/-- **The two-sided energy estimate**: `π W_x(g) ≥ m_x(T)·U_T(g) − κ(x)·L_T(g)`. -/
theorem weilForm_ge_energy {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (hpole : poleMoment g = 0)
    {T : ℝ} (hT : 0 < T) :
    (1 / Real.pi) * (mLow x T * Uen T g - kappa x * Len T g) ≤ weilForm x g := by
  have hc : Integrable (fun τ => cosTransform g τ ^ 2) := RH.Thesis.CC.integrable_cosTransform_sq hg
  rw [weilForm_split hg hpole hT.le]
  unfold IR UV Uen Len
  have hint := integrableOn_sq_weilKernel hg x
  have hI : (-kappa x) * ∫ τ in Set.Ioc (0 : ℝ) T, cosTransform g τ ^ 2
      ≤ ∫ τ in Set.Ioc (0 : ℝ) T, cosTransform g τ ^ 2 * weilKernel x τ := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on ((hc.integrableOn).const_mul _)
      (hint.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc fun τ hτ => ?_
    have := weilKernel_ge_floor x hτ.1.le
    unfold kappa
    nlinarith [sq_nonneg (cosTransform g τ)]
  have hU : mLow x T * ∫ τ in Set.Ioi T, cosTransform g τ ^ 2
      ≤ ∫ τ in Set.Ioi T, cosTransform g τ ^ 2 * weilKernel x τ := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on ((hc.integrableOn).const_mul _)
      (hint.mono_set (Set.Ioi_subset_Ioi hT.le)) measurableSet_Ioi fun τ hτ => ?_
    have := weilKernel_ge_mLow x hT (le_of_lt hτ)
    nlinarith [sq_nonneg (cosTransform g τ)]
  have hpi : 0 ≤ 1 / Real.pi := by positivity
  nlinarith

/-- **S2 (leakage requirement at level `x`, cut `T`)**: every photon-free window of level `x` has
`κ(x)·L_T ≤ m_x(T)·U_T`, i.e. `U_T ≥ (κ/m)·L_T`.  This is the (only) form of the uncertainty principle that the
bet can use. -/
def LeakAt (x T : ℝ) : Prop :=
  ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → kappa x * Len T g ≤ mLow x T * Uen T g

/-- **S1 + S2 ⟹ photon-free positivity at level `x`.**  (This is what the bet would deliver.) -/
theorem pfAt_of_S1_S2 {x T : ℝ} (hT : 0 < T) (h : LeakAt x T) : PFAt x := by
  intro g hg hp
  refine le_trans ?_ (weilForm_ge_energy hg hp hT)
  exact mul_nonneg (by positivity) (by linarith [h g hg hp])


/-- `Σ_{n=1}^N 1/√n ≤ 2√N`, the `Icc` form of `sum_inv_sqrt_le`. -/
theorem sum_Icc_inv_sqrt_le (N : ℕ) : ∑ n ∈ Finset.Icc 1 N, 1 / Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt N := by
  have e : ∑ n ∈ Finset.range N, 1 / Real.sqrt ((n : ℝ) + 1) = ∑ n ∈ Finset.Icc 1 N, 1 / Real.sqrt (n : ℝ) := by
    rw [Finset.range_eq_Ico]
    have := Finset.sum_Ico_add' (fun i : ℕ => 1 / Real.sqrt (i : ℝ)) 0 N 1
    simpa [Nat.cast_add, Finset.Ico_add_one_right_eq_Icc] using this
  rw [← e]; exact sum_inv_sqrt_le N

/-- **Size of the threshold**: `S(x) ≤ 2 √x log x` for `x ≥ 1`, so `T(x) ≤ 2 exp(10.78 + 8 √x log x)`.
(The prime number theorem gives `S(x) ~ 2√x`, hence `log T(x) ~ 8 √x`; the cheap Lorentzian bound in
`archKernel_ge_log` loses a factor 2 against the true `log T ~ 4 √x`.) -/
theorem Sx_le {x : ℝ} (hx : 1 ≤ x) : Sx x ≤ 2 * Real.sqrt x * Real.log x := by
  unfold Sx
  set N := ⌊x⌋₊ with hN
  have hNx : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 : ∑ n ∈ Finset.Icc 1 N, Λ n / Real.sqrt (n : ℝ)
      ≤ ∑ n ∈ Finset.Icc 1 N, Real.log x * (1 / Real.sqrt (n : ℝ)) := by
    refine Finset.sum_le_sum fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnN : (n : ℝ) ≤ x := le_trans (by exact_mod_cast (Finset.mem_Icc.mp hn).2) hNx
    have hΛ : Λ n ≤ Real.log x :=
      le_trans ArithmeticFunction.vonMangoldt_le_log (Real.log_le_log (Nat.cast_pos.mpr hn1) hnN)
    rw [div_eq_mul_one_div (Λ n)]
    exact mul_le_mul_of_nonneg_right hΛ (by positivity)
  rw [← Finset.mul_sum] at h1
  have h2 := sum_Icc_inv_sqrt_le N
  have h3 : Real.sqrt (N : ℝ) ≤ Real.sqrt x := Real.sqrt_le_sqrt hNx
  nlinarith


/-! ## Section E: S2 is false at the strength the bet needs -/

section E

open Filter Topology

/-- For `φ` integrable on `(0,∞)`, `∫_{(0,T]} φ → ∫_{(0,∞)} φ`. -/
theorem tendsto_Ioc_integral {φ : ℝ → ℝ} (hφ : IntegrableOn φ (Set.Ioi 0)) :
    Tendsto (fun T => ∫ τ in Set.Ioc (0 : ℝ) T, φ τ) atTop (𝓝 (∫ τ in Set.Ioi (0 : ℝ), φ τ)) := by
  have h := intervalIntegral_tendsto_integral_Ioi 0 hφ (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop)
  refine Tendsto.congr' ?_ h
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  exact intervalIntegral.integral_of_le hT

/-- The tail `∫_{(T,∞)} φ → 0`. -/
theorem tendsto_Ioi_tail {φ : ℝ → ℝ} (hφ : IntegrableOn φ (Set.Ioi 0)) :
    Tendsto (fun T => ∫ τ in Set.Ioi T, φ τ) atTop (𝓝 0) := by
  have h2 := (tendsto_const_nhds (x := ∫ τ in Set.Ioi (0 : ℝ), φ τ)).sub (tendsto_Ioc_integral hφ)
  rw [sub_self] at h2
  refine Tendsto.congr' ?_ h2
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  have e := setIntegral_union (μ := volume) (f := φ) (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hφ.mono_set Set.Ioc_subset_Ioi_self) (hφ.mono_set (Set.Ioi_subset_Ioi hT))
  rw [Set.Ioc_union_Ioi_eq_Ioi hT] at e
  linarith

/-- **High frequencies carry no information about a fixed window**: `UV_T(g) → 0` and `IR_T(g) → W_x(g)`. -/
theorem UV_tendsto_zero {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    Tendsto (fun T => UV x T g) atTop (𝓝 0) := by
  have := (tendsto_Ioi_tail (integrableOn_sq_weilKernel hg x)).const_mul (1 / Real.pi)
  simpa [UV] using this

theorem IR_tendsto_weilForm {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (hpole : poleMoment g = 0) :
    Tendsto (fun T => IR x T g) atTop (𝓝 (weilForm x g)) := by
  have := (tendsto_Ioc_integral (integrableOn_sq_weilKernel hg x)).const_mul (1 / Real.pi)
  rw [weilForm_fourier hg hpole]
  exact this

theorem isWindow_mono {x y : ℝ} (hxy : x ≤ y) (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) :
    IsWindow y g :=
  ⟨hg.smooth, hg.even, fun w hw => hg.support w
    (lt_of_le_of_lt (by have := Real.log_le_log (by linarith) hxy; linarith) hw)⟩

/-- **No leakage constant exists.**  For every window `G ≠ 0` and every `c > 0`, the high-frequency energy of
`G` above `T` is eventually below `c` times its low-frequency energy. -/
theorem no_uniform_leakage {x0 : ℝ} {G : ℝ → ℝ} (hG : IsWindow x0 G) (hpos : 0 < ∫ w, G w ^ 2)
    {c : ℝ} (hc : 0 < c) : ∃ T0 : ℝ, ∀ T, T0 ≤ T → Uen T G < c * Len T G := by
  have hI : IntegrableOn (fun τ => cosTransform G τ ^ 2) (Set.Ioi 0) :=
    (RH.Thesis.CC.integrable_cosTransform_sq hG).integrableOn
  have hpl := RH.Thesis.CC.plancherel_window hG
  have hℓ : 0 < ∫ τ in Set.Ioi (0 : ℝ), cosTransform G τ ^ 2 := by
    rw [hpl]; exact mul_pos Real.pi_pos hpos
  set ℓ0 := ∫ τ in Set.Ioi (0 : ℝ), cosTransform G τ ^ 2 with hℓ0
  have h1 : ∀ᶠ T in atTop, Uen T G < c * (ℓ0 / 2) :=
    (tendsto_order.1 (tendsto_Ioi_tail hI)).2 _ (by positivity)
  have h2 : ∀ᶠ T in atTop, ℓ0 / 2 < Len T G :=
    (tendsto_order.1 (tendsto_Ioc_integral hI)).1 _ (by linarith)
  obtain ⟨T0, hT0⟩ := (eventually_atTop.1 (h1.and h2))
  refine ⟨T0, fun T hT => ?_⟩
  obtain ⟨a, b⟩ := hT0 T hT
  nlinarith

/-- **S2 fails at the strength S1 needs.**  Let `G` be a photon-free window at some level `x0`, not
identically zero.  Then there is a single `T0` (depending on `G` only) such that for *every* level `x ≥ x0`
and *every* cut `T ≥ T0` the leakage requirement `κ(x)·L_T(G) ≤ m_x(T)·U_T(G)` is false for `G`: the energy of
`Ĝ` above `T`, even weighted by `½ log T`, is smaller than the energy below `T` weighted by the infrared floor. -/
theorem energy_violation {x0 : ℝ} {G : ℝ → ℝ} (hG : IsWindow x0 G) (hpos : 0 < ∫ w, G w ^ 2) :
    ∃ T0 : ℝ, 0 < T0 ∧ ∀ x, ∀ T, T0 ≤ T → mLow x T * Uen T G < kappa x * Len T G := by
  have hc : Integrable (fun τ => cosTransform G τ ^ 2) := RH.Thesis.CC.integrable_cosTransform_sq hG
  have hI : IntegrableOn (fun τ => cosTransform G τ ^ 2) (Set.Ioi 0) := hc.integrableOn
  have hpl := RH.Thesis.CC.plancherel_window hG
  have hℓ : 0 < ∫ τ in Set.Ioi (0 : ℝ), cosTransform G τ ^ 2 := by
    rw [hpl]; exact mul_pos Real.pi_pos hpos
  set ℓ0 := ∫ τ in Set.Ioi (0 : ℝ), cosTransform G τ ^ 2 with hℓ0
  -- f = ĝ² (k + 5.39) is integrable on (0, ∞)
  have hf : IntegrableOn (fun τ => cosTransform G τ ^ 2 * (archKernel τ + 5.39)) (Set.Ioi 0) := by
    have := (integrableOn_sq_arch hG).add (hI.const_mul 5.39)
    refine this.congr_fun (fun τ _ => ?_) measurableSet_Ioi
    simp only [Pi.add_apply]; ring
  have h1 : ∀ᶠ T in atTop, ∫ τ in Set.Ioi T, cosTransform G τ ^ 2 * (archKernel τ + 5.39) < 5.39 * (ℓ0 / 2) :=
    (tendsto_order.1 (tendsto_Ioi_tail hf)).2 _ (by positivity)
  have h2 : ∀ᶠ T in atTop, ℓ0 / 2 < Len T G :=
    (tendsto_order.1 (tendsto_Ioc_integral hI)).1 _ (by linarith)
  obtain ⟨T0, hT0⟩ := (eventually_atTop.1 (h1.and (h2.and (eventually_ge_atTop (1 : ℝ)))))
  refine ⟨max T0 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun x T hT => ?_⟩
  obtain ⟨a, b, c1⟩ := hT0 T (le_trans (le_max_left _ _) hT)
  have hTpos : 0 < T := lt_of_lt_of_le one_pos c1
  -- m_x(T) U_T(G) ≤ ∫_{(T,∞)} ĝ² (k + 5.39)
  have hmU : mLow x T * Uen T G ≤ ∫ τ in Set.Ioi T, cosTransform G τ ^ 2 * (archKernel τ + 5.39) := by
    unfold Uen
    rw [← integral_const_mul]
    refine setIntegral_mono_on ((hc.integrableOn).const_mul _)
      (hf.mono_set (Set.Ioi_subset_Ioi hTpos.le)) measurableSet_Ioi fun τ hτ => ?_
    have hτpos : 0 < τ := lt_trans hTpos hτ
    have hk := archKernel_ge_log hτpos
    have hlog : Real.log (T / 2) ≤ Real.log (τ / 2) := Real.log_le_log (by positivity) (by linarith [hτ.out])
    have hS := Sx_nonneg x
    have hm : mLow x T ≤ archKernel τ + 5.39 := by unfold mLow; linarith
    nlinarith [sq_nonneg (cosTransform G τ)]
  have hκ : (5.39 : ℝ) ≤ kappa x := by unfold kappa; linarith [Sx_nonneg x]
  have hL := Len_nonneg T G
  nlinarith

/-- The `Len`/`Uen` form: for a photon-free window, `LeakAt` fails for all `x ≥ x0` and all `T ≥ T0`. -/
theorem not_leakAt_of_window {x0 : ℝ} (hx0 : 1 < x0) {G : ℝ → ℝ} (hG : IsWindow x0 G)
    (hp : poleMoment G = 0) (hpos : 0 < ∫ w, G w ^ 2) :
    ∃ T0 : ℝ, 0 < T0 ∧ ∀ x, x0 ≤ x → ∀ T, T0 ≤ T → ¬ LeakAt x T := by
  obtain ⟨T0, hT0, h⟩ := energy_violation hG hpos
  refine ⟨T0, hT0, fun x hx T hT hleak => ?_⟩
  have := hleak G (isWindow_mono hx hx0 hG) hp
  exact absurd (h x T hT) (not_lt.mpr this)

end E

/-! ## Section F: a nonzero photon-free window exists (at every level `x ≥ e^8`) -/

section F

noncomputable def bumpF : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- An even smooth bump, supported in `|w| < 2`, equal to `2` at `0`. -/
noncomputable def B1 (w : ℝ) : ℝ := bumpF w + bumpF (-w)

/-- The same bump dilated by 2: supported in `|w| < 4`. -/
noncomputable def B2 (w : ℝ) : ℝ := B1 (w / 2)

theorem B1_smooth : ContDiff ℝ (⊤ : ℕ∞) B1 :=
  bumpF.contDiff.add (bumpF.contDiff.comp contDiff_neg)

theorem B2_smooth : ContDiff ℝ (⊤ : ℕ∞) B2 :=
  B1_smooth.comp (contDiff_id.div_const 2)

theorem B1_even (w : ℝ) : B1 (-w) = B1 w := by
  unfold B1; rw [neg_neg, add_comm]

theorem B2_even (w : ℝ) : B2 (-w) = B2 w := by
  unfold B2; rw [neg_div, B1_even]

theorem bumpF_zero_of {w : ℝ} (h : 2 ≤ |w|) : bumpF w = 0 := by
  apply bumpF.zero_of_le_dist
  rw [Real.dist_eq, sub_zero]; exact h

theorem B1_zero_of {w : ℝ} (h : 2 ≤ |w|) : B1 w = 0 := by
  unfold B1
  rw [bumpF_zero_of h, bumpF_zero_of (by rwa [abs_neg])]; ring

theorem B2_zero_of {w : ℝ} (h : 4 ≤ |w|) : B2 w = 0 := by
  unfold B2
  apply B1_zero_of
  rw [abs_div, abs_two]; linarith

theorem B1_nonneg (w : ℝ) : 0 ≤ B1 w := add_nonneg bumpF.nonneg bumpF.nonneg

theorem B2_nonneg (w : ℝ) : 0 ≤ B2 w := B1_nonneg _

theorem B1_zero_val : B1 0 = 2 := by
  have : bumpF 0 = 1 := bumpF.one_of_mem_closedBall (by simp [bumpF])
  unfold B1; rw [neg_zero, this]; norm_num

theorem B2_zero_val : B2 0 = 2 := by unfold B2; rw [zero_div, B1_zero_val]

theorem B1_three : B1 3 = 0 := B1_zero_of (by rw [abs_of_pos (by norm_num)]; norm_num)

theorem B2_three_pos : 0 < B2 3 := by
  unfold B2 B1
  have : 0 < bumpF (3 / 2) := bumpF.pos_of_mem_ball (by simp [bumpF, abs_of_pos]; norm_num)
  have := bumpF.nonneg (x := -(3 / 2) )
  linarith [bumpF.nonneg (x := 3/2), show (0:ℝ) ≤ bumpF (-(3/2)) from bumpF.nonneg]

theorem B1_cont : Continuous B1 := B1_smooth.continuous
theorem B2_cont : Continuous B2 := B2_smooth.continuous

theorem B1_cs : HasCompactSupport B1 :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) 2) fun w hw => by
    apply B1_zero_of
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, not_le] at hw
    exact hw.le

theorem B2_cs : HasCompactSupport B2 :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) 4) fun w hw => by
    apply B2_zero_of
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, not_le] at hw
    exact hw.le

theorem poleInt_B1 : Integrable (fun w => B1 w * Real.exp (-w / 2)) :=
  (B1_cont.mul (by fun_prop)).integrable_of_hasCompactSupport B1_cs.mul_right

theorem poleInt_B2 : Integrable (fun w => B2 w * Real.exp (-w / 2)) :=
  (B2_cont.mul (by fun_prop)).integrable_of_hasCompactSupport B2_cs.mul_right

theorem M1_pos : 0 < poleMoment B1 := by
  unfold poleMoment
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0)
    (B1_cont.mul (by fun_prop)) B1_cs.mul_right (fun w => mul_nonneg (B1_nonneg w) (Real.exp_pos _).le) ?_
  simp [B1_zero_val]

theorem M2_pos : 0 < poleMoment B2 := by
  unfold poleMoment
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0)
    (B2_cont.mul (by fun_prop)) B2_cs.mul_right (fun w => mul_nonneg (B2_nonneg w) (Real.exp_pos _).le) ?_
  simp [B2_zero_val]

/-- The photon-free combination `G = M(B2)·B1 − M(B1)·B2`. -/
noncomputable def G0 (w : ℝ) : ℝ := poleMoment B2 * B1 w - poleMoment B1 * B2 w

theorem G0_pole : poleMoment G0 = 0 := by
  unfold poleMoment G0
  have e : ∀ w : ℝ, (poleMoment B2 * B1 w - poleMoment B1 * B2 w) * Real.exp (-w / 2)
      = poleMoment B2 * (B1 w * Real.exp (-w / 2)) - poleMoment B1 * (B2 w * Real.exp (-w / 2)) := by
    intro w; ring
  simp_rw [e]
  rw [integral_sub (poleInt_B1.const_mul _) (poleInt_B2.const_mul _), integral_const_mul, integral_const_mul]
  unfold poleMoment; ring

theorem G0_cont : Continuous G0 :=
  (continuous_const.mul B1_cont).sub (continuous_const.mul B2_cont)

theorem G0_zero_of {w : ℝ} (h : 4 ≤ |w|) : G0 w = 0 := by
  unfold G0
  rw [B1_zero_of (by linarith), B2_zero_of h]; ring

theorem G0_cs : HasCompactSupport G0 :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) 4) fun w hw => by
    apply G0_zero_of
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, not_le] at hw
    exact hw.le

theorem G0_window {x : ℝ} (hx : Real.exp 8 ≤ x) : IsWindow x G0 := by
  have hlog : 8 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 8) hx
    rwa [Real.log_exp] at this
  refine ⟨?_, ?_, fun w hw => G0_zero_of (by linarith)⟩
  · exact (contDiff_const.mul B1_smooth).sub (contDiff_const.mul B2_smooth)
  · intro w; unfold G0; rw [B1_even, B2_even]

theorem G0_int_pos : 0 < ∫ w, G0 w ^ 2 := by
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 3)
    (G0_cont.pow 2) ?_ (fun w => sq_nonneg _) ?_
  · exact G0_cs.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  · have : G0 3 = -(poleMoment B1 * B2 3) := by unfold G0; rw [B1_three]; ring
    have h : G0 3 ≠ 0 := by
      rw [this]; exact neg_ne_zero.mpr (mul_pos M1_pos B2_three_pos).ne'
    exact pow_ne_zero 2 h

/-- **A nonzero photon-free window exists at every level `x ≥ e^8`.** -/
theorem exists_photonFree_window :
    ∃ G : ℝ → ℝ, (∀ x : ℝ, Real.exp 8 ≤ x → IsWindow x G) ∧ poleMoment G = 0 ∧ 0 < ∫ w, G w ^ 2 :=
  ⟨G0, fun _ hx => G0_window hx, G0_pole, G0_int_pos⟩

/-- **The bet fails: for every level `x ≥ e^8` and every cut `T ≥ T₀` (one absolute `T₀`), the leakage
requirement S2 is false.**  Hence S1 + S2 can never certify photon-free positivity through
`pfAt_of_S1_S2` once `T₀ ≤ T(x)`. -/
theorem bet_S2_fails :
    ∃ T0 : ℝ, 0 < T0 ∧ ∀ x : ℝ, Real.exp 8 ≤ x → ∀ T : ℝ, T0 ≤ T → ¬ LeakAt x T := by
  have hx0 : 1 < Real.exp 8 := Real.one_lt_exp_iff.mpr (by norm_num)
  exact not_leakAt_of_window hx0 (G0_window le_rfl) G0_pole G0_int_pos

end F

end RH.Bet
