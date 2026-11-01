import Mathlib.NumberTheory.LSeries.RiemannZeta
import Definitions.Def_RH_WeilParity_Sectors
import Definitions.Def_RH_WeilParity_Weil
import Definitions.Def_RH_WeilParity_Conv
import Definitions.Def_RH_WeilParity_ArchIntegrable
import Definitions.Def_RH_Thesis_WeilForm
import Definitions.Def_RH_Thesis_PhotonFree
import Definitions.Def_RH_Hub
import Definitions.Def_RH_Thesis_Throat
import Theorems.Thm_RH_ConnectLeeYang_riemannHypothesis_of_evenSector'
import Theorems.Thm_RH_ConnectLeeYang_weil_conv_eq_weilForm
import Theorems.Thm_RH_FreeItems_archIntegrable_conv
import Theorems.Thm_RH_Hub_leaf_iff_stability
import Theorems.Thm_RH_Hub_leaf_iff_mathlibRH
import Theorems.Thm_RH_Hub_leaf_iff_photonFree
import Theorems.Thm_RH_Thesis_Base_window_hasCompactSupport
import Theorems.Thm_RH_Thesis_CC_integrable_cosTransform_sq
import Theorems.Thm_RH_Thesis_CC_hasSum_t0
import Theorems.Thm_RH_Thesis_Transfer_weilForm_eq_of_le
import Theorems.Thm_RH_Thesis_CC_fourier_window
import Vendor.Nov01.WeilBridge
import Vendor.Nov01.ConnectWeil
import Theorems.Thm_RH_Stitch_B2_photonFree_le_two
import Theorems.Thm_RH_Stitch_riemannHypothesis_of_widen_core
import Theorems.Thm_RH_ConnectWeil_riemannHypothesis_of_matrices
import Definitions.Def_RH_ConnectWeil
import Definitions.Def_RH_Thesis_Transfer
import Definitions.Def_RH_Thesis_CC

/-!
# Door 2: even-sector positivity (intake, `sorry` allowed)

`RH.WeilParity.EvenSectorPositive : ∀ g, IsTest g → (∀ u, g (-u) = g u) → 0 ≤ weil (conv g g)`.

Sealed: `riemannHypothesis_of_evenSector' : EvenSectorPositive → RiemannHypothesis`.
This file proves the converse (so the door is exactly RH, nothing weaker), then reduces the door
to smaller named statements, each labelled in `LEDGER.md` as filled / believed true / false / RH-strength.
-/

namespace RH.Door2

open MeasureTheory RH.Thesis RH.WeilParity
open scoped FourierTransform Convolution

/-! ## Part A: the door is exactly RH -/

/-- An even test function is a window at a suitable level. -/
theorem isWindow_of_isTest {g : ℝ → ℝ} (hg : IsTest g) (he : ∀ u, g (-u) = g u) :
    ∃ x : ℝ, 1 < x ∧ IsWindow x g := by
  obtain ⟨hs, hc⟩ := hg
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨Real.exp (2 * |R| + 2), ?_, ?_, he, ?_⟩
  · exact Real.one_lt_exp_iff.mpr (by positivity)
  · exact hs
  · intro w hw
    rw [Real.log_exp] at hw
    by_contra hne
    have : w ∈ tsupport g := subset_tsupport _ (Function.mem_support.mpr hne)
    have := hR this
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
    have := le_abs_self R
    linarith [abs_nonneg R]

/-- **RH implies the even sector.** (Every even test function is a window, and RH gives the
stability hypothesis, which is the bridge identity.) -/
theorem evenSectorPositive_of_rh (h : _root_.RiemannHypothesis) : EvenSectorPositive := by
  intro g hg he
  obtain ⟨x, hx, hw⟩ := isWindow_of_isTest hg he
  have hS : StabilityHypothesis := RH.Hub.leaf_iff_stability.mp (RH.Hub.leaf_iff_mathlibRH.mpr h)
  rw [RH.ConnectLeeYang.weil_conv_eq_weilForm hx hw (RH.FreeItems.archIntegrable_conv hg)]
  exact hS x hx g hw

/-- **The door is exactly RH.** -/
theorem evenSectorPositive_iff_rh : EvenSectorPositive ↔ _root_.RiemannHypothesis :=
  ⟨RH.ConnectLeeYang.riemannHypothesis_of_evenSector', evenSectorPositive_of_rh⟩


/-- Sealed `PhotonFreePositivity` is the same door. -/
theorem evenSector_iff_photonFree : EvenSectorPositive ↔ PhotonFree.PhotonFreePositivity :=
  evenSectorPositive_iff_rh.trans (RH.Hub.leaf_iff_mathlibRH.symm.trans RH.Hub.leaf_iff_photonFree)

/-- The sealed integer widening hole, as a sufficient condition for the door. -/
theorem evenSector_of_widen_core
    (hcore : ∀ n : ℕ, 2 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) →
      ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → 0 ≤ weilForm (n : ℝ) g) :
    EvenSectorPositive :=
  evenSectorPositive_of_rh (RH.Stitch.riemannHypothesis_of_widen_core hcore)

/-- The sealed finite-matrix form: for every finite family of windows of level `n+1`, `A₀ ≥ 0` on `c^⊥`. -/
theorem evenSector_of_matrices
    (hmat : ∀ n : ℕ, 2 ≤ n → ∀ (N : ℕ) (φ : Fin N → ℝ → ℝ), (∀ i, IsWindow ((n : ℝ) + 1) (φ i)) →
      RH.ConnectWeil.PFMat (n : ℝ) φ) :
    EvenSectorPositive :=
  evenSectorPositive_of_rh (RH.ConnectWeil.riemannHypothesis_of_matrices hmat)

/-! ## Part B: the Fourier side -/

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
  have hcosc : Continuous (RH.Thesis.cosTransform g) := RH.Door2.cosTransform_continuous_aux hg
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

/-! ## Part C: refuted route, pointwise kernel domination -/

/-- `k(0) < 0`. -/
theorem archKernel_zero_neg : archKernel 0 < 0 := by
  have h0 : ∀ n, RH.Thesis.CC.t0 n ≤ 0 := by
    intro n
    unfold RH.Thesis.CC.t0
    have : (1:ℝ) / ((n:ℝ)+1) ≤ 1 / ((n:ℝ) + 1/4) := by
      apply one_div_le_one_div_of_le (by positivity); linarith
    linarith
  have hle := hasSum_le h0 RH.Thesis.CC.hasSum_t0 hasSum_zero
  nlinarith [Real.one_half_lt_eulerMascheroniConstant,
    Real.log_pos (show (1:ℝ) < Real.pi by linarith [Real.pi_gt_three])]

/-- **Pointwise domination of the prime kernel by the archimedean one is false** at every level:
`weilKernel x 0 ≤ k(0) < 0`. Positivity must come from the window constraint (exponential type), not
from the sign of the kernel. -/
theorem weilKernel_zero_neg (x : ℝ) : weilKernel x 0 < 0 := by
  have hp : 0 ≤ primeSym x 0 := by
    unfold primeSym
    apply Finset.sum_nonneg
    intro n _
    simp only [zero_mul, Real.cos_zero, mul_one]
    exact div_nonneg (ArithmeticFunction.vonMangoldt_nonneg) (Real.sqrt_nonneg _)
  unfold weilKernel
  linarith [archKernel_zero_neg]

theorem not_kernelNonneg (x : ℝ) : ¬ (∀ τ : ℝ, 0 ≤ τ → 0 ≤ weilKernel x τ) := by
  intro h
  exact absurd (h 0 le_rfl) (not_le.mpr (weilKernel_zero_neg x))

/-! ## Part D: Krein / positive-measure representation -/

/-- **Positive-measure (Krein) representation at level `x`:** on windows of level `x` the Weil form is the
integral of `ĝ²` against one positive measure. In the RH case this measure is the zero measure `Σ_γ δ_γ`. -/
def KreinRep (x : ℝ) : Prop :=
  ∃ μ : Measure ℝ, ∀ g : ℝ → ℝ, IsWindow x g →
    Integrable (fun τ => RH.Thesis.cosTransform g τ ^ 2) μ ∧ weilForm x g = ∫ τ, RH.Thesis.cosTransform g τ ^ 2 ∂μ

/-- Easy direction (filled): a positive representation at every level is the even sector. -/
theorem evenSector_of_kreinRep (h : ∀ x : ℝ, 1 < x → KreinRep x) : EvenSectorPositive := by
  intro g hg he
  obtain ⟨x, hx, hw⟩ := isWindow_of_isTest hg he
  obtain ⟨μ, hμ⟩ := h x hx
  rw [RH.ConnectLeeYang.weil_conv_eq_weilForm hx hw (RH.FreeItems.archIntegrable_conv hg), (hμ g hw).2]
  exact integral_nonneg fun τ => sq_nonneg _

theorem isWindow_mono {x y : ℝ} (hxy : x ≤ y) (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) : IsWindow y g :=
  ⟨hg.smooth, hg.even, fun w hw => hg.support w
    (lt_of_le_of_lt (by have := Real.log_le_log (by linarith) hxy; linarith) hw)⟩

/-- A representation at a higher level restricts to a lower one (same measure). -/
theorem kreinRep_mono {x y : ℝ} (hxy : x ≤ y) (hx : 1 < x) (h : KreinRep y) : KreinRep x := by
  obtain ⟨μ, hμ⟩ := h
  refine ⟨μ, fun g hg => ?_⟩
  obtain ⟨h1, h2⟩ := hμ g (isWindow_mono hxy hx hg)
  refine ⟨h1, ?_⟩
  rw [← h2]
  exact (RH.Thesis.Transfer.weilForm_eq_of_le hx hxy hg).symm

/-- Converse (the explicit formula `Σ_ρ`; RH-strength: this is RH ⟹ Krein). -/
theorem kreinRep_of_rh (h : _root_.RiemannHypothesis) (x : ℝ) (hx : 1 < x) : KreinRep x := by
  sorry

/-! ## Part E: the first prime -/

/-- Photon-free positivity at levels `2 < x ≤ 3` (one prime power: `n = 2`). Sealed up to `x ≤ 2`
(`RH.Stitch.B2.photonFree_le_two`). By `widen_core_iff` this is `widen_core 2`. TRUE (receipt
`2026-11-01_widen_budget`: the level-3 gap is `λ(3) = 9.45e-4`, `μ₁(A₀)/λ(3) = 1.0003`), but a numerical
proof needs a certificate at that margin, and the gaps then shrink doubly exponentially
(`λ(4)` about `1e-7`, `λ(5)` about `1e-12`). Not RH-strength for a fixed bound; not an `∀ x` route. -/
theorem photonFree_two_three : ∀ x : ℝ, 2 < x → x ≤ 3 →
    ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → 0 ≤ weilForm x g := by
  sorry

end RH.Door2
