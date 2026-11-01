-- VENDORED from intake/raw/plans_2026-11-01/connect_leeyang/WeilBridge.lean@ccc75e8 (whole file, lines reordered 20-44, 1-19, 45-342: the import block first, then the header comment, so the vendored module starts with its imports; namespace RH.ConnectLeeYang): the module laid out at Gate A as Plans.Nov01.WeilBridge, minus the
-- declarations frozen in [], namespaces {'ClassicalRH': 'RH.Thesis', 'RHClose': 'RH.Thesis', 'RiemannHypothesis': 'RH.Thesis', 'Framework': 'RH.Thesis.Framework', 'RicciBrandt167': 'RH.Thesis.RicciBrandt167'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit23w2. Do not edit; regenerate.
import Mathlib.Analysis.Fourier.Convolution
import Definitions.Def_RH_WeilParity_Weil
import Definitions.Def_RH_WeilParity_Conv
import Definitions.Def_RH_WeilParity_Sectors
import Definitions.Def_RH_WeilParity_ArchIntegrable
import Definitions.Def_RH_Thesis_WeilForm
import Definitions.Def_RH_Thesis_Zeros
import Definitions.Def_RH_Thesis_PhotonFree
import Definitions.Def_RH_Hub
import Theorems.Thm_RH_Thesis_weil_criterion_windows_proved
import Theorems.Thm_RH_Hub_leaf_iff_stability
import Theorems.Thm_RH_Hub_leaf_iff_mathlibRH
import Theorems.Thm_RH_Hub_leaf_iff_photonFree
import Theorems.Thm_RH_WeilParity_conv_eq_convolution
import Theorems.Thm_RH_WeilParity_conv_continuous
import Theorems.Thm_RH_WeilParity_conv_hasCompactSupport
import Theorems.Thm_RH_Thesis_Base_plancherel_window
import Theorems.Thm_RH_Thesis_Base_fourier_window
import Theorems.Thm_RH_Thesis_Base_window_hasCompactSupport
import Theorems.Thm_RH_Thesis_Base_integrable_mul_cont
import Theorems.Thm_RH_Thesis_CC_integrable_cosTransform_sq
import Theorems.Thm_RH_FreeItems_archWeight_eq_digamma
import Theorems.Thm_RH_FreeItems_cosTransform_eq_fourier
import Theorems.Thm_RH_FreeItems_archIntegrable_conv

/-
WeilBridge.lean (connect_leeyang)

Bridge between the two sealed formalisations of Weil positivity:
  RH.WeilParity  (explicit-formula side:  weil, conv, IsTest, EvenSectorPositive)
  RH.Thesis      (window side:  weilForm, IsWindow, StabilityHypothesis).

Main identity (weil_conv_eq_weilForm_vendored): for x > 1 and a window g at level x,
  weil (conv g g) = weilForm x g,
assuming only `ArchIntegrable (conv g g)` (which is also discharged by the sealed
`RH.FreeItems.archIntegrable_conv`, see weil_conv_eq_weilForm').

Consequence (riemannHypothesis_of_evenSector): EvenSectorPositive (+ ArchIntegrable) gives Mathlib's
RiemannHypothesis, with no `WeilCriterion` and no `OddSectorPositive`.

Everything is built from sealed statements and Mathlib: Plancherel and the Schwartz structure of windows
come from RH.Thesis.Base.plancherel_window; the Fourier transform of a convolution comes from
Mathlib.Analysis.Fourier.Convolution; the pole term uses Mathlib's `integral_convolution`.
-/
namespace RH.ConnectLeeYang

open MeasureTheory
open scoped ArithmeticFunction ComplexConjugate Convolution

section Basics

variable {x : ℝ} {g : ℝ → ℝ}

theorem cosTransform_eq (g : ℝ → ℝ) (r : ℝ) :
    RH.WeilParity.cosTransform g r = RH.Thesis.cosTransform g r := rfl

theorem conv_eq_autocorr_neg (g : ℝ → ℝ) (u : ℝ) :
    RH.WeilParity.conv g g u = RH.Thesis.autocorr g (-u) := by
  simp [RH.WeilParity.conv, RH.Thesis.autocorr, sub_eq_add_neg]

theorem autocorr_neg_of_even (he : ∀ w, g (-w) = g w) (t : ℝ) :
    RH.Thesis.autocorr g (-t) = RH.Thesis.autocorr g t := by
  unfold RH.Thesis.autocorr
  rw [← integral_neg_eq_self (fun w => g w * g (w + -t)) volume]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  simp only [he]
  have : g (-w + -t) = g (w + t) := by rw [← neg_add, he]
  rw [this]

theorem conv_eq_autocorr (he : ∀ w, g (-w) = g w) (u : ℝ) :
    RH.WeilParity.conv g g u = RH.Thesis.autocorr g u := by
  rw [conv_eq_autocorr_neg, autocorr_neg_of_even he]

theorem conv_vanish (hg : RH.Thesis.IsWindow x g) {u : ℝ} (hu : Real.log x < |u|) :
    RH.WeilParity.conv g g u = 0 := by
  unfold RH.WeilParity.conv
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [Pi.zero_apply]
  by_cases hy : Real.log x / 2 < |y|
  · rw [hg.support y hy]; simp
  · rw [hg.support (y - u) ?_]; simp
    have := abs_sub_abs_le_abs_sub u y
    rw [abs_sub_comm] at this
    have hy' := not_lt.mp hy
    linarith

theorem primeTerm_conv (hx : 1 < x) (hg : RH.Thesis.IsWindow x g) :
    RH.WeilParity.primeTerm (RH.WeilParity.conv g g) = 2 * RH.Thesis.primeComb x g := by
  unfold RH.WeilParity.primeTerm RH.Thesis.primeComb
  have hx0 : 0 < x := by linarith
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊x⌋₊)]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [conv_eq_autocorr hg.even, show -Real.log (n : ℝ) = -(Real.log (n : ℝ)) from rfl,
      conv_eq_autocorr hg.even, autocorr_neg_of_even hg.even]
    ring
  · intro n hn
    by_cases h0 : n = 0
    · subst h0; simp
    · have h1 : ⌊x⌋₊ < n := by
        by_contra hle
        exact hn (Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr h0, not_lt.mp hle⟩)
      have hxn : x < (n : ℝ) := by
        have := Nat.lt_floor_add_one x
        have h2 : (⌊x⌋₊ : ℝ) + 1 ≤ n := by exact_mod_cast h1
        linarith
      have hlog : Real.log x < Real.log n := Real.log_lt_log hx0 hxn
      have hlog0 : 0 ≤ Real.log n := le_trans (Real.log_nonneg hx.le) hlog.le
      rw [conv_vanish hg (u := Real.log n) (by rw [abs_of_nonneg hlog0]; exact hlog),
        conv_vanish hg (u := -Real.log n) (by rw [abs_neg, abs_of_nonneg hlog0]; exact hlog)]
      simp

theorem conv_eq_integral_sub (he : ∀ w, g (-w) = g w) (u : ℝ) :
    RH.WeilParity.conv g g u = ∫ t, g t * g (u - t) := by
  unfold RH.WeilParity.conv
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only
  rw [← he (u - y), neg_sub]

theorem integral_conv_mul_exp (hg : RH.Thesis.IsWindow x g) (s : ℝ) :
    ∫ u, RH.WeilParity.conv g g u * Real.exp (s * u)
      = (∫ w, g w * Real.exp (s * w)) ^ 2 := by
  have hG : Integrable (fun w => g w * Real.exp (s * w)) :=
    RH.Thesis.Base.integrable_mul_cont hg (by fun_prop)
  have h1 : ∀ u, RH.WeilParity.conv g g u * Real.exp (s * u)
      = ((fun w => g w * Real.exp (s * w)) ⋆[ContinuousLinearMap.mul ℝ ℝ]
          (fun w => g w * Real.exp (s * w))) u := by
    intro u
    rw [convolution_mul, conv_eq_integral_sub hg.even, ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only
    have : Real.exp (s * u) = Real.exp (s * t) * Real.exp (s * (u - t)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this]; ring
  rw [integral_congr_ae (Filter.Eventually.of_forall h1), integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hG hG]
  simp [sq]

theorem conv_continuous' (hg : RH.Thesis.IsWindow x g) : Continuous (RH.WeilParity.conv g g) :=
  RH.WeilParity.conv_continuous (hg.smooth.continuous) (RH.Thesis.Base.window_hasCompactSupport hg)
    (hg.smooth.continuous)

theorem conv_hasCompactSupport' (hg : RH.Thesis.IsWindow x g) :
    HasCompactSupport (RH.WeilParity.conv g g) :=
  RH.WeilParity.conv_hasCompactSupport (RH.Thesis.Base.window_hasCompactSupport hg)
    (RH.Thesis.Base.window_hasCompactSupport hg)

theorem poleTerm_conv (hg : RH.Thesis.IsWindow x g) :
    RH.WeilParity.poleTerm (RH.WeilParity.conv g g) = 2 * RH.Thesis.poleMoment g ^ 2 := by
  have hI : ∀ c : ℝ, Integrable (fun u => RH.WeilParity.conv g g u * Real.exp (c * u)) := fun c =>
    ((conv_continuous' hg).mul (by fun_prop)).integrable_of_hasCompactSupport
      ((conv_hasCompactSupport' hg).mul_right)
  have hM : ∫ w, g w * Real.exp ((1 / 2) * w) = RH.Thesis.poleMoment g := by
    unfold RH.Thesis.poleMoment
    rw [← integral_neg_eq_self (fun w => g w * Real.exp ((1 / 2) * w)) volume]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only [hg.even]
    congr 2; ring
  have hM' : ∫ w, g w * Real.exp ((-1 / 2) * w) = RH.Thesis.poleMoment g := by
    unfold RH.Thesis.poleMoment
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only
    congr 2; ring
  unfold RH.WeilParity.poleTerm
  have : ∀ u, RH.WeilParity.conv g g u * (Real.exp (u / 2) + Real.exp (-u / 2))
      = RH.WeilParity.conv g g u * Real.exp ((1 / 2) * u)
        + RH.WeilParity.conv g g u * Real.exp ((-1 / 2) * u) := by
    intro u
    rw [mul_add]
    congr 3 <;> ring
  rw [integral_congr_ae (Filter.Eventually.of_forall this), integral_add (hI _) (hI _),
    integral_conv_mul_exp hg, integral_conv_mul_exp hg, hM, hM']
  ring

end Basics

section Arch

variable {x : ℝ} {g : ℝ → ℝ}

theorem digammaC_conj (z : ℂ) :
    RH.WeilParity.digammaC (conj z) = conj (RH.WeilParity.digammaC z) := by
  unfold RH.WeilParity.digammaC
  have hΓ : (conj ∘ Complex.Gamma ∘ conj) = Complex.Gamma := by
    funext z; simp [Function.comp, Complex.Gamma_conj]
  have hd : deriv Complex.Gamma (conj z) = conj (deriv Complex.Gamma z) := by
    have := congrFun (deriv_conj_conj (f := Complex.Gamma)) (conj z)
    rw [hΓ] at this
    simpa using this
  rw [hd, Complex.Gamma_conj, map_div₀]

theorem archWeight_neg (r : ℝ) : RH.WeilParity.archWeight (-r) = RH.WeilParity.archWeight r := by
  unfold RH.WeilParity.archWeight
  have : (1 / 4 + (((-r) / 2 : ℝ) : ℂ) * Complex.I) = conj (1 / 4 + ((r / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    simp only [map_div₀, map_one, map_ofNat]
    push_cast
    ring
  rw [this, digammaC_conj]
  simp

open scoped FourierTransform in
theorem cosTransform_conv (hg : RH.Thesis.IsWindow x g) (r : ℝ) :
    RH.WeilParity.cosTransform (RH.WeilParity.conv g g) r = (RH.Thesis.cosTransform g r) ^ 2 := by
  have hgi : Integrable g := hg.smooth.continuous.integrable_of_hasCompactSupport
    (RH.Thesis.Base.window_hasCompactSupport hg)
  have hG : Integrable (fun u : ℝ => (g u : ℂ)) := hgi.ofReal
  have hconv : (fun u : ℝ => ((RH.WeilParity.conv g g u : ℝ) : ℂ))
      = (fun u : ℝ => (g u : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun u : ℝ => (g u : ℂ)) := by
    funext u
    rw [convolution_mul, conv_eq_integral_sub hg.even,
      show ((∫ t, g t * g (u - t) : ℝ) : ℂ) = ∫ t, ((g t * g (u - t) : ℝ) : ℂ) from
        (integral_ofReal).symm]
    simp
  rw [RH.FreeItems.cosTransform_eq_fourier (conv_continuous' hg) (conv_hasCompactSupport' hg) r,
    hconv, Real.fourier_mul_convolution_eq hG hG, RH.Thesis.Base.fourier_window hg,
    show 2 * Real.pi * (r / (2 * Real.pi)) = r by field_simp]
  simp [sq]

theorem integral_even_eq_two_mul {F : ℝ → ℝ} (hF : Integrable F) (he : ∀ r, F (-r) = F r) :
    ∫ r, F r = 2 * ∫ r in Set.Ioi (0 : ℝ), F r := by
  have h1 : ∫ r in Set.Iic (0 : ℝ), F r = ∫ r in Set.Ioi (0 : ℝ), F r := by
    have := integral_comp_neg_Iic (0 : ℝ) F
    simp only [he, neg_zero] at this
    exact this
  rw [← integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hF, Set.compl_Ioi, h1]
  ring

theorem cosTransform_neg (r : ℝ) (g : ℝ → ℝ) :
    RH.Thesis.cosTransform g (-r) = RH.Thesis.cosTransform g r := by
  unfold RH.Thesis.cosTransform
  simp [neg_mul, Real.cos_neg]

theorem archKernel_eq (τ : ℝ) :
    RH.Thesis.archKernel τ = RH.WeilParity.archWeight τ - Real.log Real.pi := by
  rw [RH.FreeItems.archWeight_eq_digamma]
  unfold RH.Thesis.archKernel
  push_cast
  rfl

theorem archTerm_conv (hg : RH.Thesis.IsWindow x g)
    (harch : RH.WeilParity.ArchIntegrable (RH.WeilParity.conv g g)) :
    RH.WeilParity.archTerm (RH.WeilParity.conv g g)
      = (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ),
          RH.Thesis.cosTransform g τ ^ 2 * RH.Thesis.archKernel τ) := by
  have hA : Integrable (fun r => RH.Thesis.cosTransform g r ^ 2 * RH.WeilParity.archWeight r) := by
    have := harch
    unfold RH.WeilParity.ArchIntegrable at this
    simpa only [cosTransform_conv hg] using this
  have hc2 : Integrable (fun r => RH.Thesis.cosTransform g r ^ 2) :=
    RH.Thesis.CC.integrable_cosTransform_sq hg
  have hev : ∀ r, RH.Thesis.cosTransform g (-r) ^ 2 * RH.WeilParity.archWeight (-r)
      = RH.Thesis.cosTransform g r ^ 2 * RH.WeilParity.archWeight r := by
    intro r; rw [cosTransform_neg, archWeight_neg]
  have hpl := RH.Thesis.Base.plancherel_window hg
  have hconv0 : RH.WeilParity.conv g g 0 = ∫ w, g w ^ 2 := by
    simp [RH.WeilParity.conv, sq]
  have hsplit : ∫ τ in Set.Ioi (0 : ℝ), RH.Thesis.cosTransform g τ ^ 2 * RH.Thesis.archKernel τ
      = (∫ τ in Set.Ioi (0 : ℝ), RH.Thesis.cosTransform g τ ^ 2 * RH.WeilParity.archWeight τ)
        - Real.log Real.pi * ∫ τ in Set.Ioi (0 : ℝ), RH.Thesis.cosTransform g τ ^ 2 := by
    rw [← integral_const_mul, ← integral_sub hA.integrableOn (hc2.integrableOn.const_mul _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
    simp only [archKernel_eq]
    ring
  unfold RH.WeilParity.archTerm
  simp only [cosTransform_conv hg, hconv0]
  rw [integral_even_eq_two_mul hA hev, hsplit, hpl]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

end Arch

theorem isTest_of_window {x : ℝ} {g : ℝ → ℝ} (hg : RH.Thesis.IsWindow x g) : RH.WeilParity.IsTest g :=
  ⟨hg.smooth, RH.Thesis.Base.window_hasCompactSupport hg⟩

section Bridge

variable {x : ℝ} {g : ℝ → ℝ}

/-- **The bridge.** On a window `g` at level `x > 1`, the Weil functional of the convolution square
(`RH.WeilParity`, the explicit formula) is exactly the thesis's truncated Weil form (`RH.Thesis`).
The only analytic hypothesis is the integrability of the archimedean integrand of `conv g g`. -/
theorem weil_conv_eq_weilForm_vendored (hx : 1 < x) (hg : RH.Thesis.IsWindow x g)
    (harch : RH.WeilParity.ArchIntegrable (RH.WeilParity.conv g g)) :
    RH.WeilParity.weil (RH.WeilParity.conv g g) = RH.Thesis.weilForm x g := by
  unfold RH.WeilParity.weil RH.Thesis.weilForm
  rw [poleTerm_conv hg, primeTerm_conv hx hg, archTerm_conv hg harch]
  ring

/-- Same bridge with no extra hypothesis: `ArchIntegrable` of every convolution square of a test
function is the sealed `RH.FreeItems.archIntegrable_conv`. -/
theorem weil_conv_eq_weilForm' (hx : 1 < x) (hg : RH.Thesis.IsWindow x g) :
    RH.WeilParity.weil (RH.WeilParity.conv g g) = RH.Thesis.weilForm x g :=
  weil_conv_eq_weilForm_vendored hx hg (RH.FreeItems.archIntegrable_conv (isTest_of_window hg))

/-- The even sector of Weil positivity implies the thesis's stability hypothesis. -/
theorem stability_of_evenSector
    (harch : ∀ g : ℝ → ℝ, RH.WeilParity.IsTest g → RH.WeilParity.ArchIntegrable (RH.WeilParity.conv g g))
    (heven : RH.WeilParity.EvenSectorPositive) : RH.Thesis.StabilityHypothesis := by
  intro x hx g hg
  rw [← weil_conv_eq_weilForm_vendored hx hg (harch g (isTest_of_window hg))]
  exact heven g (isTest_of_window hg) hg.even

/-- **RH from the even sector alone**: removes `WeilCriterion` and `OddSectorPositive` from
`RH.WeilParity.riemannHypothesis_of_sectors`. -/
theorem riemannHypothesis_of_evenSector
    (harch : ∀ g : ℝ → ℝ, RH.WeilParity.IsTest g → RH.WeilParity.ArchIntegrable (RH.WeilParity.conv g g))
    (heven : RH.WeilParity.EvenSectorPositive) : _root_.RiemannHypothesis :=
  RH.Hub.leaf_iff_mathlibRH.mp (RH.Hub.leaf_iff_stability.mpr (stability_of_evenSector harch heven))

/-- RH from the even sector alone, with `harch` discharged by the sealed `archIntegrable_conv`. -/
theorem riemannHypothesis_of_evenSector'_vendored (heven : RH.WeilParity.EvenSectorPositive) :
    _root_.RiemannHypothesis :=
  riemannHypothesis_of_evenSector (fun _ hg => RH.FreeItems.archIntegrable_conv hg) heven

/-- Conversely the thesis's stability hypothesis gives positivity of the Weil functional on the
convolution squares of windows (so the bridge is an identity of the two positivity statements on
windows). -/
theorem weil_conv_nonneg_of_stability (hS : RH.Thesis.StabilityHypothesis) (hx : 1 < x)
    (hg : RH.Thesis.IsWindow x g) : 0 ≤ RH.WeilParity.weil (RH.WeilParity.conv g g) := by
  rw [weil_conv_eq_weilForm' hx hg]
  exact hS x hx g hg

/-- Photon-free corollary: even-sector positivity restricted to (even) test functions with zero pole
moment gives the thesis's `PhotonFreePositivity`. -/
theorem photonFreePositivity_of_evenSector_vendored
    (harch : ∀ g : ℝ → ℝ, RH.WeilParity.IsTest g → RH.WeilParity.ArchIntegrable (RH.WeilParity.conv g g))
    (hpf : ∀ g : ℝ → ℝ, RH.WeilParity.IsTest g → (∀ u, g (-u) = g u) →
      RH.Thesis.poleMoment g = 0 → 0 ≤ RH.WeilParity.weil (RH.WeilParity.conv g g)) :
    RH.Thesis.PhotonFree.PhotonFreePositivity := by
  intro x hx g hg hpole
  rw [← weil_conv_eq_weilForm_vendored hx hg (harch g (isTest_of_window hg))]
  exact hpf g (isTest_of_window hg) hg.even hpole

/-- RH from photon-free even-sector positivity. -/
theorem riemannHypothesis_of_photonFreeEvenSector
    (harch : ∀ g : ℝ → ℝ, RH.WeilParity.IsTest g → RH.WeilParity.ArchIntegrable (RH.WeilParity.conv g g))
    (hpf : ∀ g : ℝ → ℝ, RH.WeilParity.IsTest g → (∀ u, g (-u) = g u) →
      RH.Thesis.poleMoment g = 0 → 0 ≤ RH.WeilParity.weil (RH.WeilParity.conv g g)) :
    _root_.RiemannHypothesis :=
  RH.Hub.leaf_iff_mathlibRH.mp (RH.Hub.leaf_iff_photonFree.mpr (photonFreePositivity_of_evenSector_vendored harch hpf))

end Bridge

end RH.ConnectLeeYang
