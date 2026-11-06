import Mathlib
import Definitions.Def_RH_Thesis_WeilForm
import Definitions.Def_RH_Thesis_CC
import Theorems.Thm_RH_Thesis_CC_hasSum_termK
import Theorems.Thm_RH_Thesis_CC_termK_nonneg
import Theorems.Thm_RH_Thesis_CC_plancherel_window
import Theorems.Thm_RH_Thesis_CC_fourier_window
import Theorems.Thm_RH_Thesis_CC_integrable_cosTransform_sq
import Theorems.Thm_RH_Thesis_CC_window_hasCompactSupport
import Theorems.Thm_RH_ConnectWeil_archWin_all
import Theorems.Thm_RH_FreeItems_cosTransform_decay

/-!
# The archimedean term as a Lévy jump energy (2026-11-02)

Tom: "so do you deploy a sonnet to fix all of them" (the digamma bypasses of `digamma_harmonics/MAP.md`; this is item B7 / ranked #1,
the Lévy form of the archimedean term, absent from the DAG).

Port of the thesis's `lean_rh_final/RiemannHypothesis/LevyEnergy.lean` (copy-and-fix; intake copy
`intake/raw/thesis_rh/lean_rh_final/RiemannHypothesis/LevyEnergy.lean`, thesis write-up `proof.md` 2026-09-01, instrument 255) onto the
DAG's own definitions (`RH.Thesis.archKernel`, `autocorr`, `cosTransform`, `weilForm`, `RH.Thesis.CC.termK`) and sealed nodes.
Intake file, not built; checked with the lean-lsp tools only.

The thesis file stands on `TheSwing`, `Assembly`, `ArchIntegrability` and `ArchKernel` (not in the DAG). Here those are replaced by:

* the series `k(τ) = k(0) + Σ termK n τ`: sealed `hasSum_termK` (the thesis re-derives it from the Euler series);
* integrability of `ĝ²` and Plancherel: sealed `integrable_cosTransform_sq`, `plancherel_window`;
* integrability of `ĝ² k`: sealed `RH.ConnectWeil.archWin_all`;
* continuity of `ĝ`: sealed `FreeItems.cosTransform_decay`;
* Wiener–Khinchin at a real shift: NEW proof (the thesis goes through the Fourier transform of the autocorrelation and
  `Assembly.autocorr_isWindow`); here Mathlib's Schwartz Plancherel `SchwartzMap.integral_inner_fourier_fourier` is applied to
  `g` and its translate `g(· + u)`, with the sealed `fourier_window`.

## What is proved (all with `propext`, `Classical.choice`, `Quot.sound` only)

* `autocorr_eq_spectral_real` : `A_g(u) = (1/π) ∫₀^∞ ĝ(τ)² cos(τu) dτ`  (Wiener–Khinchin at a real shift).
* `sq_sub_autocorr_nonneg` : `‖g‖² − A_g(u) ≥ 0`.
* `termK_eq_integral` : `termK n τ = ∫₀^∞ 2 e^{−(2n+½)u} (1 − cos τu) du`.
* `pairing_term` : `(1/π) ∫₀^∞ ĝ² termK n = ∫₀^∞ 2 e^{−(2n+½)u} (‖g‖² − A_g(u)) du`.
* `arch_eq_levy` (★) : `(1/π) ∫₀^∞ ĝ² k = k(0)‖g‖² + Σ_n levyTerm g n`, every `levyTerm g n ≥ 0`.
* `arch_ge_k0` : `(1/π) ∫₀^∞ ĝ² k ≥ k(0)‖g‖²`.
* `weilForm_eq_ground_state` : `W_x(g) = 2M₀² + E(g) + C_x(g) + (k(0) − 2S_x)‖g‖²`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace RH.Thesis.LevyEnergy

open MeasureTheory Filter Topology RH.Thesis RH.Thesis.CC
open scoped FourierTransform ArithmeticFunction

/-! ## Part I — Wiener–Khinchin at a real shift -/

/-- A window has compact support (sealed `window_hasCompactSupport`). -/
theorem hcs_of_window {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) : HasCompactSupport g :=
  RH.Thesis.CC.window_hasCompactSupport hg

/-- The cosine transform of a window is continuous. -/
theorem cosTransform_continuous {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    Continuous (cosTransform g) := by
  have := (RH.FreeItems.cosTransform_decay (g := g) hg.smooth (hcs_of_window hg)).1
  exact this

/-- `ĝ(−τ) = ĝ(τ)`. -/
theorem cosTransform_neg' (g : ℝ → ℝ) (τ : ℝ) : cosTransform g (-τ) = cosTransform g τ := by
  unfold cosTransform
  congr 1
  funext w
  rw [show -τ * w = -(τ * w) from by ring, Real.cos_neg]


/-- Parseval for a window against its translate: `∫ ĝ(2πξ)² e^{2πiξu} dξ = A_g(u)` (complex form). -/
theorem parseval_translate {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (u : ℝ) :
    (∫ ξ : ℝ, ((cosTransform g (2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ)
        * Complex.exp (((2 * Real.pi * ξ * u : ℝ) : ℂ) * Complex.I))
      = ((autocorr g u : ℝ) : ℂ) := by
  have hcs : HasCompactSupport (fun w => (g w : ℂ)) :=
    (hcs_of_window hg).comp_left Complex.ofReal_zero
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun w => (g w : ℂ)) := Complex.ofRealCLM.contDiff.comp hg.smooth
  have hcs' : HasCompactSupport (fun w => (g (w + u) : ℂ)) :=
    hcs.comp_homeomorph (Homeomorph.addRight u)
  have hsm' : ContDiff ℝ (⊤ : ℕ∞) (fun w => (g (w + u) : ℂ)) :=
    hsm.comp (contDiff_id.add contDiff_const)
  set S : SchwartzMap ℝ ℂ := hcs.toSchwartzMap hsm with hS
  set T : SchwartzMap ℝ ℂ := hcs'.toSchwartzMap hsm' with hT
  have hP := SchwartzMap.integral_inner_fourier_fourier S T
  have hSc : (⇑S) = fun w => (g w : ℂ) := rfl
  have hTc : (⇑T) = fun w => (g (w + u) : ℂ) := rfl
  have hFS : ∀ ξ, 𝓕 (⇑S) ξ = ((cosTransform g (2 * Real.pi * ξ) : ℝ) : ℂ) := by
    intro ξ; rw [hSc]; exact RH.Thesis.CC.fourier_window hg ξ
  have hFT : ∀ ξ, 𝓕 (⇑T) ξ = Complex.exp (((2 * Real.pi * ξ * u : ℝ) : ℂ) * Complex.I)
      * ((cosTransform g (2 * Real.pi * ξ) : ℝ) : ℂ) := by
    intro ξ
    have hS' : 𝓕 (⇑S) ξ = ((cosTransform g (2 * Real.pi * ξ) : ℝ) : ℂ) := hFS ξ
    rw [Real.fourier_real_eq_integral_exp_smul] at hS' ⊢
    rw [← hS', hTc, hSc, ← MeasureTheory.integral_const_mul]
    set F : ℝ → ℂ := fun v => Complex.exp (((2 * Real.pi * ξ * u : ℝ) : ℂ) * Complex.I)
        * (Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) • (g v : ℂ)) with hF
    have hshift := MeasureTheory.integral_add_right_eq_self (μ := volume)
      (fun v : ℝ => Complex.exp (↑(-2 * Real.pi * (v - u) * ξ) * Complex.I) • (g v : ℂ)) u
    refine Eq.trans ?_ (hshift.trans ?_)
    · refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
      simp only [add_sub_cancel_right]
    · refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
      simp only [smul_eq_mul]
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
  have hL : ∀ ξ : ℝ, inner ℂ ((𝓕 S) ξ) ((𝓕 T) ξ)
      = ((cosTransform g (2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ)
        * Complex.exp (((2 * Real.pi * ξ * u : ℝ) : ℂ) * Complex.I) := by
    intro ξ
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, hFS, hFT]
    simp only [RCLike.inner_apply, Complex.conj_ofReal]
    push_cast
    ring
  have hR : ∀ w : ℝ, inner ℂ (S w) (T w) = ((g w * g (w + u) : ℝ) : ℂ) := by
    intro w
    show inner ℂ (g w : ℂ) (g (w + u) : ℂ) = _
    simp only [RCLike.inner_apply, Complex.conj_ofReal]
    push_cast
    ring
  simp_rw [hL, hR] at hP
  rw [hP, integral_complex_ofReal]
  rfl

/-- Fourier inversion of the window's autocorrelation at the point `u`:
`∫ ĝ(2πw)² cos(2πwu) dw = A_g(u)`. -/
theorem integral_cosTransform_sq_cos_scaled {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (u : ℝ) :
    (∫ w : ℝ, cosTransform g (2 * Real.pi * w) ^ 2 * Real.cos (2 * Real.pi * w * u))
      = autocorr g u := by
  have hne : (2 * Real.pi) ≠ 0 := by positivity
  have hhi : Integrable (fun ξ : ℝ => cosTransform g (2 * Real.pi * ξ) ^ 2) :=
    (RH.Thesis.CC.integrable_cosTransform_sq hg).comp_mul_left' hne
  have hcont : Continuous (fun ξ : ℝ => ((cosTransform g (2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ)
        * Complex.exp (((2 * Real.pi * ξ * u : ℝ) : ℂ) * Complex.I)) := by
    have hc := cosTransform_continuous hg
    fun_prop
  have hint : Integrable (fun ξ : ℝ => ((cosTransform g (2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ)
        * Complex.exp (((2 * Real.pi * ξ * u : ℝ) : ℂ) * Complex.I)) := by
    refine hhi.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => ?_)
    rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _)]
  have h := congrArg Complex.re (parseval_translate hg u)
  have h2 := integral_re hint
  simp only [RCLike.re_to_complex] at h2
  rw [← h2] at h
  rw [Complex.ofReal_re] at h
  rw [← h]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only
  rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- **Wiener–Khinchin at a real shift**: `A_g(u) = (1/π)∫₀^∞ ĝ(τ)² cos(τu) dτ`. -/
theorem autocorr_eq_spectral_real {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (u : ℝ) :
    autocorr g u = (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ),
      cosTransform g τ ^ 2 * Real.cos (τ * u) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hreal := integral_cosTransform_sq_cos_scaled hg u
  set F : ℝ → ℝ := fun τ => cosTransform g τ ^ 2 * Real.cos (τ * u) with hFdef
  have hcm : (∫ w : ℝ, cosTransform g (2 * Real.pi * w) ^ 2 * Real.cos (2 * Real.pi * w * u))
      = ∫ w : ℝ, F (2 * Real.pi * w) := by
    congr 1
  have hscale : (∫ w : ℝ, F (2 * Real.pi * w)) = |(2 * Real.pi)⁻¹| • ∫ τ : ℝ, F τ :=
    MeasureTheory.Measure.integral_comp_mul_left F (2 * Real.pi)
  have hF_even : ∀ τ, F (-τ) = F τ := by
    intro τ
    simp only [hFdef]
    rw [cosTransform_neg', show -τ * u = -(τ * u) by ring, Real.cos_neg]
  have hfold : (∫ τ : ℝ, F τ) = 2 * ∫ τ in Set.Ioi (0 : ℝ), F τ := by
    have habs : (fun τ : ℝ => F τ) = fun τ : ℝ => F |τ| := by
      funext τ
      rcases abs_cases τ with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [h1]
      · rw [h1, hF_even]
    conv_lhs => rw [habs]
    exact integral_comp_abs (f := F)
  rw [hcm, hscale, hfold, abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹),
    smul_eq_mul] at hreal
  rw [← hreal]
  field_simp

/-- `‖g‖² − A_g(u) = ½‖g(·+u) − g‖² ≥ 0`. -/
theorem sq_sub_autocorr_nonneg {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (u : ℝ) :
    0 ≤ (∫ w, g w ^ 2) - autocorr g u := by
  have hgc : Continuous g := hg.smooth.continuous
  have hsupp : HasCompactSupport g := hcs_of_window hg
  have hsq : HasCompactSupport (fun w => g w ^ 2) :=
    hsupp.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  have h2 : Integrable (fun w => g w ^ 2) := (hgc.pow 2).integrable_of_hasCompactSupport hsq
  have h2s : Integrable (fun w => g (w + u) ^ 2) := by
    have := h2.comp_add_right u
    simpa using this
  have hcross : Integrable (fun w => g w * g (w + u)) := by
    exact (hgc.mul (hgc.comp (continuous_id.add continuous_const))).integrable_of_hasCompactSupport
      hsupp.mul_right
  have hshift : (∫ w, g (w + u) ^ 2) = ∫ w, g w ^ 2 :=
    MeasureTheory.integral_add_right_eq_self (fun w => g w ^ 2) u
  have hsq : (∫ w, (g (w + u) - g w) ^ 2) = 2 * (∫ w, g w ^ 2) - 2 * autocorr g u := by
    have hexp : (fun w => (g (w + u) - g w) ^ 2)
        = fun w => g (w + u) ^ 2 + g w ^ 2 - 2 * (g w * g (w + u)) := by
      funext w; ring
    have hsum : Integrable (fun w => g (w + u) ^ 2 + g w ^ 2) := h2s.add h2
    rw [hexp, MeasureTheory.integral_sub hsum (hcross.const_mul 2),
      MeasureTheory.integral_add h2s h2, MeasureTheory.integral_const_mul, hshift]
    unfold autocorr
    ring
  have hnn : 0 ≤ ∫ w, (g (w + u) - g w) ^ 2 := integral_nonneg fun w => sq_nonneg _
  linarith

/-! ## Part II — the archimedean kernel as a series of Lorentzian tails (sealed `hasSum_termK`) -/

/-- The Lorentzian tails are summable (sealed `hasSum_termK`). -/
theorem summable_termK (τ : ℝ) : Summable (fun n : ℕ => termK n τ) :=
  (RH.Thesis.CC.hasSum_termK τ).summable

/-- **The kernel series**: `k(τ) = k(0) + Σ_n termK n τ`. -/
theorem archKernel_series (τ : ℝ) : archKernel τ = archKernel 0 + ∑' n : ℕ, termK n τ := by
  rw [(RH.Thesis.CC.hasSum_termK τ).tsum_eq]; ring

/-- Each Lorentzian tail is continuous in `τ`. -/
theorem termK_continuous (n : ℕ) : Continuous (termK n) := by
  unfold termK
  have hp : ∀ τ : ℝ, ((n : ℝ) + 1 / 4) ^ 2 + (τ / 2) ^ 2 ≠ 0 := fun τ => by positivity
  exact continuous_const.sub (continuous_const.div (by fun_prop) hp)

/-! ## Part III — the Lorentzian tail is the Laplace transform of `1 − cos` -/

/-- `∫₀^∞ e^{−bu} du = 1/b`. -/
theorem integral_exp_neg_Ioi (b : ℝ) (hb : 0 < b) :
    (∫ u in Set.Ioi (0 : ℝ), Real.exp (-b * u)) = 1 / b := by
  have := integral_exp_mul_Ioi (a := -b) (by linarith) 0
  rw [this]
  simp

/-- `∫₀^∞ e^{−bu} cos(τu) du = b/(b² + τ²)`. -/
theorem integral_exp_neg_cos_Ioi (b τ : ℝ) (hb : 0 < b) :
    (∫ u in Set.Ioi (0 : ℝ), Real.exp (-b * u) * Real.cos (τ * u)) = b / (b ^ 2 + τ ^ 2) := by
  have hare : (-(b : ℂ) + (τ : ℂ) * Complex.I).re < 0 := by simp; linarith
  have hint := integrableOn_exp_mul_complex_Ioi hare 0
  have hval := integral_exp_mul_complex_Ioi hare 0
  have hpt : ∀ u : ℝ, (Complex.exp ((-(b : ℂ) + (τ : ℂ) * Complex.I) * u)).re
      = Real.exp (-b * u) * Real.cos (τ * u) := by
    intro u
    rw [Complex.exp_re]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.neg_re,
      Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_zero, add_zero, zero_add, sub_self, neg_zero]
  have hre := integral_re hint
  rw [hval] at hre
  simp only [RCLike.re_to_complex] at hre
  simp_rw [hpt] at hre
  rw [hre]
  have hnorm : Complex.normSq (-(b : ℂ) + (τ : ℂ) * Complex.I) = b ^ 2 + τ ^ 2 := by
    simp [Complex.normSq_apply]
    ring
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [Complex.div_re, hnorm]
  simp only [Complex.neg_re, Complex.one_re, Complex.neg_im, Complex.one_im, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, add_zero, zero_add,
    sub_self, neg_zero]
  ring

/-- **The Lorentzian tail as a Laplace transform**:
`termK n τ = ∫₀^∞ 2e^{−(2n+½)u}(1 − cos τu) du`. -/
theorem termK_eq_integral (n : ℕ) (τ : ℝ) :
    termK n τ = ∫ u in Set.Ioi (0 : ℝ),
      2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u) * (1 - Real.cos (τ * u)) := by
  set b : ℝ := 2 * (n : ℝ) + 1 / 2 with hbdef
  have hb : 0 < b := by rw [hbdef]; positivity
  have hI1 : IntegrableOn (fun u : ℝ => Real.exp (-b * u)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hI2 : IntegrableOn (fun u : ℝ => Real.exp (-b * u) * Real.cos (τ * u)) (Set.Ioi 0) := by
    have hmul : IntegrableOn (fun u : ℝ => Real.cos (τ * u) * Real.exp (-b * u)) (Set.Ioi 0) := by
      refine Integrable.bdd_mul (c := 1) hI1 ?_ ?_
      · exact (by fun_prop : Continuous fun u : ℝ => Real.cos (τ * u)).aestronglyMeasurable.restrict
      · filter_upwards with u
        simpa using Real.abs_cos_le_one (τ * u)
    exact hmul.congr (Filter.Eventually.of_forall fun u => mul_comm _ _)
  have hsplit : (∫ u in Set.Ioi (0 : ℝ), 2 * Real.exp (-b * u) * (1 - Real.cos (τ * u)))
      = 2 * ((∫ u in Set.Ioi (0 : ℝ), Real.exp (-b * u))
          - ∫ u in Set.Ioi (0 : ℝ), Real.exp (-b * u) * Real.cos (τ * u)) := by
    rw [← MeasureTheory.integral_sub hI1 hI2, ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    ring
  rw [hsplit, integral_exp_neg_Ioi b hb, integral_exp_neg_cos_Ioi b τ hb]
  unfold termK
  rw [hbdef]
  have hp : (0 : ℝ) < (n : ℝ) + 1 / 4 := by positivity
  field_simp
  ring

/-! ## Part IV — pairing a tail with `ĝ²` -/

/-- **Pairing**: `(1/π)∫₀^∞ ĝ(τ)² termK n τ dτ = ∫₀^∞ 2e^{−(2n+½)u}(‖g‖² − A_g(u)) du`. -/
theorem pairing_term {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (n : ℕ) :
    (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * termK n τ)
      = ∫ u in Set.Ioi (0 : ℝ),
          2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u) * ((∫ w, g w ^ 2) - autocorr g u) := by
  set b : ℝ := 2 * (n : ℝ) + 1 / 2 with hbdef
  have hb : 0 < b := by rw [hbdef]; positivity
  have hg2 : IntegrableOn (fun τ => cosTransform g τ ^ 2) (Set.Ioi 0) :=
    (RH.Thesis.CC.integrable_cosTransform_sq hg).integrableOn
  have hgc : Continuous (fun τ => cosTransform g τ ^ 2) :=
    (cosTransform_continuous hg).pow 2
  have hexp : IntegrableOn (fun u : ℝ => Real.exp (-b * u)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  -- the joint integrand and its majorant
  set F : ℝ → ℝ → ℝ := fun τ u =>
    cosTransform g τ ^ 2 * (2 * Real.exp (-b * u) * (1 - Real.cos (τ * u))) with hFdef
  set μ : Measure ℝ := volume.restrict (Set.Ioi 0) with hμ
  have hprod : Integrable (fun z : ℝ × ℝ => (4 * cosTransform g z.1 ^ 2) * Real.exp (-b * z.2))
      (μ.prod μ) := (hg2.const_mul 4).mul_prod hexp
  have hFint : Integrable (Function.uncurry F) (μ.prod μ) := by
    refine hprod.mono' ?_ ?_
    · have hc : Continuous (Function.uncurry F) := by
        have hc1 : Continuous (fun z : ℝ × ℝ => cosTransform g z.1) :=
          (cosTransform_continuous hg).comp continuous_fst
        have hc2 : Continuous (fun z : ℝ × ℝ => Real.exp (-b * z.2)) :=
          Real.continuous_exp.comp (continuous_const.mul continuous_snd)
        have hc3 : Continuous (fun z : ℝ × ℝ => Real.cos (z.1 * z.2)) :=
          Real.continuous_cos.comp (continuous_fst.mul continuous_snd)
        simp only [hFdef]
        exact (hc1.pow 2).mul ((continuous_const.mul hc2).mul (continuous_const.sub hc3))
      exact hc.aestronglyMeasurable
    · filter_upwards with z
      simp only [Function.uncurry, hFdef]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _),
        abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.exp (-b * z.2))]
      have h1 : |1 - Real.cos (z.1 * z.2)| ≤ 2 := by
        have := Real.abs_cos_le_one (z.1 * z.2)
        rw [abs_le] at this ⊢
        constructor <;> linarith
      have h2 : 0 ≤ cosTransform g z.1 ^ 2 * (2 * Real.exp (-b * z.2)) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h1 h2]
  -- the τ-side value: (1/π)∫ĝ²·termK = (1/π)∫_τ ∫_u F
  have hτ : (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * termK n τ)
      = ∫ τ, ∫ u, F τ u ∂μ ∂μ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
    rw [termK_eq_integral n τ, ← MeasureTheory.integral_const_mul]
  -- swap
  have hswap : (∫ τ, ∫ u, F τ u ∂μ ∂μ) = ∫ u, ∫ τ, F τ u ∂μ ∂μ :=
    MeasureTheory.integral_integral_swap hFint
  -- the inner τ-integral at fixed u
  have hinner : ∀ u : ℝ, (∫ τ, F τ u ∂μ)
      = 2 * Real.exp (-b * u) * (Real.pi * ((∫ w, g w ^ 2) - autocorr g u)) := by
    intro u
    have hcos : IntegrableOn (fun τ => cosTransform g τ ^ 2 * Real.cos (τ * u)) (Set.Ioi 0) := by
      have hmul : IntegrableOn (fun τ => Real.cos (τ * u) * cosTransform g τ ^ 2) (Set.Ioi 0) := by
        refine Integrable.bdd_mul (c := 1) hg2 ?_ ?_
        · exact (by fun_prop : Continuous fun τ : ℝ => Real.cos (τ * u)).aestronglyMeasurable.restrict
        · filter_upwards with τ
          simpa using Real.abs_cos_le_one (τ * u)
      exact hmul.congr (Filter.Eventually.of_forall fun τ => mul_comm _ _)
    have hpl := RH.Thesis.CC.plancherel_window hg
    have hwk := autocorr_eq_spectral_real hg u
    have hpt : (fun τ => F τ u) = fun τ => (2 * Real.exp (-b * u))
        * (cosTransform g τ ^ 2 - cosTransform g τ ^ 2 * Real.cos (τ * u)) := by
      funext τ; simp only [hFdef]; ring
    rw [hpt, MeasureTheory.integral_const_mul, MeasureTheory.integral_sub hg2 hcos, hpl]
    have hwk' : (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * Real.cos (τ * u))
        = Real.pi * autocorr g u := by
      have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
      rw [hwk, ← mul_assoc, mul_one_div_cancel hπ, one_mul]
    rw [hwk']
    ring
  rw [hτ, hswap]
  simp_rw [hinner]
  rw [show (fun u : ℝ => 2 * Real.exp (-b * u) * (Real.pi * ((∫ w, g w ^ 2) - autocorr g u)))
      = fun u : ℝ => Real.pi * (2 * Real.exp (-b * u) * ((∫ w, g w ^ 2) - autocorr g u)) by
      funext u; ring]
  rw [MeasureTheory.integral_const_mul]
  field_simp

/-! ## Part V — the identity (★) and the ground-state form -/

/-- The `n`-th Lévy term of a window: `∫₀^∞ 2e^{−(2n+½)u}(‖g‖² − A_g(u)) du`. -/
noncomputable def levyTerm (g : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), 2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u) * ((∫ w, g w ^ 2) - autocorr g u)

/-- **The archimedean jump energy** `E(g) = Σ_n levyTerm g n`. -/
noncomputable def levyEnergy (g : ℝ → ℝ) : ℝ := ∑' n : ℕ, levyTerm g n

/-- Every Lévy term is nonnegative (`‖g‖² − A_g(u) ≥ 0`). -/
theorem levyTerm_nonneg {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (n : ℕ) :
    0 ≤ levyTerm g n := by
  unfold levyTerm
  refine setIntegral_nonneg measurableSet_Ioi fun u _ => ?_
  have := sq_sub_autocorr_nonneg hg u
  positivity

/-- **(★) The archimedean term is `k(0)‖g‖²` plus the Lévy jump energy.** -/
theorem arch_eq_levy {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ)
      = archKernel 0 * (∫ w, g w ^ 2) + levyEnergy g := by
  have hk := RH.ConnectWeil.archWin_all x g hg
  have hg2 : IntegrableOn (fun τ => cosTransform g τ ^ 2) (Set.Ioi 0) :=
    (RH.Thesis.CC.integrable_cosTransform_sq hg).integrableOn
  have hgc : Continuous (fun τ => cosTransform g τ ^ 2) :=
    (cosTransform_continuous hg).pow 2
  have hpl := RH.Thesis.CC.plancherel_window hg
  -- ĝ²·(k − k(0)) is integrable and nonnegative-termwise summable
  have hdiff : IntegrableOn (fun τ => cosTransform g τ ^ 2 * (archKernel τ - archKernel 0))
      (Set.Ioi 0) := by
    refine (hk.sub (hg2.const_mul (archKernel 0))).congr (Filter.Eventually.of_forall fun τ => ?_)
    simp only [Pi.sub_apply]; ring
  have hterm_int : ∀ n : ℕ, IntegrableOn (fun τ => cosTransform g τ ^ 2 * termK n τ) (Set.Ioi 0) := by
    intro n
    have hbd : ∀ τ : ℝ, termK n τ ≤ 1 / ((n : ℝ) + 1 / 4) := by
      intro τ
      unfold termK
      have : 0 ≤ ((n : ℝ) + 1 / 4) / (((n : ℝ) + 1 / 4) ^ 2 + (τ / 2) ^ 2) := by positivity
      linarith
    have hmul : IntegrableOn (fun τ => termK n τ * cosTransform g τ ^ 2) (Set.Ioi 0) := by
      refine Integrable.bdd_mul (c := 1 / ((n : ℝ) + 1 / 4)) hg2
        (termK_continuous n).aestronglyMeasurable.restrict ?_
      filter_upwards with τ
      rw [Real.norm_eq_abs, abs_of_nonneg (termK_nonneg n τ)]
      exact hbd τ
    exact hmul.congr (Filter.Eventually.of_forall fun τ => mul_comm _ _)
  -- partial sums of the integrals are bounded by ∫ ĝ²(k − k(0))
  have hpartial : ∀ N : ℕ, (∑ n ∈ Finset.range N,
      ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * termK n τ)
      ≤ ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * (archKernel τ - archKernel 0) := by
    intro N
    rw [← MeasureTheory.integral_finsetSum _ (fun n _ => hterm_int n)]
    refine setIntegral_mono_on (integrable_finsetSum _ (fun n _ => hterm_int n)) hdiff
      measurableSet_Ioi fun τ _ => ?_
    rw [archKernel_series τ, add_sub_cancel_left, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact (summable_termK τ).sum_le_tsum (Finset.range N) (fun n _ => termK_nonneg n τ)
  have hsumInt : Summable (fun n : ℕ =>
      ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * termK n τ) :=
    summable_of_sum_range_le
      (fun n => setIntegral_nonneg measurableSet_Ioi fun τ _ =>
        mul_nonneg (sq_nonneg _) (termK_nonneg n τ)) hpartial
  -- the interchange Σ∫ = ∫Σ (nonnegative terms: `integral_tsum` with the ENNReal budget)
  have hnn : ∀ n : ℕ, ∀ τ : ℝ, 0 ≤ cosTransform g τ ^ 2 * termK n τ :=
    fun n τ => mul_nonneg (sq_nonneg _) (termK_nonneg n τ)
  have hinter : (∫ τ in Set.Ioi (0 : ℝ), ∑' n : ℕ, cosTransform g τ ^ 2 * termK n τ)
      = ∑' n : ℕ, ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * termK n τ := by
    refine MeasureTheory.integral_tsum (fun n => (hterm_int n).aestronglyMeasurable) ?_
    have heq : ∀ n : ℕ, (∫⁻ τ in Set.Ioi (0 : ℝ), ‖cosTransform g τ ^ 2 * termK n τ‖ₑ)
        = ENNReal.ofReal (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * termK n τ) := by
      intro n
      rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hterm_int n)
        (Filter.Eventually.of_forall (hnn n))]
      refine lintegral_congr fun τ => ?_
      rw [Real.enorm_eq_ofReal (hnn n τ)]
    simp_rw [heq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => setIntegral_nonneg measurableSet_Ioi
      fun τ _ => hnn n τ) hsumInt]
    exact ENNReal.ofReal_ne_top
  -- assemble
  have hsplit : (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ)
      = archKernel 0 * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2)
        + ∫ τ in Set.Ioi (0 : ℝ), ∑' n : ℕ, cosTransform g τ ^ 2 * termK n τ := by
    have hpt : ∀ τ : ℝ, cosTransform g τ ^ 2 * archKernel τ
        = archKernel 0 * cosTransform g τ ^ 2
          + ∑' n : ℕ, cosTransform g τ ^ 2 * termK n τ := by
      intro τ
      rw [archKernel_series τ, mul_add, ← tsum_mul_left]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi fun τ _ => hpt τ,
      MeasureTheory.integral_add (hg2.const_mul _) ?_, MeasureTheory.integral_const_mul]
    · have : (fun τ => ∑' n : ℕ, cosTransform g τ ^ 2 * termK n τ)
          = fun τ => cosTransform g τ ^ 2 * (archKernel τ - archKernel 0) := by
        funext τ
        rw [archKernel_series τ, add_sub_cancel_left, tsum_mul_left]
      rw [this]
      exact hdiff
  rw [hsplit, hinter, hpl]
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have hE : levyEnergy g = (1 / Real.pi) * ∑' n : ℕ,
      ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * termK n τ := by
    unfold levyEnergy levyTerm
    rw [← tsum_mul_left]
    exact tsum_congr fun n => (pairing_term hg n).symm
  rw [hE]
  field_simp

/-- The archimedean term is bounded below by `k(0)‖g‖²` (the jump energy is nonnegative). -/
theorem arch_ge_k0 {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    archKernel 0 * (∫ w, g w ^ 2)
      ≤ (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ) := by
  rw [arch_eq_levy hg]
  have : 0 ≤ levyEnergy g := tsum_nonneg fun n => levyTerm_nonneg hg n
  linarith

/-- The prime jump energy `C_x(g) = Σ_{n≤x} 2Λ(n)n^{−½}(‖g‖² − A_g(log n))`. -/
noncomputable def combEnergy (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, 2 * (Λ n / Real.sqrt (n : ℝ)) * ((∫ w, g w ^ 2) - autocorr g (Real.log (n : ℝ)))

/-- The comb mass `S_x = Σ_{n≤x} Λ(n) n^{−½}`. -/
noncomputable def combMass (x : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / Real.sqrt (n : ℝ)

/-- The prime jump energy is nonnegative. -/
theorem combEnergy_nonneg {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    0 ≤ combEnergy x g := by
  unfold combEnergy
  refine Finset.sum_nonneg fun n _ => ?_
  have h1 : 0 ≤ Λ n / Real.sqrt (n : ℝ) :=
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)
  have h2 := sq_sub_autocorr_nonneg hg (Real.log (n : ℝ))
  positivity

/-- **The ground-state form of the Weil form**:
`W_x(g) = 2M₀² + E(g) + C_x(g) + (k(0) − 2S_x)‖g‖²`. Stability at level `x` is the
bound `2M₀² + E + C_x ≥ (2S_x − k(0))‖g‖²` on every window. -/
theorem weilForm_eq_ground_state {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    weilForm x g = 2 * poleMoment g ^ 2 + levyEnergy g + combEnergy x g
      + (archKernel 0 - 2 * combMass x) * (∫ w, g w ^ 2) := by
  unfold weilForm
  rw [arch_eq_levy hg]
  unfold primeComb combEnergy combMass
  have key : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      2 * (Λ n / Real.sqrt (n : ℝ)) * ((∫ w, g w ^ 2) - autocorr g (Real.log (n : ℝ)))
      = (2 * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / Real.sqrt (n : ℝ)) * (∫ w, g w ^ 2)
        - 2 * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / Real.sqrt (n : ℝ) * autocorr g (Real.log (n : ℝ)) := by
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  rw [key]
  ring

end RH.Thesis.LevyEnergy
