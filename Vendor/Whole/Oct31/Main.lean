-- VENDORED from intake/raw/plans_2026-10-31/connes_consani/Main.lean@b08138dd (whole file, sealed as it is; source sha256 915e9aba4b13f365c20b2484cf9d3778b721da43b2925ff205a9bb049ebf894a): only the import lines are mapped to the
-- build's modules; lines 1-42,46-46,52-52,61-61,78-79,96-96,102-108,111-111,122-122,147-148,159-159,175-207,292-299,308-308,312-312,320-513,516-566,585-588,600-600,646-650,659-659,676-676,682-682,694-694,708-708,724-922,927-937,956-966,971-1008,1019-1025,1123-1272 kept (the others are another sealed file's declarations).
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_CC
import Theorems.Thm_RH_Thesis_CC_archKernel_ge_partial
import Theorems.Thm_RH_Thesis_CC_archKernel_zero_ge
import Theorems.Thm_RH_Thesis_CC_archKernel_zero_gt2
import Theorems.Thm_RH_Thesis_CC_cosTransform_Q
import Theorems.Thm_RH_Thesis_CC_cosTransform_abs
import Theorems.Thm_RH_Thesis_CC_cumulative_bathtub
import Theorems.Thm_RH_Thesis_CC_deriv_contDiff
import Theorems.Thm_RH_Thesis_CC_exists_Qpre
import Theorems.Thm_RH_Thesis_CC_fourier_sq_window
import Theorems.Thm_RH_Thesis_CC_fourier_window
import Theorems.Thm_RH_Thesis_CC_hasSum_arch
import Theorems.Thm_RH_Thesis_CC_hasSum_t0
import Theorems.Thm_RH_Thesis_CC_hasSum_termK
import Theorems.Thm_RH_Thesis_CC_integrable_cosTransform_sq
import Theorems.Thm_RH_Thesis_CC_integrable_mul_cont
import Theorems.Thm_RH_Thesis_CC_integral_sin_window
import Theorems.Thm_RH_Thesis_CC_photonFree_le_seven_fifths
import Theorems.Thm_RH_Thesis_CC_photonFree_upto_1_4
import Theorems.Thm_RH_Thesis_CC_plancherel_window
import Theorems.Thm_RH_Thesis_CC_poleMoment_Q
import Theorems.Thm_RH_Thesis_CC_primeComb_eq_zero_of_lt_two
import Theorems.Thm_RH_Thesis_CC_re_inv_tail
import Theorems.Thm_RH_Thesis_CC_step_bathtub
import Theorems.Thm_RH_Thesis_CC_sum_t0_ge
import Theorems.Thm_RH_Thesis_CC_t0_ge
import Theorems.Thm_RH_Thesis_CC_termK_nonneg
import Theorems.Thm_RH_Thesis_CC_window_hasCompactSupport
import Definitions.Def_RH_Thesis_WeilForm
import Theorems.Thm_RH_DigammaSeries_hasSum_digamma_of_re_pos
import Theorems.Thm_RH_Thesis_Golden_archKernel_mono
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Data.Real.ConjExponents

/-!
# Photon-free positivity up to `x = 1.4` without the prolate machinery (Connes-Consani section 3 trick, Fourier-side bathtub)

Consolidated scratch file (series for `archKernel`, step-function bathtub, the `Q = -d^2/dw^2 + 1/4` reduction, and a Plancherel excerpt
from `base/BaseCase.lean`).  Not built; not in the repository's lake roots; checked with the lean-lsp tools only.

Main results (standard kernel foundations only: propext, Classical.choice, Quot.sound):
* `exists_Qpre`          photon-free window `g` = `h/4 - h''` for a window `h` of the same level (CC section 3, Lemma 3, in our coordinates)
* `poleMoment_Q`         conversely `Q h` is photon-free
* `cosTransform_Q`       `ĝ = (τ² + 1/4) ĥ`
* `archKernel_zero_gt`, `archKernel_ge_partial`   certified lower bounds for `k`
* `step_bathtub`         the abstract bathtub inequality
* `photonFree_le_seven_fifths`   photon-free positivity at every level `1 < x ≤ 7/5` (no `ĝ(0) = 0` needed)
-/

namespace RH.Thesis.CC

section arch
open RH.Thesis









/-- `k(σ) ≥ k(0) + head` for all `σ ≥ τ`. -/
theorem archKernel_ge_of_le {τ σ : ℝ} (hτ : 0 ≤ τ) (hσ : τ ≤ σ) (N : ℕ) :
    archKernel 0 + ∑ n ∈ Finset.range N, termK n τ ≤ archKernel σ :=
  (archKernel_ge_partial τ N).trans (RH.Thesis.Golden.archKernel_mono hτ hσ)









theorem log_pi_lt : Real.log Real.pi < 1.1558 := by
  have hlogpi_le : Real.log Real.pi ≤ Real.pi / Real.exp 1 := by
    have hx : (0 : ℝ) < Real.pi / Real.exp 1 := by positivity
    have h1 := Real.log_le_sub_one_of_pos hx
    rw [Real.log_div Real.pi_ne_zero (Real.exp_ne_zero 1), Real.log_exp] at h1
    linarith
  have hpiU : Real.pi < 3.141593 := Real.pi_lt_d6
  have heL : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hratio : Real.pi / Real.exp 1 < 1.1558 := by
    rw [div_lt_iff₀ (Real.exp_pos 1)]
    nlinarith [hpiU, heL, Real.pi_pos]
  exact lt_of_le_of_lt hlogpi_le hratio

/-- `k(0) > −5.49` (the exact value is `−γ − π/2 − 3 log 2 − log π ≈ −5.3722`). -/
theorem archKernel_zero_gt : (-5.49 : ℝ) < archKernel 0 := by
  have h := archKernel_zero_ge 40 (by norm_num)
  have hγ := Real.eulerMascheroniConstant_lt_two_thirds
  have hπ := log_pi_lt
  have hS : (-3.64 : ℝ) ≤ ∑ n ∈ Finset.range 40, t0 n := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, t0]
    norm_num
  norm_num at h
  linarith


end arch

section bath
open MeasureTheory Set




end bath

section qred
open RH.Thesis MeasureTheory Real





variable {g : ℝ → ℝ} {a : ℝ}

lemma hasDerivAt_Aint (hg : Continuous g) (w : ℝ) :
    HasDerivAt (Aint g a) (Real.exp (w / 2) * g w) w := by
  unfold Aint
  have hc : Continuous (fun s => Real.exp (s / 2) * g s) := by fun_prop
  exact hc.integral_hasStrictDerivAt (-a) w |>.hasDerivAt

lemma hasDerivAt_Bint (hg : Continuous g) (w : ℝ) :
    HasDerivAt (Bint g a) (-(Real.exp (-w / 2) * g w)) w := by
  have hc : Continuous (fun s => Real.exp (-s / 2) * g s) := by fun_prop
  have h := (hc.integral_hasStrictDerivAt a w).hasDerivAt.neg
  have e : Bint g a = fun w => -∫ s in a..w, Real.exp (-s / 2) * g s := by
    funext w; unfold Bint; rw [intervalIntegral.integral_symm]
  rw [e]; exact h

lemma hasDerivAt_hsol (hg : Continuous g) (w : ℝ) :
    HasDerivAt (hsol g a) ((1 / 2) * (Real.exp (w / 2) * Bint g a w - Real.exp (-w / 2) * Aint g a w)) w := by
  have h1 : HasDerivAt (fun w => Real.exp (-w / 2)) (Real.exp (-w / 2) * (-1 / 2)) w := by
    have := (((hasDerivAt_id w).neg).div_const 2).exp
    simpa using this
  have h2 : HasDerivAt (fun w => Real.exp (w / 2)) (Real.exp (w / 2) * (1 / 2)) w := by
    have := (((hasDerivAt_id w)).div_const 2).exp
    simpa using this
  have := (h1.mul (hasDerivAt_Aint (a := a) hg w)).add (h2.mul (hasDerivAt_Bint (a := a) hg w))
  have e1 : Real.exp (-w / 2) * Real.exp (w / 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  have e2 : Real.exp (w / 2) * Real.exp (-w / 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  refine (this.congr_deriv ?_)
  linear_combination (g w) * e1 - (g w) * e2

lemma hasDerivAt_d1 (hg : Continuous g) (w : ℝ) :
    HasDerivAt (fun w => (1 / 2) * (Real.exp (w / 2) * Bint g a w - Real.exp (-w / 2) * Aint g a w))
      (hsol g a w / 4 - g w) w := by
  have h1 : HasDerivAt (fun w => Real.exp (-w / 2)) (Real.exp (-w / 2) * (-1 / 2)) w := by
    have := (((hasDerivAt_id w).neg).div_const 2).exp
    simpa using this
  have h2 : HasDerivAt (fun w => Real.exp (w / 2)) (Real.exp (w / 2) * (1 / 2)) w := by
    have := (((hasDerivAt_id w)).div_const 2).exp
    simpa using this
  have := ((h2.mul (hasDerivAt_Bint (a := a) hg w)).sub (h1.mul (hasDerivAt_Aint (a := a) hg w))).const_mul (1 / 2 : ℝ)
  have e1 : Real.exp (-w / 2) * Real.exp (w / 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  have e2 : Real.exp (w / 2) * Real.exp (-w / 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  refine (this.congr_deriv ?_)
  unfold hsol
  linear_combination (-(g w) / 2) * e1 + (-(g w) / 2) * e2

lemma contDiff_of_hasDerivAt {f F : ℝ → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hd : ∀ w, HasDerivAt f (F w) w) :
    ContDiff ℝ (⊤ : ℕ∞) f := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun w => (hd w).differentiableAt, ?_⟩
  have : deriv f = F := funext fun w => (hd w).deriv
  rw [this]; exact hF

lemma contDiff_Aint (hg : ContDiff ℝ (⊤ : ℕ∞) g) : ContDiff ℝ (⊤ : ℕ∞) (Aint g a) :=
  contDiff_of_hasDerivAt (F := fun w => Real.exp (w / 2) * g w)
    (ContDiff.mul (Real.contDiff_exp.comp (contDiff_id.div_const 2)) hg)
    (hasDerivAt_Aint hg.continuous)

lemma contDiff_Bint (hg : ContDiff ℝ (⊤ : ℕ∞) g) : ContDiff ℝ (⊤ : ℕ∞) (Bint g a) :=
  contDiff_of_hasDerivAt (F := fun w => -(Real.exp (-w / 2) * g w))
    (ContDiff.neg (ContDiff.mul (Real.contDiff_exp.comp ((contDiff_id.neg).div_const 2)) hg))
    (hasDerivAt_Bint hg.continuous)

lemma contDiff_hsol (hg : ContDiff ℝ (⊤ : ℕ∞) g) : ContDiff ℝ (⊤ : ℕ∞) (hsol g a) := by
  unfold hsol
  exact ContDiff.add
    (ContDiff.mul (Real.contDiff_exp.comp ((contDiff_id.neg).div_const 2)) (contDiff_Aint hg))
    (ContDiff.mul (Real.contDiff_exp.comp (contDiff_id.div_const 2)) (contDiff_Bint hg))

lemma intervalIntegral_zero_of_Ioo {F : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v)
    (hF : ∀ s ∈ Set.Ioo u v, F s = 0) : ∫ s in u..v, F s = 0 := by
  rw [intervalIntegral.integral_of_le huv, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_eq_zero_of_forall_eq_zero hF

lemma integral_interval_eq_full {F : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a) (hF : ∀ s, a ≤ |s| → F s = 0) :
    ∫ s in (-a)..a, F s = ∫ s, F s := by
  rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro s hs
  apply hF
  simp only [Set.mem_Ioo, not_and_or, not_lt] at hs
  rcases hs with h | h
  · linarith [neg_abs_le s]
  · linarith [le_abs_self s]

section window
variable {x : ℝ}

lemma window_zero_of_le (hx : 1 < x) (hg : IsWindow x g) {s : ℝ} (hs : Real.log x / 2 ≤ |s|) : g s = 0 := by
  set a := Real.log x / 2 with ha
  have hcl : IsClosed {w | g w = 0} := isClosed_eq hg.smooth.continuous continuous_const
  have hsub : Set.Ioi a ⊆ {w | g w = 0} := fun w hw => by
    apply hg.support
    have : a < w := hw
    rw [abs_of_pos (by have := Real.log_pos hx; linarith)]; exact this
  have hcl' := closure_minimal hsub hcl
  rw [closure_Ioi] at hcl'
  have hga : g a = 0 := hcl' (Set.mem_Ici.mpr le_rfl)
  rcases lt_or_eq_of_le hs with h | h
  · exact hg.support s h
  · rcases abs_choice s with e | e
    · rw [e] at h; rw [← h]; exact hga
    · rw [e] at h
      have : s = -a := by linarith
      rw [this, hg.even]; exact hga

lemma full_A (hx : 1 < x) (hg : IsWindow x g) (hM : poleMoment g = 0) :
    ∫ s in (-(Real.log x / 2))..(Real.log x / 2), Real.exp (s / 2) * g s = 0 := by
  have ha : 0 ≤ Real.log x / 2 := by have := Real.log_pos hx; positivity
  rw [integral_interval_eq_full ha (fun s hs => by rw [window_zero_of_le hx hg hs]; simp)]
  have h1 : poleMoment g = ∫ w, g w * Real.exp (w / 2) := by
    unfold poleMoment
    rw [← integral_neg_eq_self]
    congr 1; funext w
    rw [hg.even]; congr 1; congr 1; ring
  rw [hM] at h1
  rw [h1]; congr 1; funext w; ring

lemma full_B (hx : 1 < x) (hg : IsWindow x g) (hM : poleMoment g = 0) :
    ∫ s in (-(Real.log x / 2))..(Real.log x / 2), Real.exp (-s / 2) * g s = 0 := by
  have ha : 0 ≤ Real.log x / 2 := by have := Real.log_pos hx; positivity
  rw [integral_interval_eq_full ha (fun s hs => by rw [window_zero_of_le hx hg hs]; simp)]
  have : (fun s => Real.exp (-s / 2) * g s) = fun s => g s * Real.exp (-s / 2) := by
    funext s; ring
  rw [this]; exact hM

lemma hsol_support (hx : 1 < x) (hg : IsWindow x g) (hM : poleMoment g = 0) (w : ℝ)
    (hw : Real.log x / 2 < |w|) : hsol g (Real.log x / 2) w = 0 := by
  set a := Real.log x / 2 with ha
  have ha0 : 0 ≤ a := by have := Real.log_pos hx; positivity
  have hAz : ∀ s, a < |s| → Real.exp (s / 2) * g s = 0 := fun s hs => by rw [hg.support s hs]; simp
  have hBz : ∀ s, a < |s| → Real.exp (-s / 2) * g s = 0 := fun s hs => by rw [hg.support s hs]; simp
  have hfA := full_A hx hg hM
  have hfB := full_B hx hg hM
  have hAint : IntervalIntegrable (fun s => Real.exp (s / 2) * g s) volume (-a) a := by
    apply Continuous.intervalIntegrable; have := hg.smooth.continuous; fun_prop
  have hBint : IntervalIntegrable (fun s => Real.exp (-s / 2) * g s) volume (-a) a := by
    apply Continuous.intervalIntegrable; have := hg.smooth.continuous; fun_prop
  rcases lt_abs.mp hw with hw | hw
  · -- w > a
    have hA : Aint g a w = 0 := by
      unfold Aint
      have hc : Continuous (fun s => Real.exp (s / 2) * g s) := by have := hg.smooth.continuous; fun_prop
      rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-a) a) (hc.intervalIntegrable a w), hfA, zero_add]
      apply intervalIntegral_zero_of_Ioo hw.le
      intro s hs; apply hAz; rw [abs_of_pos (by linarith [hs.1])]; exact hs.1
    have hB : Bint g a w = 0 := by
      unfold Bint
      have hc : Continuous (fun s => Real.exp (-s / 2) * g s) := by have := hg.smooth.continuous; fun_prop
      rw [intervalIntegral.integral_symm, intervalIntegral_zero_of_Ioo hw.le, neg_zero]
      intro s hs; apply hBz; rw [abs_of_pos (by linarith [hs.1])]; exact hs.1
    unfold hsol; rw [hA, hB]; simp
  · -- w < -a
    have hc1 : Continuous (fun s => Real.exp (s / 2) * g s) := by have := hg.smooth.continuous; fun_prop
    have hc2 : Continuous (fun s => Real.exp (-s / 2) * g s) := by have := hg.smooth.continuous; fun_prop
    have hA : Aint g a w = 0 := by
      unfold Aint
      rw [intervalIntegral.integral_symm, intervalIntegral_zero_of_Ioo (by linarith), neg_zero]
      intro s hs; apply hAz; rw [abs_of_neg (by linarith [hs.2])]; linarith [hs.2]
    have hB : Bint g a w = 0 := by
      unfold Bint
      rw [← intervalIntegral.integral_add_adjacent_intervals (hc2.intervalIntegrable w (-a)) (hc2.intervalIntegrable (-a) a), hfB, add_zero]
      apply intervalIntegral_zero_of_Ioo (by linarith)
      intro s hs; apply hBz; rw [abs_of_neg (by linarith [hs.2])]; linarith [hs.2]
    unfold hsol; rw [hA, hB]; simp

lemma hsol_even (hg : IsWindow x g) (a w : ℝ) : hsol g a (-w) = hsol g a w := by
  have hA : Aint g a (-w) = Bint g a w := by
    unfold Aint Bint
    have := intervalIntegral.integral_comp_neg (a := w) (b := a) (fun s => Real.exp (s / 2) * g s)
    simp only [hg.even] at this
    rw [← this]
  have hB : Bint g a (-w) = Aint g a w := by
    unfold Aint Bint
    have := intervalIntegral.integral_comp_neg (a := -a) (b := w) (fun s => Real.exp (-s / 2) * g s)
    simp only [hg.even] at this
    simp only [neg_neg] at this
    exact this.symm
  unfold hsol
  rw [hA, hB]
  have e : -(-w) / 2 = w / 2 := by ring
  have e' : -w / 2 = -w / 2 := rfl
  rw [e]; ring_nf

end window


section ibp


lemma ibp_cos {u : ℝ → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hc : HasCompactSupport u) (τ : ℝ) :
    ∫ w, deriv u w * Real.cos (τ * w) = τ * ∫ w, u w * Real.sin (τ * w) := by
  have hu' := deriv_contDiff hu
  have hd : ∀ x, HasDerivAt u (deriv u x) x := fun x =>
    ((contDiff_infty_iff_deriv.mp hu).1 x).hasDerivAt
  have hv : ∀ x, HasDerivAt (fun w => Real.cos (τ * w)) (-(τ * Real.sin (τ * x))) x := by
    intro x
    have := ((hasDerivAt_id x).const_mul τ).cos
    simpa [mul_comm] using this
  have hI1 : Integrable (u * fun w => -(τ * Real.sin (τ * w))) := by
    have : Continuous (u * fun w => -(τ * Real.sin (τ * w))) := hu.continuous.mul (by fun_prop)
    exact this.integrable_of_hasCompactSupport (hc.mul_right)
  have hI2 : Integrable (deriv u * fun w => Real.cos (τ * w)) := by
    have : Continuous (deriv u * fun w => Real.cos (τ * w)) := hu'.continuous.mul (by fun_prop)
    exact this.integrable_of_hasCompactSupport ((hc.deriv).mul_right)
  have hI3 : Integrable (u * fun w => Real.cos (τ * w)) := by
    have : Continuous (u * fun w => Real.cos (τ * w)) := hu.continuous.mul (by fun_prop)
    exact this.integrable_of_hasCompactSupport (hc.mul_right)
  have := integral_mul_deriv_eq_deriv_mul_of_integrable (u := u) (v := fun w => Real.cos (τ * w))
    (u' := deriv u) (v' := fun w => -(τ * Real.sin (τ * w))) (fun x _ => hd x) (fun x _ => hv x) hI1 hI2 hI3
  have h2 : ∫ w, u w * -(τ * Real.sin (τ * w)) = -(τ * ∫ w, u w * Real.sin (τ * w)) := by
    rw [← integral_const_mul, ← integral_neg]; congr 1; funext w; ring
  rw [h2] at this
  linarith

lemma ibp_sin {u : ℝ → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hc : HasCompactSupport u) (τ : ℝ) :
    ∫ w, deriv u w * Real.sin (τ * w) = -(τ * ∫ w, u w * Real.cos (τ * w)) := by
  have hu' := deriv_contDiff hu
  have hd : ∀ x, HasDerivAt u (deriv u x) x := fun x =>
    ((contDiff_infty_iff_deriv.mp hu).1 x).hasDerivAt
  have hv : ∀ x, HasDerivAt (fun w => Real.sin (τ * w)) (τ * Real.cos (τ * x)) x := by
    intro x
    have := ((hasDerivAt_id x).const_mul τ).sin
    simpa [mul_comm] using this
  have hI1 : Integrable (u * fun w => τ * Real.cos (τ * w)) := by
    have : Continuous (u * fun w => τ * Real.cos (τ * w)) := hu.continuous.mul (by fun_prop)
    exact this.integrable_of_hasCompactSupport (hc.mul_right)
  have hI2 : Integrable (deriv u * fun w => Real.sin (τ * w)) := by
    have : Continuous (deriv u * fun w => Real.sin (τ * w)) := hu'.continuous.mul (by fun_prop)
    exact this.integrable_of_hasCompactSupport ((hc.deriv).mul_right)
  have hI3 : Integrable (u * fun w => Real.sin (τ * w)) := by
    have : Continuous (u * fun w => Real.sin (τ * w)) := hu.continuous.mul (by fun_prop)
    exact this.integrable_of_hasCompactSupport (hc.mul_right)
  have := integral_mul_deriv_eq_deriv_mul_of_integrable (u := u) (v := fun w => Real.sin (τ * w))
    (u' := deriv u) (v' := fun w => τ * Real.cos (τ * w)) (fun x _ => hd x) (fun x _ => hv x) hI1 hI2 hI3
  have h2 : ∫ w, u w * (τ * Real.cos (τ * w)) = τ * ∫ w, u w * Real.cos (τ * w) := by
    rw [← integral_const_mul]; congr 1; funext w; ring
  rw [h2] at this
  linarith


end ibp






section basecase
open RH.Thesis MeasureTheory Real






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
end basecase


section nodes
open RH.Thesis

/-- Rounded-down lower bounds for `k(j/2)`, `j = 0..18`. -/
noncomputable def κ : ℕ → ℝ
  | 0 => -5.49 | 1 => -3.45 | 2 => -2.144 | 3 => -1.6 | 4 => -1.28 | 5 => -1.049
  | 6 => -0.864 | 7 => -0.709 | 8 => -0.575 | 9 => -0.457 | 10 => -0.352 | 11 => -0.257
  | 12 => -0.171 | 13 => -0.091 | 14 => -0.018 | 15 => 0.05 | 16 => 0.114 | 17 => 0.173
  | 18 => 0.229
  | _ => 0

/-- `κ j ≤ k(j/2)` for `j ≤ 18` (head of the series, 30 terms, plus `k(0) > −5.49`). -/
theorem κ_le (j : ℕ) (hj : j ≤ 18) : κ j ≤ archKernel ((j : ℝ) / 2) := by
  have h0 := archKernel_zero_gt
  have h1 := archKernel_ge_partial ((j : ℝ) / 2) 30
  have key : κ j ≤ -5.49 + ∑ n ∈ Finset.range 30, termK n ((j : ℝ) / 2) := by
    interval_cases j <;>
      (simp only [κ, Finset.sum_range_succ, Finset.sum_range_zero, termK]; norm_num)
  linarith

/-- The step values. -/
noncomputable def φs (j : ℕ) : ℝ :=
  if κ j < 0 then ((((j : ℝ) + 1) / 2) ^ 2 + 1 / 4) ^ 2 * κ j
  else (((j : ℝ) / 2) ^ 2 + 1 / 4) ^ 2 * κ j

/-- `φs j` bounds `(τ² + ¼)² k(τ)` from below on the cell `[j/2, (j+1)/2]`. -/
theorem cell_lower {j : ℕ} (hj : j ≤ 18) {τ : ℝ} (h1 : (j : ℝ) / 2 ≤ τ) (h2 : τ ≤ ((j : ℝ) + 1) / 2) :
    φs j ≤ (τ ^ 2 + 1 / 4) ^ 2 * archKernel τ := by
  have ht : (0 : ℝ) ≤ (j : ℝ) / 2 := by positivity
  have hk : κ j ≤ archKernel τ :=
    (κ_le j hj).trans (RH.Thesis.Golden.archKernel_mono ht h1)
  have hτ0 : 0 ≤ τ := le_trans ht h1
  unfold φs
  split_ifs with hneg
  · have hP : (τ ^ 2 + 1 / 4) ^ 2 ≤ ((((j : ℝ) + 1) / 2) ^ 2 + 1 / 4) ^ 2 := by
      have : τ ^ 2 ≤ (((j : ℝ) + 1) / 2) ^ 2 := pow_le_pow_left₀ hτ0 h2 2
      have h3 : τ ^ 2 + 1 / 4 ≤ (((j : ℝ) + 1) / 2) ^ 2 + 1 / 4 := by linarith
      exact pow_le_pow_left₀ (by positivity) h3 2
    calc ((((j : ℝ) + 1) / 2) ^ 2 + 1 / 4) ^ 2 * κ j ≤ (τ ^ 2 + 1 / 4) ^ 2 * κ j := by nlinarith
      _ ≤ (τ ^ 2 + 1 / 4) ^ 2 * archKernel τ := mul_le_mul_of_nonneg_left hk (by positivity)
  · have hP : (((j : ℝ) / 2) ^ 2 + 1 / 4) ^ 2 ≤ (τ ^ 2 + 1 / 4) ^ 2 := by
      have : ((j : ℝ) / 2) ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ ht h1 2
      have h3 : ((j : ℝ) / 2) ^ 2 + 1 / 4 ≤ τ ^ 2 + 1 / 4 := by linarith
      exact pow_le_pow_left₀ (by positivity) h3 2
    exact mul_le_mul hP hk (not_lt.mp hneg) (by positivity)

/-- Beyond `τ = 9` the integrand weight is at least `φs 18`. -/
theorem tail_lower {τ : ℝ} (h : (9 : ℝ) < τ) : φs 18 ≤ (τ ^ 2 + 1 / 4) ^ 2 * archKernel τ := by
  have hk : κ 18 ≤ archKernel τ := by
    have := κ_le 18 le_rfl
    refine this.trans (RH.Thesis.Golden.archKernel_mono (by norm_num) ?_)
    norm_num; linarith
  have hκ : (0 : ℝ) ≤ κ 18 := by simp only [κ]; norm_num
  have hP : (((18 : ℕ) : ℝ) / 2) ^ 2 + 1 / 4 ≤ τ ^ 2 + 1 / 4 := by
    have : (((18 : ℕ) : ℝ) / 2) ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ (by norm_num) (by norm_num; linarith) 2
    linarith
  have hneg : ¬ κ 18 < 0 := not_lt.mpr hκ
  unfold φs
  rw [if_neg hneg]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hP 2) hk hκ (by positivity)

/-- The numerical certificate: `φs 18 · π ≥ 0.337 · ½ · Σ_{j<18} (φs 18 − φs j)` with `π ≥ 3.14`. -/
theorem numeric_cert : (0.337 : ℝ) * (1 / 2) * ∑ j ∈ Finset.range 18, (φs 18 - φs j) ≤ φs 18 * 3.14 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, φs, κ]
  norm_num

theorem φs_le : ∀ j < 18, φs j ≤ φs 18 := by
  intro j hj
  interval_cases j <;> (simp only [φs, κ]; norm_num)

end nodes


section main
open RH.Thesis MeasureTheory Real Set

lemma abs_cosTransform_le {x : ℝ} {h : ℝ → ℝ} (hh : IsWindow x h) (τ : ℝ) :
    |cosTransform h τ| ≤ ∫ w, |h w| := by
  have hI : Integrable (fun w => h w * Real.cos (τ * w)) :=
    integrable_mul_cont hh (f := fun w => Real.cos (τ * w)) (by fun_prop)
  have hhI : Integrable h := hh.smooth.continuous.integrable_of_hasCompactSupport (window_hasCompactSupport hh)
  calc |cosTransform h τ| = |∫ w, h w * Real.cos (τ * w)| := rfl
    _ ≤ ∫ w, |h w * Real.cos (τ * w)| := abs_integral_le_integral_abs
    _ ≤ ∫ w, |h w| := by
        apply integral_mono hI.abs hhI.abs
        intro w
        simp only
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

/-- **The Fourier-side bathtub**: for a window `h` at level `log x ≤ 0.337`,
`∫₀^∞ ((τ²+¼) ĥ(τ))² k(τ) dτ ≥ 0`. -/
theorem arch_nonneg_Q {x : ℝ} {h : ℝ → ℝ} (hh : IsWindow x h) (hx : 1 < x) (hlog : Real.log x ≤ 0.337) :
    0 ≤ ∫ τ in Ioi (0 : ℝ), ((τ ^ 2 + 1 / 4) * cosTransform h τ) ^ 2 * archKernel τ := by
  by_cases hI : IntegrableOn (fun τ => ((τ ^ 2 + 1 / 4) * cosTransform h τ) ^ 2 * archKernel τ) (Ioi 0)
  swap
  · rw [integral_undef hI]
  set M := ∫ w, h w ^ 2 with hM
  have hM0 : 0 ≤ M := integral_nonneg (fun w => sq_nonneg _)
  have hsq := integrable_cosTransform_sq hh
  have heE : ∀ τ, cosTransform h τ ^ 2 ≤ 0.337 * M := by
    intro τ
    have h1 := abs_cosTransform_le hh τ
    have h2 := sq_integral_abs_le hh hx
    have h3 : 0 ≤ ∫ w, |h w| := integral_nonneg (fun w => abs_nonneg _)
    calc cosTransform h τ ^ 2 = |cosTransform h τ| ^ 2 := (sq_abs _).symm
      _ ≤ (∫ w, |h w|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ ≤ Real.log x * M := h2
      _ ≤ 0.337 * M := mul_le_mul_of_nonneg_right hlog hM0
  have hbath := step_bathtub (W := fun τ => (τ ^ 2 + 1 / 4) ^ 2 * archKernel τ)
    (e := fun τ => cosTransform h τ ^ 2) (E := 0.337 * M) (δ := 1 / 2) (by norm_num) 18 φs
    (fun τ => sq_nonneg _) heE hsq.integrableOn
    (by
      refine hI.congr_fun (fun τ _ => ?_) measurableSet_Ioi
      simp only; ring)
    (by
      intro j hj τ hτ
      apply cell_lower (by omega)
      · have := hτ.1; linarith
      · have := hτ.2; linarith)
    (by
      intro τ hτ
      apply tail_lower
      push_cast at hτ; linarith)
    φs_le
  rw [plancherel_window hh] at hbath
  have hcert := numeric_cert
  have hφ18 : 0 ≤ φs 18 := by simp only [φs, κ]; norm_num
  have hπ : (3.14 : ℝ) ≤ π := Real.pi_gt_d2.le
  have e1 : ∫ τ in Ioi (0 : ℝ), ((τ ^ 2 + 1 / 4) * cosTransform h τ) ^ 2 * archKernel τ
      = ∫ τ in Ioi (0 : ℝ), (τ ^ 2 + 1 / 4) ^ 2 * archKernel τ * cosTransform h τ ^ 2 := by
    congr 1; funext τ; ring
  rw [e1]
  refine le_trans ?_ hbath
  have : 0.337 * M * (1 / 2) * ∑ j ∈ Finset.range 18, (φs 18 - φs j)
      = M * ((0.337 : ℝ) * (1 / 2) * ∑ j ∈ Finset.range 18, (φs 18 - φs j)) := by ring
  rw [this]
  have h4 : M * ((0.337 : ℝ) * (1 / 2) * ∑ j ∈ Finset.range 18, (φs 18 - φs j)) ≤ M * (φs 18 * 3.14) :=
    mul_le_mul_of_nonneg_left hcert hM0
  nlinarith [mul_le_mul_of_nonneg_left hπ (mul_nonneg hφ18 hM0)]

end main


section final
open RH.Thesis MeasureTheory Real Set
open scoped ArithmeticFunction


lemma lt_two_of_log_le {x : ℝ} (hx : 1 < x) (hlog : Real.log x ≤ 0.337) : x < 2 := by
  have h1 : x ≤ Real.exp (1 / 2) := by
    rw [← Real.log_le_iff_le_exp (by linarith)]; linarith
  have h2 : Real.exp (1 / 2) < 2 := by
    have := Real.exp_one_lt_d9
    have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos (1 / 2)]
  linarith



lemma log_le_of_le_seven_fifths {x : ℝ} (hx : 1 < x) (hx' : x ≤ 7 / 5) : Real.log x ≤ 0.337 := by
  have h7 : Real.log (7 / 5 : ℝ) ≤ 0.337 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h := Real.sum_le_exp_of_nonneg (x := (0.337 : ℝ)) (by norm_num) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
    norm_num [Nat.factorial] at h ⊢
    linarith
  exact (Real.log_le_log (by linarith) hx').trans h7


end final


section tight
open RH.Thesis

theorem euler_lt : Real.eulerMascheroniConstant < 0.5851 := by
  have h := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 64
  have hl : (64 : ℝ) = 2 ^ 6 := by norm_num
  have hlog : Real.log 64 = 6 * Real.log 2 := by rw [hl, Real.log_pow]; norm_num
  have h2 := Real.log_two_gt_d9
  have hH : ((harmonic 64 : ℚ) : ℝ) < 47439 / 10000 := by
    have h' : (harmonic 64 : ℚ) < 47439 / 10000 := by
      simp only [harmonic, Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num
    have h'' := (Rat.cast_lt (K := ℝ)).mpr h'
    push_cast at h''
    exact h''
  unfold Real.eulerMascheroniSeq' at h
  simp only [if_neg (by norm_num : (64 : ℕ) ≠ 0)] at h
  push_cast at h
  rw [hlog] at h
  norm_num at h2 ⊢
  linarith

theorem log_pi_lt2 : Real.log Real.pi < 1.1448 := by
  rw [Real.log_lt_iff_lt_exp Real.pi_pos]
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.sum_le_exp_of_nonneg (x := (0.1448 : ℝ)) (by norm_num) 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [Nat.factorial] at h2
  have h3 : Real.exp 1.1448 = Real.exp 1 * Real.exp 0.1448 := by
    rw [← Real.exp_add]; norm_num
  rw [h3]
  have h4 := Real.pi_lt_d4
  nlinarith [Real.exp_pos 0.1448, Real.exp_pos 1]


end tight


section cumulative
open MeasureTheory Set


end cumulative


section band
open RH.Thesis MeasureTheory Real Set
open scoped ArithmeticFunction

/-- Rounded-down lower bounds for `k(j)`, `j = 0..12` (from `k(0) > −5.39` and 100 terms of the series). -/
noncomputable def κ2 : ℕ → ℝ
  | 0 => -5.39 | 1 => -2.043 | 2 => -1.18 | 3 => -0.763 | 4 => -0.473 | 5 => -0.249
  | 6 => -0.066 | 7 => 0.088 | 8 => 0.222 | 9 => 0.339 | 10 => 0.445 | 11 => 0.54
  | 12 => 0.627
  | _ => 0

theorem κ2_le (j : ℕ) (hj : j ≤ 12) : κ2 j ≤ archKernel (j : ℝ) := by
  have h0 := archKernel_zero_gt2
  have h1 := archKernel_ge_partial (j : ℝ) 100
  have key : κ2 j ≤ -5.39 + ∑ n ∈ Finset.range 100, termK n (j : ℝ) := by
    interval_cases j <;>
      (simp only [κ2, Finset.sum_range_succ, Finset.sum_range_zero, termK]; norm_num)
  linarith

noncomputable def φ2 (j : ℕ) : ℝ :=
  if κ2 j < 0 then ((((j : ℝ) + 1)) ^ 2 + 1 / 4) ^ 2 * κ2 j
  else (((j : ℝ)) ^ 2 + 1 / 4) ^ 2 * κ2 j

theorem cell_lower2 {j : ℕ} (hj : j ≤ 12) {τ : ℝ} (h1 : (j : ℝ) ≤ τ) (h2 : τ ≤ (j : ℝ) + 1) :
    φ2 j ≤ (τ ^ 2 + 1 / 4) ^ 2 * archKernel τ := by
  have ht : (0 : ℝ) ≤ (j : ℝ) := by positivity
  have hk : κ2 j ≤ archKernel τ := (κ2_le j hj).trans (RH.Thesis.Golden.archKernel_mono ht h1)
  have hτ0 : 0 ≤ τ := le_trans ht h1
  unfold φ2
  split_ifs with hneg
  · have hP : (τ ^ 2 + 1 / 4) ^ 2 ≤ ((((j : ℝ) + 1)) ^ 2 + 1 / 4) ^ 2 := by
      have : τ ^ 2 ≤ ((j : ℝ) + 1) ^ 2 := pow_le_pow_left₀ hτ0 h2 2
      have h3 : τ ^ 2 + 1 / 4 ≤ ((j : ℝ) + 1) ^ 2 + 1 / 4 := by linarith
      exact pow_le_pow_left₀ (by positivity) h3 2
    calc (((j : ℝ) + 1) ^ 2 + 1 / 4) ^ 2 * κ2 j ≤ (τ ^ 2 + 1 / 4) ^ 2 * κ2 j := by nlinarith
      _ ≤ (τ ^ 2 + 1 / 4) ^ 2 * archKernel τ := mul_le_mul_of_nonneg_left hk (by positivity)
  · have hP : ((j : ℝ) ^ 2 + 1 / 4) ^ 2 ≤ (τ ^ 2 + 1 / 4) ^ 2 := by
      have : (j : ℝ) ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ ht h1 2
      have h3 : (j : ℝ) ^ 2 + 1 / 4 ≤ τ ^ 2 + 1 / 4 := by linarith
      exact pow_le_pow_left₀ (by positivity) h3 2
    exact mul_le_mul hP hk (not_lt.mp hneg) (by positivity)

theorem tail_lower2 {τ : ℝ} (h : (12 : ℝ) < τ) : φ2 12 ≤ (τ ^ 2 + 1 / 4) ^ 2 * archKernel τ := by
  have hk : κ2 12 ≤ archKernel τ := by
    have := κ2_le 12 le_rfl
    refine this.trans (RH.Thesis.Golden.archKernel_mono (by norm_num) ?_)
    norm_num; linarith
  have hκ : (0 : ℝ) ≤ κ2 12 := by simp only [κ2]; norm_num
  have hP : (((12 : ℕ) : ℝ)) ^ 2 + 1 / 4 ≤ τ ^ 2 + 1 / 4 := by
    have h12 : ((12 : ℕ) : ℝ) = 12 := by norm_num
    rw [h12]; nlinarith
  have hneg : ¬ κ2 12 < 0 := not_lt.mpr hκ
  unfold φ2
  rw [if_neg hneg]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hP 2) hk hκ (by positivity)

/-- The band-concentration constants (rounded-up top prolate eigenvalues `λ₀(½ log(17/10) · j)` plus `10⁻³`). -/
noncomputable def θ2 : ℕ → ℝ
  | 1 => 0.169 | 2 => 0.329 | 3 => 0.475 | 4 => 0.602 | 5 => 0.707 | 6 => 0.791
  | 7 => 0.855 | 8 => 0.902 | 9 => 0.935 | 10 => 0.958 | 11 => 0.974 | 12 => 0.984
  | _ => 1

theorem numeric_cert2 :
    0 ≤ φ2 12 + ∑ i ∈ Finset.range 12, min 0 (φ2 i - φ2 (i + 1)) * θ2 (i + 1) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, φ2, κ2, θ2]
  norm_num [min_def]

/-- **The one analytic input for `(7/5, 17/10]`**: band concentration of level-`17/10` windows
(top prolate eigenvalue of the time-band limiting operator).  NOT PROVED. -/
def BandHyp : Prop :=
  ∀ h : ℝ → ℝ, IsWindow (17 / 10) h → ∀ j : ℕ, 1 ≤ j → j ≤ 12 →
    ∫ τ in Ioc (0 : ℝ) (j : ℝ), cosTransform h τ ^ 2 ≤ θ2 j * (π * ∫ w, h w ^ 2)

lemma IsWindow.mono {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) {g : ℝ → ℝ} (hg : IsWindow x g) : IsWindow y g :=
  ⟨hg.smooth, hg.even, fun w hw => hg.support w (by
    have := Real.log_le_log (by linarith) hxy
    linarith)⟩

/-- Conditional on `BandHyp`, the Fourier-side cumulative bathtub gives the archimedean positivity. -/
theorem arch_nonneg_Q_of_band (hband : BandHyp) {x : ℝ} {h : ℝ → ℝ} (hh : IsWindow x h) (hx : 1 < x)
    (hx' : x ≤ 17 / 10) :
    0 ≤ ∫ τ in Ioi (0 : ℝ), ((τ ^ 2 + 1 / 4) * cosTransform h τ) ^ 2 * archKernel τ := by
  by_cases hI : IntegrableOn (fun τ => ((τ ^ 2 + 1 / 4) * cosTransform h τ) ^ 2 * archKernel τ) (Ioi 0)
  swap
  · rw [integral_undef hI]
  have hh' : IsWindow (17 / 10) h := IsWindow.mono hx hx' hh
  have hsq := integrable_cosTransform_sq hh
  have hcb := cumulative_bathtub (W := fun τ => (τ ^ 2 + 1 / 4) ^ 2 * archKernel τ)
    (e := fun τ => cosTransform h τ ^ 2) (δ := 1) (T := π * ∫ w, h w ^ 2) (by norm_num) 12 φ2 θ2
    (fun τ => sq_nonneg _) hsq.integrableOn
    (by
      refine hI.congr_fun (fun τ _ => ?_) measurableSet_Ioi
      simp only; ring)
    (plancherel_window hh)
    (by
      intro j hj τ hτ
      apply cell_lower2 (by omega)
      · have := hτ.1; linarith
      · have := hτ.2; linarith)
    (by
      intro τ hτ
      apply tail_lower2
      push_cast at hτ; linarith)
    (by
      intro j h1 h2
      simpa using hband h hh' j h1 h2)
  have hM0 : 0 ≤ ∫ w, h w ^ 2 := integral_nonneg (fun w => sq_nonneg _)
  have hT0 : 0 ≤ π * ∫ w, h w ^ 2 := mul_nonneg Real.pi_pos.le hM0
  have hcert := numeric_cert2
  have e1 : ∫ τ in Ioi (0 : ℝ), ((τ ^ 2 + 1 / 4) * cosTransform h τ) ^ 2 * archKernel τ
      = ∫ τ in Ioi (0 : ℝ), (τ ^ 2 + 1 / 4) ^ 2 * archKernel τ * cosTransform h τ ^ 2 := by
    congr 1; funext τ; ring
  rw [e1]
  refine le_trans ?_ hcb
  have : φ2 12 * (π * ∫ w, h w ^ 2)
      + (∑ i ∈ Finset.range 12, min 0 (φ2 i - φ2 (i + 1)) * θ2 (i + 1)) * (π * ∫ w, h w ^ 2)
      = (φ2 12 + ∑ i ∈ Finset.range 12, min 0 (φ2 i - φ2 (i + 1)) * θ2 (i + 1)) * (π * ∫ w, h w ^ 2) := by
    ring
  rw [this]
  exact mul_nonneg hcert hT0

/-- **Conditional photon-free positivity on `(1, 17/10]`**, given the band-concentration input. -/
theorem photonFree_le_1_7_of_band (hband : BandHyp) {x : ℝ} (hx : 1 < x) (hx' : x ≤ 17 / 10)
    {g : ℝ → ℝ} (hg : IsWindow x g) (hM : poleMoment g = 0) : 0 ≤ weilForm x g := by
  obtain ⟨h, hh, hgh⟩ := exists_Qpre hx hg hM
  have hgeq : g = fun w => h w / 4 - deriv (deriv h) w := funext hgh
  have hcs : HasCompactSupport h := window_hasCompactSupport hh
  have hfour : ∀ τ, cosTransform g τ = (τ ^ 2 + 1 / 4) * cosTransform h τ := by
    intro τ; rw [hgeq]; exact cosTransform_Q hh.smooth hcs τ
  have harch := arch_nonneg_Q_of_band hband hh hx hx'
  have e : ∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ
      = ∫ τ in Ioi (0 : ℝ), ((τ ^ 2 + 1 / 4) * cosTransform h τ) ^ 2 * archKernel τ := by
    congr 1; funext τ; rw [hfour]
  have hlt : x < 2 := by linarith
  unfold weilForm
  rw [hM, primeComb_eq_zero_of_lt_two hx hlt, e]
  have : 0 ≤ (1 / π) * ∫ τ in Ioi (0 : ℝ), ((τ ^ 2 + 1 / 4) * cosTransform h τ) ^ 2 * archKernel τ :=
    mul_nonneg (by positivity) harch
  linarith

end band

end qred

end RH.Thesis.CC

