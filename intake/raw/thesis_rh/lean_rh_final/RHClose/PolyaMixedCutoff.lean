import RHClose.MixedMellinControl
import RHClose.MixedWeilBridge
import RiemannHypothesis.PolyaTransform
import RiemannHypothesis.TaperWindow
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Vanishing of the actual Pólya mixed cutoff remainder

This file uses the explicit taper with flat core `[-n,n]`. Two dominated
convergence arguments are used: first for its Mellin integral, then for the
mixed zero sum against a fixed compact window. The summable majorant in the
zero variable comes entirely from that fixed window. No RH or positivity of
the Weil form enters. This does not yet identify the limit of the weighted
prime and archimedean energies or prove a spectral gap.

The corpus/API audit is recorded in `verification/September06WeightedCutoffAudit.md`.
The analytic reductions used here are `PolyaKernelSchwartz.polyaMellinIntegrable_holds`,
`PolyaTransform.polya_isNullOnZeros`, `TaperWindow.taper_eq_one`, and Mathlib's
integral and series dominated convergence theorems. We avoid the much larger
`TaperDriftBound` import; no moving-cutoff derivative estimate is needed.
-/

namespace RHClose.PolyaMixedCutoff

open MeasureTheory Filter
open scoped Topology
open RiemannHypothesis RiemannHypothesis.ExplicitFormulaWindows
open RiemannHypothesis.PolyaKernel RiemannHypothesis.Xi
open RHClose.MixedMellinControl

/-- A smooth cutoff whose flat core contains `[-n,n]`. -/
noncomputable def cutoff (n : ℕ) : ℝ → ℝ := taper (2 * (n : ℝ) + 2 * taperδ)

/-- The actual Pólya kernel multiplied by the explicit compact cutoff. -/
noncomputable def cutoffPhi (n : ℕ) (w : ℝ) : ℝ := Phi w * cutoff n w

/-- The corresponding compact-window level. -/
noncomputable def cutoffLevel (n : ℕ) : ℝ := Real.exp (2 * (n : ℝ) + 2 * taperδ)

private theorem cutoff_continuous (n : ℕ) : Continuous (cutoff n) :=
  (taper_contDiff _ (n := (⊤ : ℕ∞))).continuous

/-- Each fixed point eventually lies in the flat core of every subsequent cutoff. -/
theorem cutoff_eventually_one (w : ℝ) : ∀ᶠ n : ℕ in atTop, cutoff n w = 1 := by
  obtain ⟨N, hN⟩ := exists_nat_ge |w|
  filter_upwards [eventually_ge_atTop N] with n hn
  apply taper_eq_one
  have hcast : (N : ℝ) ≤ n := by exact_mod_cast hn
  linarith

theorem one_lt_cutoffLevel (n : ℕ) : 1 < cutoffLevel n := by
  apply Real.one_lt_exp_iff.mpr
  have := taperδ_pos
  positivity

theorem cutoffPhi_isWindow (n : ℕ) : IsWindow (cutoffLevel n) (cutoffPhi n) where
  smooth := polya_smooth.mul (taper_contDiff _)
  even := by intro w; simp only [cutoffPhi, cutoff, polya_even, taper_even]
  support := by
    intro w hw
    rw [cutoffLevel, Real.log_exp] at hw
    simp only [cutoffPhi, cutoff, taper_support _ _ hw, mul_zero]

private noncomputable def envelope (w : ℝ) : ℝ :=
  |Phi w| * (Real.exp (-w / 2) + Real.exp (w / 2))

private theorem envelope_integrable : Integrable envelope := by
  have h0 : Integrable (fun w : ℝ => |Phi w| * Real.exp (-w / 2)) := by
    refine (polyaMellinIntegrable_holds (0 : ℂ)).norm.congr ?_
    filter_upwards with w
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    congr 2
    simp [Complex.mul_re]
    ring
  have h1 : Integrable (fun w : ℝ => |Phi w| * Real.exp (w / 2)) := by
    refine (polyaMellinIntegrable_holds (1 : ℂ)).norm.congr ?_
    filter_upwards with w
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    congr 2
    simp [Complex.mul_re]
    ring
  refine (h0.add h1).congr ?_
  filter_upwards with w
  dsimp [envelope]
  ring

private theorem exp_strip_le (rho : XiZeros) (w : ℝ) :
    Real.exp ((rho.val.re - 1 / 2) * w)
      ≤ Real.exp (-w / 2) + Real.exp (w / 2) := by
  obtain ⟨_, h0, h1⟩ := (xi_zero_iff rho.val).mp rho.property
  by_cases hw : 0 ≤ w
  · have h : (rho.val.re - 1 / 2) * w ≤ w / 2 := by nlinarith
    exact (Real.exp_le_exp.mpr h).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
  · have h : (rho.val.re - 1 / 2) * w ≤ -w / 2 := by
      have : w ≤ 0 := le_of_not_ge hw
      nlinarith
    exact (Real.exp_le_exp.mpr h).trans (le_add_of_nonneg_right (Real.exp_pos _).le)

private theorem cutoff_integrand_bound (n : ℕ) (rho : XiZeros) (w : ℝ) :
    ‖(cutoffPhi n w : ℂ) * Complex.exp ((rho.val - 1 / 2) * (w : ℂ))‖
      ≤ envelope w := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  have hre : ((rho.val - 1 / 2) * (w : ℂ)).re = (rho.val.re - 1 / 2) * w := by
    simp [Complex.mul_re]
  rw [hre]
  have hc0 : 0 ≤ cutoff n w := taper_nonneg _ _
  have hc1 : cutoff n w ≤ 1 := taper_le_one _ _
  have hcut : |cutoffPhi n w| ≤ |Phi w| := by
    rw [cutoffPhi, abs_mul, abs_of_nonneg hc0]
    simpa using mul_le_mul_of_nonneg_left hc1 (abs_nonneg (Phi w))
  exact mul_le_mul hcut (exp_strip_le rho w) (Real.exp_pos _).le (abs_nonneg _)

/-- Uniform domination of every cutoff Mellin transform on the whole zero divisor. -/
private theorem cutoff_mellin_uniform_bound (n : ℕ) (rho : XiZeros) :
    ‖mellinWindow (cutoffPhi n) rho.val‖ ≤ ∫ w, envelope w := by
  unfold mellinWindow
  exact norm_integral_le_of_norm_le envelope_integrable
    (Filter.Eventually.of_forall (cutoff_integrand_bound n rho))

/-- At each actual xi zero, the cutoff Mellin root converges to zero. -/
theorem cutoff_mellin_tendsto_zero (rho : XiZeros) :
    Tendsto (fun n => mellinWindow (cutoffPhi n) rho.val) atTop (𝓝 (0 : ℂ)) := by
  have h := tendsto_integral_of_dominated_convergence
    (F := fun n w => (cutoffPhi n w : ℂ) *
      Complex.exp ((rho.val - 1 / 2) * (w : ℂ)))
    (f := fun w => (Phi w : ℂ) * Complex.exp ((rho.val - 1 / 2) * (w : ℂ)))
    envelope (fun n => ?_) envelope_integrable
    (fun n => Filter.Eventually.of_forall (cutoff_integrand_bound n rho)) ?_
  · change Tendsto (fun n => mellinWindow (cutoffPhi n) rho.val) atTop
      (𝓝 (mellinWindow Phi rho.val)) at h
    simpa only [polya_isNullOnZeros rho] using h
  · have hc : Continuous (fun w => (cutoffPhi n w : ℂ) *
        Complex.exp ((rho.val - 1 / 2) * (w : ℂ))) := by
      have := polya_smooth.continuous
      have := cutoff_continuous n
      unfold cutoffPhi
      fun_prop
    exact hc.aestronglyMeasurable
  · filter_upwards with w
    apply tendsto_const_nhds.congr'
    filter_upwards [cutoff_eventually_one w] with n hn
    simp [cutoffPhi, hn]

/-- The actual Pólya mixed zero-side remainder vanishes against every fixed window. -/
theorem zeroBilinear_cutoff_tendsto_zero {x : ℝ} (hx : 1 < x)
    {h : ℝ → ℝ} (hh : IsWindow x h) :
    Tendsto (fun n => zeroBilinear (cutoffPhi n) h) atTop (𝓝 (0 : ℝ)) := by
  let C : ℝ := ∫ w, envelope w
  have hsum := (summable_divisor_mul_norm_mellinWindow x hx h hh).mul_left C
  have ht := tendsto_tsum_of_dominated_convergence
    (𝓕 := atTop)
    (f := fun n (rho : XiZeros) => (xiDivisor rho.val : ℝ) *
      (mellinWindow (cutoffPhi n) rho.val * mellinWindow h rho.val).re)
    (g := fun _ : XiZeros => (0 : ℝ)) hsum ?_ ?_
  · simpa only [zeroBilinear, tsum_zero] using ht
  · intro rho
    have hm := (cutoff_mellin_tendsto_zero rho).mul_const (mellinWindow h rho.val)
    have hr := Complex.continuous_re.continuousAt.tendsto.comp hm
    simpa using hr.const_mul (xiDivisor rho.val : ℝ)
  · filter_upwards with n
    intro rho
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (xiDivisor_nonneg rho.val)]
    calc (xiDivisor rho.val : ℝ) *
        |(mellinWindow (cutoffPhi n) rho.val * mellinWindow h rho.val).re|
      ≤ (xiDivisor rho.val : ℝ) *
          (‖mellinWindow (cutoffPhi n) rho.val‖ * ‖mellinWindow h rho.val‖) := by
            apply mul_le_mul_of_nonneg_left _ (xiDivisor_nonneg _)
            simpa only [norm_mul] using Complex.abs_re_le_norm
              (mellinWindow (cutoffPhi n) rho.val * mellinWindow h rho.val)
      _ ≤ (xiDivisor rho.val : ℝ) * (C * ‖mellinWindow h rho.val‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (cutoff_mellin_uniform_bound n rho) (norm_nonneg _))
          (xiDivisor_nonneg _)
      _ = C * ((xiDivisor rho.val : ℝ) * ‖mellinWindow h rho.val‖) := by ring

private theorem window_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    {g : ℝ → ℝ} (hg : IsWindow x g) : IsWindow y g where
  smooth := hg.smooth
  even := hg.even
  support := by
    intro w hw
    apply hg.support
    have := Real.log_le_log hx hxy
    linarith

/-- The mixed remainder in the compact weighted Weil identity really tends to zero.
The common level contains both the fixed window and the expanding Pólya cutoff. -/
theorem weilFormBilinear_cutoff_tendsto_zero {x : ℝ} (hx : 1 < x)
    {h : ℝ → ℝ} (hh : IsWindow x h) :
    Tendsto (fun n => PairGram.weilFormBilinear (max x (cutoffLevel n))
      (cutoffPhi n) h) atTop (𝓝 (0 : ℝ)) := by
  have heq : (fun n => PairGram.weilFormBilinear (max x (cutoffLevel n))
      (cutoffPhi n) h) = fun n => zeroBilinear (cutoffPhi n) h := by
    funext n
    apply RHClose.MixedWeilBridge.weilFormBilinear_eq_zeroBilinear
      (lt_of_lt_of_le hx (le_max_left _ _))
    · exact window_mono (lt_trans zero_lt_one (one_lt_cutoffLevel n))
        (le_max_right _ _) (cutoffPhi_isWindow n)
    · exact window_mono (lt_trans zero_lt_one hx) (le_max_left _ _) hh
  rw [heq]
  exact zeroBilinear_cutoff_tendsto_zero hx hh

end RHClose.PolyaMixedCutoff
