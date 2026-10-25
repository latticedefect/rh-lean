import RHClose.RealRootedClosed
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

namespace RHClose.XiFourierDecay

open Filter Topology MeasureTheory
open scoped FourierTransform

noncomputable section

theorem Xi_line_real_eq_fourier (t : ℝ) :
    RiemannHypothesis.LeeYangBridge.Xi_line (t : ℂ) =
      2 * 𝓕 (fun u : ℝ => (RiemannHypothesis.PolyaKernel.Phi u : ℂ))
        (-t / (2 * Real.pi)) := by
  let G : ℝ → ℂ := fun u => (RiemannHypothesis.PolyaKernel.Phi u : ℂ)
  have hf := Real.fourier_real_eq_integral_exp_smul G (-t / (2 * Real.pi))
  have hfourier : 𝓕 G (-t / (2 * Real.pi)) =
      RiemannHypothesis.ExplicitFormulaWindows.mellinWindow
        RiemannHypothesis.PolyaKernel.Phi (1 / 2 + (t : ℂ) * Complex.I) := by
    rw [hf]
    unfold RiemannHypothesis.ExplicitFormulaWindows.mellinWindow
    apply integral_congr_ae
    filter_upwards [] with u
    rw [smul_eq_mul, mul_comm]
    have hphase : -2 * Real.pi * u * (-t / (2 * Real.pi)) = t * u := by
      field_simp [Real.pi_ne_zero]
    rw [show (-2 * Real.pi * u * (-t / (2 * Real.pi)) : ℝ) * Complex.I =
        ((t * u : ℝ) : ℂ) * Complex.I by rw [hphase]]
    congr 1
    push_cast
    ring
  have hT := RiemannHypothesis.PolyaKernel.polyaTransform_holds
    (1 / 2 + (t : ℂ) * Complex.I)
  rw [hfourier]
  have hXi : RiemannHypothesis.LeeYangBridge.Xi_line (t : ℂ) =
      RiemannHypothesis.Xi.xi (1 / 2 + (t : ℂ) * Complex.I) := rfl
  rw [hXi]
  linear_combination -2 * hT

theorem Xi_line_neg_real_tendsto_zero :
    Tendsto (fun t : ℝ =>
      RiemannHypothesis.LeeYangBridge.Xi_line (-(t : ℂ))) atTop (𝓝 0) := by
  let G : ℝ → ℂ := fun u => (RiemannHypothesis.PolyaKernel.Phi u : ℂ)
  have hfreq : Tendsto (fun t : ℝ => t / (2 * Real.pi)) atTop
      (cocompact ℝ) := by
    have ht : Tendsto (fun t : ℝ => t / (2 * Real.pi)) atTop atTop := by
      simpa [div_eq_mul_inv] using
        (tendsto_id.atTop_mul_const (inv_pos.mpr (by positivity : 0 < 2 * Real.pi)))
    exact ht.mono_right atTop_le_cocompact
  have hF := (Real.zero_at_infty_fourier G).comp hfreq
  have hF2 : Tendsto (fun t : ℝ => 2 * 𝓕 G (t / (2 * Real.pi))) atTop (𝓝 0) := by
    simpa using hF.const_mul (2 : ℂ)
  have heq : (fun t : ℝ =>
      RiemannHypothesis.LeeYangBridge.Xi_line (-(t : ℂ))) =
      (fun t : ℝ => 2 * 𝓕 G (t / (2 * Real.pi))) := by
    funext t
    simpa [G] using Xi_line_real_eq_fourier (-t)
  rw [heq]
  exact hF2

theorem Xi_line_zero_ne_zero :
    RiemannHypothesis.LeeYangBridge.Xi_line 0 ≠ 0 := by
  intro h
  obtain ⟨c, hc, heq⟩ :=
    RHClose.DeBruijnNewman.H_zero_eq_XiLine
      RiemannHypothesis.PolyaKernel.polyaTransform_holds
  have hz : RHClose.DeBruijnNewman.H 0 0 = 0 := by
    rw [heq 0, h, mul_zero]
  have hp := RHClose.RealRootedClosed.H_apply_zero_pos 0
  rw [hz] at hp
  norm_num at hp

end
end RHClose.XiFourierDecay
