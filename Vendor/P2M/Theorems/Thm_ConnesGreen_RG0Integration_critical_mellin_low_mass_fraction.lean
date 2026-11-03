import Vendor.P2M.Theorems.Thm_ConnesGreen_supported_mellin_norm_sq_mass_bound
import Vendor.P2M.Theorems.Thm_ConnesGreen_critical_mellin_mass_identity
import Vendor.P2M.Definitions.Def_ConnesGreen_canonical_model
import P2M.Util
import Vendor.P2M.Sol.S_ConnesGreen_RG0Integration_critical_mellin_low_mass_fraction
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Complex MeasureTheory ConnesRZ ConnesGreen WeilDefect.ConnesNative Set
open scoped FourierTransform
noncomputable section
private theorem mellin_fourier_dictionary (g : ℝ → ℂ) (r : ℝ) :
    mellinHat g (1 / 2 + I * r) = 𝓕 g (-r / (2 * Real.pi)) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  unfold mellinHat
  simp only [add_sub_cancel_left]
  congr 1
  ext u
  rw [smul_eq_mul, mul_comm (g u)]
  congr 1
  have h : (-2 * Real.pi * u * (-r / (2 * Real.pi))) = r * u := by field_simp
  rw [h]
  push_cast
  ring

private theorem density_integrable (g : ℝ → ℂ) (hg : IsTest g) :
    Integrable (fun r : ℝ => ‖mellinHat g (1/2 + I*r)‖ ^ 2) := by
  let f := hg.2.toSchwartzMap (hg.1.of_le (by simp))
  have hd := (𝓕 f : SchwartzMap ℝ ℂ).memLp 2
  have hi := hd.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  rw [SchwartzMap.fourier_coe] at hi
  have hc := hi.comp_mul_left' (R := (-(1/(2*Real.pi)) : ℝ)) (by exact neg_ne_zero.mpr (div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) Real.pi_ne_zero)))
  convert hc using 1
  ext r
  change ‖mellinHat g (1/2 + I*r)‖ ^ 2 = ‖𝓕 g (-(1/(2*Real.pi))*r)‖ ^ 2
  rw [mellin_fourier_dictionary]
  congr 2
  ring

theorem ConnesGreen.RG0Integration.critical_mellin_low_mass_fraction (B T : ℝ)
    (hB : 0 ≤ B) (hT : 0 ≤ T) (g : ℝ → ℂ) (hg : SupportedTest T g) :
    (∫ r in Icc (-B) B, ‖mellinHat g (1/2 + I*r)‖ ^ 2) ≤
      (2 * B * T / Real.pi) * (∫ r : ℝ, ‖mellinHat g (1/2 + I*r)‖ ^ 2) := by p2m_exact_reverting @_root_.P2MW.S_ConnesGreen_RG0Integration_critical_mellin_low_mass_fraction.solution

