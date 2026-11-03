import Vendor.P2M.Theorems.Thm_ConnesRZ_mellinHat_conv_starInv
import P2M.Util
import Vendor.P2M.Sol.S_ConnesGreen_arch_convolution_re_eq_gamma_density
open Complex MeasureTheory ConnesRZ
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

theorem ConnesGreen.arch_convolution_re_eq_gamma_density (g : ℝ → ℂ) (hg : IsTest g) :
    (archTerm (conv g (starInv g))).re = (1 / (2 * Real.pi)) *
      ∫ r : ℝ, ‖mellinHat g (1 / 2 + I * r)‖ ^ 2 *
        ((Complex.digamma (1 / 4 + I * r / 2)).re - Real.log Real.pi) := by p2m_exact_reverting @_root_.P2MW.S_ConnesGreen_arch_convolution_re_eq_gamma_density.solution

