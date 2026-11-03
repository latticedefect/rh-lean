import Vendor.P2M.Definitions.Def_ConnesGreen_canonical_model
import P2M.Util
import Vendor.P2M.Sol.S_ConnesGreen_arch_convolution_re_ge_frequency_mass
open Complex MeasureTheory ConnesRZ ConnesRZFrontier ConnesGreen WeilDefect.ConnesNative Set
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

theorem ConnesGreen.arch_convolution_re_ge_frequency_mass (B T : ℝ) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (g : ℝ → ℂ) (hg : SupportedTest T g) :
    (((Complex.digamma (1/4 + I*B/2)).re - Real.log Real.pi) -
      (((Complex.digamma (1/4 + I*B/2)).re - Real.log Real.pi) - ((Complex.digamma (1/4 : ℂ)).re - Real.log Real.pi)) * (2 * B * T / Real.pi)) *
        (∫ s : ℝ, ‖g s‖ ^ 2) ≤ (archTerm (conv g (starInv g))).re := by p2m_exact_reverting @_root_.P2MW.S_ConnesGreen_arch_convolution_re_ge_frequency_mass.solution

