import Vendor.P2M.Definitions.Def_ConnesRZ_weil_defs
import Vendor.P2M.Theorems.Thm_Zeta23_WeilEF_digamma_growth_strip
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import P2M.Util
import Vendor.P2M.Sol.S_ConnesGreen_mellin_mul_gammaBracket_integrable
set_option autoImplicit false
set_option maxHeartbeats 4000000
open Complex MeasureTheory ConnesRZ
open scoped FourierTransform
noncomputable section

theorem ConnesGreen.mellin_mul_gammaBracket_integrable (k : ℝ → ℂ) (hk : IsTest k) :
    Integrable (fun r : ℝ => mellinHat k (1 / 2 + I * r) *
      (((Complex.digamma (1 / 4 + I * r / 2)).re - Real.log Real.pi : ℝ) : ℂ)) := by p2m_exact_reverting @_root_.P2MW.S_ConnesGreen_mellin_mul_gammaBracket_integrable.solution

