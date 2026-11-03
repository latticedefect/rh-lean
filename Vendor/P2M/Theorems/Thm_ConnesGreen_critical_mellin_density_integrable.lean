import Vendor.P2M.Definitions.Def_ConnesRZ_weil_defs
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import P2M.Util
import Vendor.P2M.Sol.S_ConnesGreen_critical_mellin_density_integrable
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Complex MeasureTheory ConnesRZ
open scoped FourierTransform
noncomputable section

theorem ConnesGreen.critical_mellin_density_integrable (g : ℝ → ℂ) (hg : IsTest g) :
    Integrable (fun r : ℝ => ‖mellinHat g (1/2 + I*r)‖ ^ 2) := by p2m_exact_reverting @_root_.P2MW.S_ConnesGreen_critical_mellin_density_integrable.solution

