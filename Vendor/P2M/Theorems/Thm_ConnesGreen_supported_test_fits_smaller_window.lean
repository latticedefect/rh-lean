import Vendor.P2M.Definitions.Def_ConnesRZ_weil_defs
import P2M.Util
import Vendor.P2M.Sol.S_ConnesGreen_supported_test_fits_smaller_window
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Complex MeasureTheory ConnesRZ Set
noncomputable section

theorem ConnesGreen.supported_test_fits_smaller_window (T : ℝ) (hT : 0 < T)
    (g : ℝ → ℂ) (hg : (IsTest g ∧ tsupport g ⊆ Ioo (-T) T)) :
    ∃ t : ℝ, 0 < t ∧ t < T ∧ (IsTest g ∧ tsupport g ⊆ Ioo (-t) t) := by p2m_exact_reverting @_root_.P2MW.S_ConnesGreen_supported_test_fits_smaller_window.solution

