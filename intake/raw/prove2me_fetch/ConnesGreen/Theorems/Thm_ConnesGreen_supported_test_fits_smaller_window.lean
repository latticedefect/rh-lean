import Definitions.Def_ConnesRZ_weil_defs
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Complex MeasureTheory ConnesRZ Set
noncomputable section

theorem ConnesGreen.supported_test_fits_smaller_window (T : ℝ) (hT : 0 < T)
    (g : ℝ → ℂ) (hg : (IsTest g ∧ tsupport g ⊆ Ioo (-T) T)) :
    ∃ t : ℝ, 0 < t ∧ t < T ∧ (IsTest g ∧ tsupport g ⊆ Ioo (-t) t) := by sorry

