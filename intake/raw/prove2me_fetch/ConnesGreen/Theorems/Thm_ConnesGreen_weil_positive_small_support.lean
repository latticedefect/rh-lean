import Definitions.Def_ConnesGreen_small_support_constants
import Definitions.Def_ConnesGreen_canonical_model
open Complex MeasureTheory ConnesRZ ConnesRZFrontier ConnesGreen WeilDefect.ConnesNative Set
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

theorem ConnesGreen.weil_positive_small_support (T : ℝ) (hT : 0 ≤ T)
    (hTr : T ≤ positiveSupportRadius) (g : ℝ → ℂ) (hg : SupportedTest T g) :
    (1 / 2 : ℝ) * (∫ s : ℝ, ‖g s‖ ^ 2) ≤
      (weilDistribution (conv g (starInv g))).re := by sorry

