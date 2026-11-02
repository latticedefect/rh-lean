import Theorems.Thm_ConnesGreen_smallSupportCost_positive
import Definitions.Def_ConnesGreen_small_support_constants
import Definitions.Def_ConnesGreen_canonical_model
open Complex MeasureTheory ConnesRZ ConnesRZFrontier ConnesGreen WeilDefect.ConnesNative Set
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace ConnesGreen
theorem _root_.solution : 0 < positiveSupportRadius := by
  unfold positiveSupportRadius
  have hc := smallSupportCost_positive
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity
end ConnesGreen
