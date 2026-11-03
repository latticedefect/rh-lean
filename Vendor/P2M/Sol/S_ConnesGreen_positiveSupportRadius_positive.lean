import Vendor.P2M.Theorems.Thm_ConnesGreen_smallSupportCost_positive
import Vendor.P2M.Definitions.Def_ConnesGreen_small_support_constants
import Vendor.P2M.Definitions.Def_ConnesGreen_canonical_model
import P2M.Util -- rule WRAP: p2m_open

namespace P2MW.S_ConnesGreen_positiveSupportRadius_positive -- rule WRAP: raw platform solution laid under its own namespace (vendor_p2m.py)
p2m_open "ConnesGreen" -- rule WRAP: the root namespaces the file works in stay open
open Complex MeasureTheory ConnesRZ ConnesRZFrontier ConnesGreen WeilDefect.ConnesNative Set
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace ConnesGreen
theorem _root_.P2MW.S_ConnesGreen_positiveSupportRadius_positive.solution : 0 < positiveSupportRadius := by
  unfold positiveSupportRadius
  have hc := smallSupportCost_positive
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity
end ConnesGreen
