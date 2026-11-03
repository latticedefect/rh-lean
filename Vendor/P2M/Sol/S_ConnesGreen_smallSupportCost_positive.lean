import Vendor.P2M.Theorems.Thm_ConnesGreen_gammaBracket_zero_le
import Vendor.P2M.Definitions.Def_ConnesGreen_small_support_constants
import Vendor.P2M.Definitions.Def_ConnesGreen_canonical_model
import P2M.Util -- rule WRAP: p2m_open

namespace P2MW.S_ConnesGreen_smallSupportCost_positive -- rule WRAP: raw platform solution laid under its own namespace (vendor_p2m.py)
p2m_open "ConnesGreen" -- rule WRAP: the root namespaces the file works in stay open
open Complex MeasureTheory ConnesRZ ConnesRZFrontier ConnesGreen WeilDefect.ConnesNative Set
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace ConnesGreen
theorem positiveGammaCutoff_positive : 0 < positiveGammaCutoff := by
  unfold positiveGammaCutoff
  positivity

theorem _root_.P2MW.S_ConnesGreen_smallSupportCost_positive.solution : 0 < smallSupportCost := by
  have hγ : 0 ≤ Zeta23.EF.gammaBracket positiveGammaCutoff - Zeta23.EF.gammaBracket 0 := by
    apply sub_nonneg.mpr
    simpa [Zeta23.EF.gammaBracket] using gammaBracket_zero_le positiveGammaCutoff
  have hB := positiveGammaCutoff_positive
  unfold smallSupportCost
  positivity
end ConnesGreen
