import Mathlib
import Vendor.FLT.Definitions.Def_AlgebraicCurve_IsCurveOver
import P2M.Util
import Vendor.P2M.Sol.S_AlgebraicCurve_instIsCurveOverRatFunc

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

theorem AlgebraicCurve.instIsCurveOverRatFunc (K : Type*) [Field K] :
    AlgebraicCurve.IsCurveOver K (RatFunc K) := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicCurve_instIsCurveOverRatFunc.solution
