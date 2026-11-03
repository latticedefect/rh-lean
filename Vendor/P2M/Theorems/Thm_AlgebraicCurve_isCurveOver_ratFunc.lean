import Mathlib
import Vendor.FLT.Definitions.Def_AlgebraicCurve_IsCurveOver
import P2M.Util
import Vendor.P2M.Sol.S_AlgebraicCurve_isCurveOver_ratFunc

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicCurve

theorem AlgebraicCurve.isCurveOver_ratFunc (K : Type*) [Field K] :
    IsCurveOver K (RatFunc K) := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicCurve_isCurveOver_ratFunc.solution
