import Mathlib
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Vendor.P2M.Definitions.Def_AlgebraicCurve_RatFuncPlaceInfty
import Vendor.FLT.Definitions.Def_AlgebraicCurve_RatFuncPlaces
import Vendor.FLT.Definitions.Def_AlgebraicCurve_PlaceEvaluation
import P2M.Util
import Vendor.P2M.Sol.S_AlgebraicCurve_RationalFunctionField_ord_placeInfty

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicCurve AlgebraicCurve.RationalFunctionField

theorem AlgebraicCurve.RationalFunctionField.ord_placeInfty {K : Type*} [Field K] [DecidableEq (RatFunc K)] {f : RatFunc K} (hf : f ≠ 0) : (placeInfty K).ord f = -f.intDegree := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicCurve_RationalFunctionField_ord_placeInfty.solution
