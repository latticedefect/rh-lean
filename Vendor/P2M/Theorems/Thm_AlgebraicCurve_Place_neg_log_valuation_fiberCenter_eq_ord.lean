import Mathlib
import Vendor.FLT.Definitions.Def_AlgebraicCurve_PlacesOverDVR
import P2M.Util
import Vendor.P2M.Sol.S_AlgebraicCurve_Place_neg_log_valuation_fiberCenter_eq_ord

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicCurve

theorem AlgebraicCurve.Place.neg_log_valuation_fiberCenter_eq_ord {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F'] [FiniteDimensional F F'] [Algebra.IsSeparable F F'] {v : Place K F} {w : Place K F'} (hw : w.restrict F = v) {x : F'} (hx : x ≠ 0) : -WithZero.log ((Place.fiberCenter F' v hw).valuation F' x) = w.ord x := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicCurve_Place_neg_log_valuation_fiberCenter_eq_ord.solution
