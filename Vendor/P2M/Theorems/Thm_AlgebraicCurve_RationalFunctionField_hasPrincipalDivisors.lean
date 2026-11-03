import Mathlib.FieldTheory.RatFunc.Basic
import Vendor.FLT.Definitions.Def_AlgebraicCurve_DivisorClassGroup
import P2M.Util
import Vendor.P2M.Sol.S_AlgebraicCurve_RationalFunctionField_hasPrincipalDivisors

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicCurve

theorem AlgebraicCurve.RationalFunctionField.hasPrincipalDivisors (K : Type*) [Field K] : HasPrincipalDivisors K (RatFunc K) := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicCurve_RationalFunctionField_hasPrincipalDivisors.solution
