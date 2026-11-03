import Mathlib
import Vendor.FLT.Definitions.Def_AlgebraicCurve_PlacesOverDVR
import P2M.Util
import Vendor.P2M.Sol.S_AlgebraicCurve_Place_exists_integralClosureAt_of_ord_fiber_nonneg

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicCurve

theorem AlgebraicCurve.Place.exists_integralClosureAt_of_ord_fiber_nonneg {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F'] [FiniteDimensional F F'] [Algebra.IsSeparable F F'] {v : Place K F} [HasPrincipalDivisors K F'] {f : F'} (hf : f ≠ 0) (hord : ∀ w ∈ v.fiber F', 0 ≤ w.ord f) : ∃ c : Place.integralClosureAt F' v, algebraMap (Place.integralClosureAt F' v) F' c = f := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicCurve_Place_exists_integralClosureAt_of_ord_fiber_nonneg.solution
