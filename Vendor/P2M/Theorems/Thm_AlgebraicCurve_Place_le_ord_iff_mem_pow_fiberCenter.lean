import Mathlib
import Vendor.FLT.Definitions.Def_AlgebraicCurve_PlacesOverDVR
import P2M.Util
import Vendor.P2M.Sol.S_AlgebraicCurve_Place_le_ord_iff_mem_pow_fiberCenter

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicCurve

theorem AlgebraicCurve.Place.le_ord_iff_mem_pow_fiberCenter {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F'] [FiniteDimensional F F'] [Algebra.IsSeparable F F'] {v : Place K F} {w : Place K F'} (hw : w.restrict F = v) {c : Place.integralClosureAt F' v} (hc : c ≠ 0) (n : ℕ) : (n : ℤ) ≤ w.ord (algebraMap (Place.integralClosureAt F' v) F' c) ↔ c ∈ (Place.fiberCenter F' v hw).asIdeal ^ n := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicCurve_Place_le_ord_iff_mem_pow_fiberCenter.solution
