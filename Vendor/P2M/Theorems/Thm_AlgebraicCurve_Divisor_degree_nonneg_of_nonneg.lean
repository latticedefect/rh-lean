import Mathlib
import Vendor.FLT.Definitions.Def_AlgebraicCurve_DivisorClassGroup
import Vendor.P2M.Definitions.Def_AlgebraicCurve_Repartitions
import Vendor.FLT.Definitions.Def_AlgebraicCurve_IsCurveOver
import Vendor.P2M.Definitions.Def_AlgebraicCurve_AdelicIndex
import P2M.Util
import Vendor.P2M.Sol.S_AlgebraicCurve_Divisor_degree_nonneg_of_nonneg

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

namespace AlgebraicCurve

theorem Divisor.degree_nonneg_of_nonneg {K F : Type*} [Field K] [Field F] [Algebra K F] [IsCurveOver K F]
    {D : Divisor K F} (hD : ∀ v, 0 ≤ D v) : 0 ≤ Divisor.degree D := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicCurve_Divisor_degree_nonneg_of_nonneg.solution
