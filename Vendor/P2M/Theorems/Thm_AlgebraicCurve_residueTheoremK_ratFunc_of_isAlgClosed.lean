import Mathlib
import Vendor.FLT.Definitions.Def_AlgebraicCurve_DivisorClassGroup
import Vendor.FLT.Definitions.Def_AlgebraicCurve_RatFuncPlaces
import Vendor.FLT.Definitions.Def_AlgebraicCurve_IsCurveOver
import Vendor.P2M.Definitions.Def_ModularCurve_CanonicalDivisor
import Vendor.P2M.Definitions.Def_ModularCurve_CanonicalDivisorUniformizer
import Vendor.P2M.Definitions.Def_AlgebraicCurve_Repartitions
import Vendor.P2M.Definitions.Def_AlgebraicCurve_AdelicIndex
import Vendor.P2M.Definitions.Def_AlgebraicCurve_CanonicalDivisor
import Vendor.P2M.Definitions.Def_AlgebraicCurve_LocalResidue
import P2M.Util
import Vendor.P2M.Sol.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

theorem AlgebraicCurve.residueTheoremK_ratFunc_of_isAlgClosed
    (K : Type*) [Field K] [IsAlgClosed K] [DecidableEq (RatFunc K)]
    [AlgebraicCurve.HasCanonicalLocalResidueKStar K (RatFunc K)]
    [AlgebraicCurve.HasCanonicalDivisor (K := K) (F := RatFunc K)]
    [∀ v : AlgebraicCurve.Place K (RatFunc K), v.DCoordGenerates] :
    AlgebraicCurve.ResidueTheoremK K (RatFunc K) := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.solution
