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
import Vendor.FLT.Definitions.Def_AlgebraicCurve_DivisorPushPull
import Vendor.FLT.Definitions.Def_DedekindDomain_AdicValuation_InlineSpecific
import Vendor.P2M.Definitions.Def_AlgebraicCurve_PlaceCompletion
import Vendor.P2M.Definitions.Def_AlgebraicCurve_TateResidueCurrency
import Vendor.P2M.Definitions.Def_AlgebraicCurve_CanonicalLocalResidueInstance
import P2M.Util
import Vendor.P2M.Sol.S_AlgebraicCurve_tateAgreement

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

theorem AlgebraicCurve.tateAgreement
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [AlgebraicCurve.IsCurveOver K L] [PerfectField K]
    [∀ u : AlgebraicCurve.Place K L, u.FiniteResidue]
    (hfin : ModularCurve.KwF4gRRTate.KwF4gRRTateCommFinite K L) :
    ModularCurve.KwF4gRRTate.KwF4gRRTateAgreement K L hfin := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicCurve_tateAgreement.solution
