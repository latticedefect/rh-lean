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
import P2M.Util
import Vendor.P2M.Sol.S_AlgebraicCurve_tateTraceCompat_of_isSeparable

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

theorem AlgebraicCurve.tateTraceCompat_of_isSeparable
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    {E : Type*} [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
    [Algebra.IsIntegral E F] [Algebra.IsSeparable E F]
    [AlgebraicCurve.HasCanonicalLocalResidueKStar K F] [AlgebraicCurve.HasCanonicalLocalResidueKStar K E]
    [∀ w : AlgebraicCurve.Place K F, w.FiniteResidue] [∀ v : AlgebraicCurve.Place K E, v.FiniteResidue]
    (hfinF : ModularCurve.KwF4gRRTate.KwF4gRRTateCommFinite K F)
    (hfinE : ModularCurve.KwF4gRRTate.KwF4gRRTateCommFinite K E) :
    ModularCurve.KwF4gRRTate.KwF4gRRTateTraceCompat K F E hfinF hfinE := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicCurve_tateTraceCompat_of_isSeparable.solution
